import Phase3_0091.SpectralCut
import Phase3_0092.HaarBasisBridge
import Rootless_Global.G694HaarGeneralSpectralMultiplier
import TreeNumbers.FoundationsLedger

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

def p3cpHighFactor (N : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => if TreeN.PathLE N n then 𝟙 else 𝟘

def p3cpLowFactor (N : TreeN) : TreeN → QStar
  | [] => 𝟙
  | _::n => if TreeN.PathLE N n then 𝟘 else 𝟙

def p3cpHighPot {q : TreeN} (N : TreeN) (p : FinPot q) : FinPot q :=
  omegaHaarLevelMultiplier (p3cpHighFactor N) p

def p3cpLowPot {q : TreeN} (N : TreeN) (p : FinPot q) : FinPot q :=
  omegaHaarLevelMultiplier (p3cpLowFactor N) p

theorem p3cp_haar_cut_split {q : TreeN} (N : TreeN) (p : FinPot q) :
    FinPot.Eqv ((p3cpLowPot N p).add (p3cpHighPot N p)) p := by
  intro w
  change p3cpLowFactor N (Word.depth w) * p.fn w +
    p3cpHighFactor N (Word.depth w) * p.fn w = p.fn w
  cases w with
  | nil => change 𝟙 * p.fn [] + 𝟘 * p.fn [] = p.fn []; rw [one_mul,zero_mul,add_zero]
  | cons c u =>
    change (if TreeN.PathLE N (Word.depth u) then 𝟘 else 𝟙) * p.fn (c::u) +
      (if TreeN.PathLE N (Word.depth u) then 𝟙 else 𝟘) * p.fn (c::u) = _
    by_cases h : TreeN.PathLE N (Word.depth u)
    · simp only [ite_eq_left h,zero_mul,one_mul,zero_add]
    · simp only [ite_eq_right h,zero_mul,one_mul,add_zero]

theorem p3cp_haar_cut_balanced {q : TreeN} (N : TreeN) (p : FinPot q) (h : OmegaHaarFiniteBalanced p) :
    OmegaHaarFiniteBalanced (p3cpLowPot N p) ∧ OmegaHaarFiniteBalanced (p3cpHighPot N p) :=
  ⟨omegaHaarLevelMultiplier_balanced _ p h,omegaHaarLevelMultiplier_balanced _ p h⟩

theorem p3cp_haar_cut_orthogonal {q : TreeN} (N : TreeN) (p r : FinPot q) :
    omegaHaarWeightedPair (p3cpLowPot N p) (p3cpHighPot N r) = 𝟘 := by
  apply omegaHaarWeightedPair_zero_of_product
  intro w
  cases w with
  | nil => change (𝟙 * p.fn []) * (𝟘 * r.fn []) = 𝟘; rw [one_mul,zero_mul,mul_zero]
  | cons c u =>
    change ((if TreeN.PathLE N (Word.depth u) then 𝟘 else 𝟙) * p.fn (c::u)) *
      ((if TreeN.PathLE N (Word.depth u) then 𝟙 else 𝟘) * r.fn (c::u)) = 𝟘
    by_cases h : TreeN.PathLE N (Word.depth u)
    · simp only [ite_eq_left h,zero_mul,one_mul]
    · simp only [ite_eq_right h,zero_mul,one_mul,mul_zero]

theorem p3cp_haar_cut_residual {q : TreeN} (N : TreeN) (p : FinPot q) :
    FinPot.Eqv (p.sub (p3cpLowPot N p)) (p3cpHighPot N p) := by
  intro w
  have h := p3cp_haar_cut_split N p w
  change (p3cpLowPot N p).fn w + (p3cpHighPot N p).fn w = p.fn w at h
  change p.fn w + -(p3cpLowPot N p).fn w = (p3cpHighPot N p).fn w
  rw [← h,add_comm ((p3cpLowPot N p).fn w),add_assoc,add_neg_cancel,add_zero]

theorem p3cp_haar_tail_bound (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (p : FinPot (TreeN.succ b)) :
    omegaHaarEnergyRate (TreeN.succ b) N *
      omegaHaarWeightedPair (p3cpHighPot N p) (p3cpHighPot N p) ≤ omegaHaarFiniteEnergyPair p p := by
  let q := TreeN.succ b
  let T := p3cpHighPot N p
  let R := omegaHaarEnergyRate q N
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ b)
  have hv : VanishFrom T.fn (TreeN.succ p.dep) := r182Multiplier_vanishFrom _ p p.vanishFrom
  have ha : VanishFrom (omegaHaarSpectralPot p).fn (TreeN.succ p.dep) := by
    intro w hw
    change omegaHaarWordRate q w * p.fn w = 𝟘
    rw [p.vanishFrom w hw,mul_zero]
  change R * omegaHaarWeightedPair T T ≤ omegaHaarWeightedPair (omegaHaarSpectralPot p) p
  rw [omegaHaarWeightedPair_on T T hv,omegaHaarWeightedPair_on (omegaHaarSpectralPot p) p ha,← sumL_mul_left]
  apply sumL_le
  intro w _
  cases w with
  | nil =>
    change R * ((omegaSectorCylinderWeight q TreeN.zero * (𝟘 * p.fn [])) * (𝟘 * p.fn [])) ≤
      (omegaSectorCylinderWeight q TreeN.zero * (𝟘 * p.fn [])) * p.fn []
    simp only [zero_mul,mul_zero] <;> exact TOField.le_refl _
  | cons c u =>
    let n := Word.depth u
    let W := omegaSectorCylinderWeight q (TreeN.succ n)
    let x := p.fn (c::u)
    let r := omegaHaarEnergyRate q n
    change R * ((W * ((if TreeN.PathLE N n then 𝟙 else 𝟘)*x)) *
      ((if TreeN.PathLE N n then 𝟙 else 𝟘)*x)) ≤ (W*(r*x))*x
    have hw : 𝟘 ≤ W := omegaSectorCylinderWeight_nonneg q hq _
    have hx : 𝟘 ≤ x*x := mul_self_nonneg x
    by_cases h : TreeN.PathLE N n
    · obtain ⟨k,hk⟩ := (TreeN.le_iff_exists_add N n).1 h
      have hr : R ≤ r := by
        change omegaHaarEnergyRate q N ≤ omegaHaarEnergyRate q n
        rw [hk]
        exact p3co_rate_offset_ge b N k hb
      simp only [ite_eq_left h,one_mul]
      rw [mul_assoc W x x,mul_assoc W (r*x) x,mul_assoc r x x,mul_left_comm R W (x*x)]
      exact mul_le_mul_of_nonneg_left hw (mul_le_mul_of_nonneg_right hx hr)
    · simp only [ite_eq_right h,zero_mul,mul_zero]
      rw [mul_assoc W (r*x) x,mul_assoc r x x]
      exact mul_nonneg hw (mul_nonneg (le_of_lt (r181HaarRate_pos b n hb)) hx)

theorem p3cp_contrast_high_fixed (b N : TreeN) (u : Word (Child (TreeN.succ b)))
    (hu : Word.depth u = N) (j : Child b) :
    FinPot.Eqv (p3cpHighPot N (p3coContrastMode b u j)) (p3coContrastMode b u j) := by
  intro w
  change p3cpHighFactor N (Word.depth w) * (p3coContrastMode b u j).fn w = _
  have he := omegaHaarBlockCodePot_values (natCast_pos (K := QStar) (TreeN.zero_lt_succ b)) u
    (p3coContrastAmplitude b j) (p3co_contrast_balanced b j) w
  change (p3coContrastMode b u j).fn w = _ at he
  rw [he]
  by_cases hd : Word.depth w = TreeN.succ (Word.depth u)
  · rw [hd,hu]
    change (if TreeN.PathLE N N then 𝟙 else 𝟘) * _ = _
    rw [ite_eq_left (TreeN.le_refl N),one_mul]
  · rw [omegaHaarBlockValue_wrong_depth u _ w hd,mul_zero]

theorem p3cp_haar_tail_sharp_witness (b N : TreeN) (u : Word (Child (TreeN.succ b)))
    (hu : Word.depth u = N) (j : Child b) :
    let p := p3coContrastMode b u j
    omegaHaarWeightedPair (p3cpHighPot N p) (p3cpHighPot N p) ≠ 𝟘 ∧
      omegaHaarEnergyRate (TreeN.succ b) N *
        omegaHaarWeightedPair (p3cpHighPot N p) (p3cpHighPot N p) = omegaHaarFiniteEnergyPair p p := by
  dsimp only
  rw [omegaHaarWeightedPair_congr (p3cp_contrast_high_fixed b N u hu j) (p3cp_contrast_high_fixed b N u hu j)]
  refine ⟨p3cp_contrast_nonzero_energy b u j,?_⟩
  rw [← hu]
  exact (p3cp_contrast_energy_exact b u j).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cpHighFactor
#print axioms LocalStar.Rootless.p3cpLowFactor
#print axioms LocalStar.Rootless.p3cpHighPot
#print axioms LocalStar.Rootless.p3cpLowPot
#print axioms LocalStar.Rootless.p3cp_haar_cut_split
#print axioms LocalStar.Rootless.p3cp_haar_cut_balanced
#print axioms LocalStar.Rootless.p3cp_haar_cut_orthogonal
#print axioms LocalStar.Rootless.p3cp_haar_cut_residual
#print axioms LocalStar.Rootless.p3cp_haar_tail_bound
#print axioms LocalStar.Rootless.p3cp_contrast_high_fixed
#print axioms LocalStar.Rootless.p3cp_haar_tail_sharp_witness
