import Rootless_Global.G449FiniteHaarEnergyOperator
import Rootless_Global.G690HaarSpectralCounting
import DimensionFoundation.TransverseBasis

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (b : TreeN)
local notation "q" => (TreeN.succ b)
local notation "hq" => (natCast_pos (K := QStar) (TreeN.zero_lt_succ b))

def p3coContrastAmplitude (j : Child b) (i : TreeN) : QStar :=
  if h : TreeN.PathLT i q then ChildModule.tv UnitChild.only b j ⟨i,h⟩ else 𝟘

theorem p3co_contrast_at (j : Child b) (c : Child q) :
    p3coContrastAmplitude b j c.idx = ChildModule.tv UnitChild.only b j c := by
  cases c with
  | mk i h => unfold p3coContrastAmplitude; rw [dite_eq_left h]; rfl

theorem p3co_contrast_balanced (j : Child b) : FinSum.sumC q (fun c => p3coContrastAmplitude b j c.idx) = 𝟘 := by
  rw [FinSum.sumC_congr (p3co_contrast_at b j)]
  exact ChildModule.tv_inS UnitChild.only b j

def p3coContrastMode (u : Word (Child q)) (j : Child b) : FinPot q :=
  omegaCylinderCodePot hq (omegaHaarBlockCode u (p3coContrastAmplitude b j))

theorem p3co_contrast_mode_read (u : Word (Child q)) (j : Child b) :
    (p3coContrastMode b u j).fn (Child.shift UnitChild.only j :: u) = 𝟙 := by
  unfold p3coContrastMode
  rw [omegaHaarBlockCodePot_values hq u _ (p3co_contrast_balanced b j),omegaHaarBlockValue_child u _ (Child.shift UnitChild.only j),
    p3co_contrast_at b j (Child.shift UnitChild.only j),ChildModule.tv_at_shift,FinSum.delta_self]

theorem p3co_contrast_mode_eigen (u : Word (Child q)) (j : Child b) :
    FinPot.Eqv (omegaHaarSpectralPot (p3coContrastMode b u j))
      ((p3coContrastMode b u j).smul (omegaHaarEnergyRate q (Word.depth u))) :=
  omegaHaarSpectralPot_block hq u _ (p3co_contrast_balanced b j)

end

def p3coInverseSpectralPot {q : TreeN} (p : FinPot q) : FinPot q where
  fn := fun w => inv (omegaHaarWordRate q w) * p.fn w
  supp := p.supp
  vanish := fun w hw => by rw [p.vanish w hw,mul_zero]

theorem p3co_inverse_balanced {q : TreeN} (p : FinPot q) (h : OmegaHaarFiniteBalanced p) :
    OmegaHaarFiniteBalanced (p3coInverseSpectralPot p) := by
  intro n
  funext u
  have hu := congrFun (h n) u
  have hg := congrFun (omegaCylinderLevelMean_restrict q n p.fn) u
  have hz : omegaCylinderMean q p.fn u.val = 𝟘 := hg.symm.trans hu
  have hh := congrFun (omegaCylinderLevelMean_restrict q n (p3coInverseSpectralPot p).fn) u
  refine hh.trans ?_
  change omegaCylinderMean q (p3coInverseSpectralPot p).fn u.val = 𝟘
  unfold omegaCylinderMean
  have he : FinSum.sumC q (fun c => (p3coInverseSpectralPot p).fn (c::u.val)) =
      inv (omegaHaarEnergyRate q (Word.depth u.val)) * FinSum.sumC q (fun c => p.fn (c::u.val)) :=
    by rw [← FinSum.sumC_mul_left]; rfl
  rw [he,mul_left_comm (inv (natCast q)) (inv (omegaHaarEnergyRate q (Word.depth u.val)))]
  change inv (omegaHaarEnergyRate q (Word.depth u.val)) * omegaCylinderMean q p.fn u.val = 𝟘
  rw [hz,mul_zero]

theorem p3co_spectral_inverse_left (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (p : FinPot (TreeN.succ b)) (hp : p.fn [] = 𝟘) :
    FinPot.Eqv (p3coInverseSpectralPot (omegaHaarSpectralPot p)) p := by
  intro w
  cases w with
  | nil => change inv (𝟘 : QStar) * (𝟘 * p.fn []) = p.fn []; rw [hp] <;> simp only [mul_zero]
  | cons c u =>
    change inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) *
      (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u) * p.fn (c::u)) = p.fn (c::u)
    rw [← mul_assoc,LocalStar.inv_mul_self (ne_zero_of_pos (r181HaarRate_pos b (Word.depth u) hb)),one_mul]

theorem p3co_spectral_inverse_right (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (p : FinPot (TreeN.succ b)) (hp : p.fn [] = 𝟘) :
    FinPot.Eqv (omegaHaarSpectralPot (p3coInverseSpectralPot p)) p := by
  intro w
  cases w with
  | nil => change (𝟘 : QStar) * (inv 𝟘 * p.fn []) = p.fn []; rw [hp] <;> simp only [mul_zero]
  | cons c u =>
    change omegaHaarEnergyRate (TreeN.succ b) (Word.depth u) *
      (inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) * p.fn (c::u)) = p.fn (c::u)
    rw [← mul_assoc,TField.mul_inv_cancel' (ne_zero_of_pos (r181HaarRate_pos b (Word.depth u) hb)),one_mul]

theorem p3co_inverse_mode_read (b : TreeN) (u : Word (Child (TreeN.succ b))) (j : Child b) :
    (p3coInverseSpectralPot (p3coContrastMode b u j)).fn (Child.shift UnitChild.only j :: u) =
      inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) := by
  change inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) *
    (p3coContrastMode b u j).fn (Child.shift UnitChild.only j :: u) = _
  rw [p3co_contrast_mode_read,mul_one]

theorem p3co_inverse_square_mode_read (b : TreeN) (u : Word (Child (TreeN.succ b))) (j : Child b) :
    (p3coInverseSpectralPot (p3coInverseSpectralPot (p3coContrastMode b u j))).fn (Child.shift UnitChild.only j :: u) =
      inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) * inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) := by
  change inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) *
    (p3coInverseSpectralPot (p3coContrastMode b u j)).fn (Child.shift UnitChild.only j :: u) = _
  rw [p3co_inverse_mode_read]

def p3coTraceOneLevel (b n : TreeN) : QStar :=
  omegaWordLevelSum (TreeN.succ b) n (fun u => FinSum.sumC b (fun j =>
    (p3coInverseSpectralPot (p3coContrastMode b u j)).fn (Child.shift UnitChild.only j :: u)))

def p3coTraceTwoLevel (b n : TreeN) : QStar :=
  omegaWordLevelSum (TreeN.succ b) n (fun u => FinSum.sumC b (fun j =>
    (p3coInverseSpectralPot (p3coInverseSpectralPot (p3coContrastMode b u j))).fn (Child.shift UnitChild.only j :: u)))

theorem p3co_trace_one_level (b n : TreeN) :
    p3coTraceOneLevel b n = r181HaarMultiplicity b n * inv (omegaHaarEnergyRate (TreeN.succ b) n) := by
  unfold p3coTraceOneLevel r181HaarMultiplicity
  rw [omegaWordLevelSum_congr (TreeN.succ b) n _ (fun u => FinSum.sumC b (fun _ => inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u))))
    (fun u => FinSum.sumC_congr (p3co_inverse_mode_read b u)),
    omegaWordLevelSum_depth (TreeN.succ b) n (fun d => FinSum.sumC b (fun _ => inv (omegaHaarEnergyRate (TreeN.succ b) d))),LocalStar.sumC_const,LocalStar.sumC_const,mul_one,omegaWordLevelSum_const,mul_assoc]

theorem p3co_trace_two_level (b n : TreeN) :
    p3coTraceTwoLevel b n = r181HaarMultiplicity b n *
      (inv (omegaHaarEnergyRate (TreeN.succ b) n) * inv (omegaHaarEnergyRate (TreeN.succ b) n)) := by
  unfold p3coTraceTwoLevel r181HaarMultiplicity
  rw [omegaWordLevelSum_congr (TreeN.succ b) n _ (fun u => FinSum.sumC b (fun _ =>
      inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) * inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u))))
    (fun u => FinSum.sumC_congr (p3co_inverse_square_mode_read b u)),
    omegaWordLevelSum_depth (TreeN.succ b) n (fun d => FinSum.sumC b (fun _ => inv (omegaHaarEnergyRate (TreeN.succ b) d) * inv (omegaHaarEnergyRate (TreeN.succ b) d))),LocalStar.sumC_const,LocalStar.sumC_const,mul_one,omegaWordLevelSum_const,mul_assoc]

def p3coTraceOne (b : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => p3coTraceOne b n + p3coTraceOneLevel b n

def p3coTraceTwo (b : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => p3coTraceTwo b n + p3coTraceTwoLevel b n

theorem p3co_trace_one_partial (b N : TreeN) : p3coTraceOne b N = r181ZetaOnePartial b N := by
  induction N with
  | nil => rfl
  | cons c n ih =>
    change p3coTraceOne b n + p3coTraceOneLevel b n = r181ZetaOnePartial b n +
      r181HaarMultiplicity b n * inv (omegaHaarEnergyRate (TreeN.succ b) n)
    rw [ih,p3co_trace_one_level]

theorem p3co_trace_two_partial (b N : TreeN) : p3coTraceTwo b N = r181ZetaTwoPartial b N := by
  induction N with
  | nil => rfl
  | cons c n ih =>
    change p3coTraceTwo b n + p3coTraceTwoLevel b n = r181ZetaTwoPartial b n +
      r181HaarMultiplicity b n * (inv (omegaHaarEnergyRate (TreeN.succ b) n) * inv (omegaHaarEnergyRate (TreeN.succ b) n))
    rw [ih,p3co_trace_two_level]

theorem p3co_trace_one_count (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    p3coTraceOne b N = natCast N :=
  (p3co_trace_one_partial b N).trans (r181ZetaOnePartial_count b N hb)

theorem p3co_trace_two_closed (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    natCast b * (natCast b * p3coTraceTwo b N) =
      natCast (TreeN.succ b)*(𝟙 + -omegaSectorCylinderWeight (TreeN.succ b) N) := by
  rw [p3co_trace_two_partial]
  exact r181ZetaTwoPartial_closed b N hb

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3coContrastAmplitude
#print axioms LocalStar.Rootless.p3co_contrast_at
#print axioms LocalStar.Rootless.p3co_contrast_balanced
#print axioms LocalStar.Rootless.p3coContrastMode
#print axioms LocalStar.Rootless.p3co_contrast_mode_read
#print axioms LocalStar.Rootless.p3co_contrast_mode_eigen
#print axioms LocalStar.Rootless.p3coInverseSpectralPot
#print axioms LocalStar.Rootless.p3co_inverse_balanced
#print axioms LocalStar.Rootless.p3co_spectral_inverse_left
#print axioms LocalStar.Rootless.p3co_spectral_inverse_right
#print axioms LocalStar.Rootless.p3co_inverse_mode_read
#print axioms LocalStar.Rootless.p3co_inverse_square_mode_read
#print axioms LocalStar.Rootless.p3coTraceOneLevel
#print axioms LocalStar.Rootless.p3coTraceTwoLevel
#print axioms LocalStar.Rootless.p3co_trace_one_level
#print axioms LocalStar.Rootless.p3co_trace_two_level
#print axioms LocalStar.Rootless.p3coTraceOne
#print axioms LocalStar.Rootless.p3coTraceTwo
#print axioms LocalStar.Rootless.p3co_trace_one_partial
#print axioms LocalStar.Rootless.p3co_trace_two_partial
#print axioms LocalStar.Rootless.p3co_trace_one_count
#print axioms LocalStar.Rootless.p3co_trace_two_closed
