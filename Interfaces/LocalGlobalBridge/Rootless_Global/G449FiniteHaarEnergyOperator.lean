import Rootless_Global.G448HarmonicLiftDirichlet

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def omegaHaarWordRate (q : TreeN) : Word (Child q) → QStar
  | [] => 𝟘
  | _::u => omegaHaarEnergyRate q (Word.depth u)

def omegaHaarSpectralPot {q : TreeN} (p : FinPot q) : FinPot q where
  fn := fun w => omegaHaarWordRate q w * p.fn w
  supp := p.supp
  vanish := fun w hw => by rw [p.vanish w hw,mul_zero]

theorem omegaHaarSpectralPot_congr {q : TreeN} {p r : FinPot q} (h : FinPot.Eqv p r) :
    FinPot.Eqv (omegaHaarSpectralPot p) (omegaHaarSpectralPot r) := by
  intro w
  exact congrArg (fun a : QStar => omegaHaarWordRate q w * a) (h w)

theorem omegaHaarSpectralPot_add {q : TreeN} (p r : FinPot q) :
    FinPot.Eqv (omegaHaarSpectralPot (p.add r)) ((omegaHaarSpectralPot p).add (omegaHaarSpectralPot r)) := by
  intro w
  exact left_distrib _ _ _

theorem omegaHaarSpectralPot_smul {q : TreeN} (a : QStar) (p : FinPot q) :
    FinPot.Eqv (omegaHaarSpectralPot (p.smul a)) ((omegaHaarSpectralPot p).smul a) := by
  intro w
  exact mul_left_comm _ _ _

theorem omegaHaarSpectralPot_balanced {q : TreeN} (p : FinPot q) (h : OmegaHaarFiniteBalanced p) :
    OmegaHaarFiniteBalanced (omegaHaarSpectralPot p) := by
  intro n
  funext u
  have hu := congrFun (h n) u
  have hg := congrFun (omegaCylinderLevelMean_restrict q n p.fn) u
  have hz : omegaCylinderMean q p.fn u.val = 𝟘 := hg.symm.trans hu
  have hh := congrFun (omegaCylinderLevelMean_restrict q n (omegaHaarSpectralPot p).fn) u
  refine hh.trans ?_
  change omegaCylinderMean q (omegaHaarSpectralPot p).fn u.val = 𝟘
  unfold omegaCylinderMean
  have he : FinSum.sumC q (fun c => (omegaHaarSpectralPot p).fn (c::u.val)) =
      omegaHaarEnergyRate q (Word.depth u.val) * FinSum.sumC q (fun c => p.fn (c::u.val)) := by
    exact FinSum.sumC_mul_left q _ _
  rw [he,mul_left_comm (inv (natCast q)) (omegaHaarEnergyRate q (Word.depth u.val))]
  change omegaHaarEnergyRate q (Word.depth u.val) * omegaCylinderMean q p.fn u.val = 𝟘
  rw [hz,mul_zero]

theorem omegaHaarSpectralPot_symmetric {q : TreeN} (p r : FinPot q) :
    omegaHaarWeightedPair (omegaHaarSpectralPot p) r = omegaHaarWeightedPair p (omegaHaarSpectralPot r) := by
  have h : VanishFrom (omegaHaarSpectralPot p).fn (TreeN.succ p.dep) := by
    intro w hw
    change omegaHaarWordRate q w * p.fn w = 𝟘
    rw [p.vanishFrom w hw,mul_zero]
  rw [omegaHaarWeightedPair_on _ r h,omegaHaarWeightedPair_on p _ p.vanishFrom]
  apply sumL_congr
  intro w _
  change (omegaSectorCylinderWeight q (Word.depth w) * (omegaHaarWordRate q w * p.fn w)) * r.fn w =
    (omegaSectorCylinderWeight q (Word.depth w) * p.fn w) * (omegaHaarWordRate q w * r.fn w)
  rw [mul_comm (omegaHaarWordRate q w) (p.fn w),
    ← mul_assoc (omegaSectorCylinderWeight q (Word.depth w)) (p.fn w) (omegaHaarWordRate q w),
    mul_assoc (omegaSectorCylinderWeight q (Word.depth w) * p.fn w) (omegaHaarWordRate q w) (r.fn w)]

theorem omegaHaarSpectralPot_constant (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar) :
    FinPot.Eqv (omegaHaarSpectralPot (omegaCylinderCodePot hq (omegaHaarConstantCode q a))) FinPot.zero := by
  intro w
  cases w with
  | nil => exact zero_mul _
  | cons c u =>
    change omegaHaarEnergyRate q (Word.depth u) * (omegaCylinderCodePot hq (omegaHaarConstantCode q a)).fn (c::u) = 𝟘
    rw [omegaHaarConstantCodePot_cons,mul_zero]

theorem omegaHaarSpectralPot_block {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (A : TreeN → QStar) (hA : FinSum.sumC q (fun c => A c.idx) = 𝟘) :
    FinPot.Eqv (omegaHaarSpectralPot (omegaCylinderCodePot hq (omegaHaarBlockCode u A)))
      ((omegaCylinderCodePot hq (omegaHaarBlockCode u A)).smul (omegaHaarEnergyRate q (Word.depth u))) := by
  intro w
  change omegaHaarWordRate q w * (omegaCylinderCodePot hq (omegaHaarBlockCode u A)).fn w =
    omegaHaarEnergyRate q (Word.depth u) * (omegaCylinderCodePot hq (omegaHaarBlockCode u A)).fn w
  rw [omegaHaarBlockCodePot_values hq u A hA w]
  cases w with
  | nil => exact (zero_mul _).trans (mul_zero _).symm
  | cons c v =>
    change omegaHaarEnergyRate q (Word.depth v) * (if v = u then A c.idx else 𝟘) =
      omegaHaarEnergyRate q (Word.depth u) * (if v = u then A c.idx else 𝟘)
    by_cases he : v = u
    · subst v
      rfl
    · rw [ite_eq_right he,mul_zero,mul_zero]

def omegaHaarFiniteEnergyPair {q : TreeN} (p r : FinPot q) : QStar :=
  omegaHaarWeightedPair (omegaHaarSpectralPot p) r

theorem omegaHaarFiniteEnergyPair_comm {q : TreeN} (p r : FinPot q) :
    omegaHaarFiniteEnergyPair p r = omegaHaarFiniteEnergyPair r p := by
  unfold omegaHaarFiniteEnergyPair
  exact (omegaHaarSpectralPot_symmetric p r).trans (omegaHaarWeightedPair_comm _ _)

theorem omegaHaarFiniteEnergyPair_add_left {q : TreeN} (p r s : FinPot q) :
    omegaHaarFiniteEnergyPair (p.add r) s = omegaHaarFiniteEnergyPair p s + omegaHaarFiniteEnergyPair r s := by
  unfold omegaHaarFiniteEnergyPair
  rw [omegaHaarWeightedPair_congr (omegaHaarSpectralPot_add p r) (FinPot.Eqv.refl s),omegaHaarWeightedPair_add_left]

theorem omegaHaarFiniteEnergyPair_add_right {q : TreeN} (p r s : FinPot q) :
    omegaHaarFiniteEnergyPair p (r.add s) = omegaHaarFiniteEnergyPair p r + omegaHaarFiniteEnergyPair p s := by
  rw [omegaHaarFiniteEnergyPair_comm p (r.add s),omegaHaarFiniteEnergyPair_add_left,
    omegaHaarFiniteEnergyPair_comm r p,omegaHaarFiniteEnergyPair_comm s p]

theorem omegaHaarFiniteEnergyPair_smul_left {q : TreeN} (a : QStar) (p r : FinPot q) :
    omegaHaarFiniteEnergyPair (p.smul a) r = a * omegaHaarFiniteEnergyPair p r := by
  unfold omegaHaarFiniteEnergyPair
  rw [omegaHaarWeightedPair_congr (omegaHaarSpectralPot_smul a p) (FinPot.Eqv.refl r),omegaHaarWeightedPair_smul_left]

theorem omegaHaarFiniteEnergyPair_congr {q : TreeN} {p r s t : FinPot q} (h : FinPot.Eqv p r) (g : FinPot.Eqv s t) :
    omegaHaarFiniteEnergyPair p s = omegaHaarFiniteEnergyPair r t :=
  omegaHaarWeightedPair_congr (omegaHaarSpectralPot_congr h) g

theorem omegaHaarFiniteEnergyPair_block_test {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (A : TreeN → QStar) (hA : FinSum.sumC q (fun c => A c.idx) = 𝟘) (p : FinPot q) :
    omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq (omegaHaarBlockCode u A)) p =
      omegaHaarEnergyRate q (Word.depth u) * omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u A)) p := by
  unfold omegaHaarFiniteEnergyPair
  rw [omegaHaarWeightedPair_congr (omegaHaarSpectralPot_block hq u A hA) (FinPot.Eqv.refl p),omegaHaarWeightedPair_smul_left]

theorem omegaHaarWeightedPair_block_test {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (A : TreeN → QStar) (hA : FinSum.sumC q (fun c => A c.idx) = 𝟘) (p : FinPot q) :
    omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u A)) p =
      omegaSectorCylinderWeight q (TreeN.succ (Word.depth u)) * FinSum.sumC q (fun c => A c.idx * p.fn (c::u)) := by
  let n := TreeN.succ (Word.depth u)
  let P := omegaCylinderCodePot hq (omegaHaarBlockCode u A)
  let L := mapL (fun c : Child q => c::u) (Child.enum q)
  have hv : VanishFrom P.fn (TreeN.succ n) := omegaHaarWordPot_vanishFrom _
  rw [omegaHaarWeightedPair_on P p hv]
  let f := fun w : Word (Child q) => (omegaSectorCylinderWeight q (Word.depth w) * P.fn w) * p.fn w
  change sumL (Tfull q n).verts f = _
  have hL : NodupL L := sectorNodupMap _ _ (fun c d h => (List.cons.inj h).1) (Child.nodup_enum q)
  have hsub : ∀ w, InL w L → InL w (Tfull q n).verts := by
    intro w hw
    obtain ⟨c,_,rfl⟩ := inL_mapL_inv hw
    exact (Tfull_mem n (c::u)).mpr (TreeN.le_refl n)
  have hz : ∀ w, InL w (Tfull q n).verts → ¬ InL w L → f w = 𝟘 := by
    intro w _ hw
    change (omegaSectorCylinderWeight q (Word.depth w) * P.fn w) * p.fn w = 𝟘
    rw [show P.fn w = 𝟘 from (omegaHaarBlockCodePot_values hq u A hA w).trans (omegaHaarBlockValue_outside u A w hw),mul_zero,zero_mul]
  rw [← sumL_sub_carrier hL (Tfull q n).nodup hsub hz]
  unfold L
  rw [sectorSumMap,FinSum.sumC_eq_fold,← sumL_eq_sumList,← sumL_mul_left]
  apply sumL_congr
  intro c _
  change (omegaSectorCylinderWeight q n * P.fn (c::u)) * p.fn (c::u) = _
  rw [show P.fn (c::u) = A c.idx from (omegaHaarBlockCodePot_values hq u A hA _).trans (omegaHaarBlockValue_child u A c),mul_assoc]

theorem omegaHaarFiniteEnergyPair_amplitude_test (b : TreeN)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) :
    omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (omegaHaarCodeAmplitude b p u))) p =
      omegaBalancedAmplitudeNorm (TreeN.succ b) (omegaHaarCodeAmplitude b p u) * (𝟙 + -inv (omegaNoteArity (TreeN.succ b))) := by
  let A := omegaHaarCodeAmplitude b p u
  have hA := omegaHaarCodeAmplitude_balanced b p hp u
  rw [omegaHaarFiniteEnergyPair_block_test hq u A hA,omegaHaarWeightedPair_block_test hq u A hA,← mul_assoc,
    omegaHaarEnergyRate_weight _ _ hq]
  have h : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A c.idx * p.fn (c::u)) = omegaBalancedAmplitudeNorm (TreeN.succ b) A := by
    unfold omegaBalancedAmplitudeNorm
    apply FinSum.sumC_congr
    intro c
    rw [show p.fn (c::u) = A c.idx from (omegaHaarCodeAmplitude_at b p u c).symm]
  rw [h]
  exact mul_comm _ _

theorem omegaHaarFiniteEnergyPair_zero_left {q : TreeN} (p : FinPot q) : omegaHaarFiniteEnergyPair FinPot.zero p = 𝟘 := by
  unfold omegaHaarFiniteEnergyPair
  apply omegaHaarWeightedPair_zero_of_product
  intro w
  change (omegaHaarWordRate q w * 𝟘) * p.fn w = 𝟘
  rw [mul_zero,zero_mul]

theorem omegaHaarFiniteEnergyPair_sum {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (A : Word (Child q) → TreeN → QStar) (L : List (Word (Child q))) (p : FinPot q) :
    omegaHaarFiniteEnergyPair (omegaHaarBlockPotSum hq A L) p =
      sumL L (fun u => omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) p) := by
  induction L with
  | nil => exact omegaHaarFiniteEnergyPair_zero_left p
  | cons u L ih =>
    change omegaHaarFiniteEnergyPair ((omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))).add (omegaHaarBlockPotSum hq A L)) p = _
    rw [omegaHaarFiniteEnergyPair_add_left,ih]
    rfl

theorem omegaHaarFiniteEnergyPair_diagonal (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (hp : OmegaHaarFiniteBalanced p) (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b))) :
    omegaHaarFiniteEnergyPair p p = omegaHaarCoefficientEnergy b p := by
  let A := omegaHaarCodeAmplitude b p
  let L := omegaHaarCoefficientList _ p
  let C := omegaCylinderCodePot hq (omegaHaarConstantCode _ (p.fn []))
  have hc : omegaHaarFiniteEnergyPair C p = 𝟘 := by
    unfold omegaHaarFiniteEnergyPair
    apply omegaHaarWeightedPair_zero_of_product
    intro w
    rw [show (omegaHaarSpectralPot C).fn w = 𝟘 from omegaHaarSpectralPot_constant _ hq (p.fn []) w,zero_mul]
  have he := omegaHaarFiniteEnergyPair_congr (omegaBalancedPot_block_decomposition b p hq hp) (FinPot.Eqv.refl p)
  refine he.symm.trans ?_
  change omegaHaarFiniteEnergyPair (C.add (omegaHaarBlockPotSum hq A L)) p = _
  rw [omegaHaarFiniteEnergyPair_add_left,hc,zero_add,omegaHaarFiniteEnergyPair_sum]
  apply sumL_congr
  intro u _
  exact omegaHaarFiniteEnergyPair_amplitude_test b p hp hq u

theorem omegaHaarFiniteLift_energy_pair (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaHaarFiniteLift b root p) (omegaHaarFiniteEnergyPair p p) := by
  rw [omegaHaarFiniteEnergyPair_diagonal b p hp hq]
  exact omegaHaarFiniteLift_energy b root p hp z label hl

end Rootless
end LocalStar
