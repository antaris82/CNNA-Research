
import Rootless_Global.G684HaarPBFiniteOperator
import Phase3_0091.SpectralTrace
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaMeanFreeCore.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaMeanFreeCore.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open CSR CRing TField TOField
namespace LocalStar.Rootless
open Energy

theorem p96_meanFree_preserves_balance {q : TreeN} (p : FinPot q)
    (hp : OmegaHaarFiniteBalanced p) :
    OmegaHaarFiniteBalanced (r181MeanFreePot p) := by
  intro n
  have he : omegaCylinderLevelRestrict q (TreeN.succ n) (r181MeanFreePot p).fn =
      omegaCylinderLevelRestrict q (TreeN.succ n) p.fn := by
    funext w
    rcases w with ⟨w,hw⟩
    cases w with
    | nil => exact (TreeN.succ_ne_zero n hw.symm).elim
    | cons c u => rfl
  rw [he]
  exact hp n

theorem p96_meanFree_idem {q : TreeN} (p : FinPot q) :
    FinPot.Eqv (r181MeanFreePot (r181MeanFreePot p)) (r181MeanFreePot p) := by
  intro w
  cases w <;> rfl

theorem p96_meanFree_fixed_iff {q : TreeN} (p : FinPot q) :
    FinPot.Eqv (r181MeanFreePot p) p ↔ p.fn [] = 𝟘 := by
  constructor
  · intro h
    exact (h []).symm
  · intro h w
    cases w with
    | nil => exact h.symm
    | cons c u => rfl

theorem p96_rootCode_balanced (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar) :
    OmegaHaarFiniteBalanced (omegaCylinderCodePot hq (omegaHaarConstantCode q a)) := by
  intro n
  have he : omegaCylinderLevelRestrict q (TreeN.succ n)
      (omegaCylinderCodePot hq (omegaHaarConstantCode q a)).fn = fun _ => 𝟘 := by
    funext w
    rcases w with ⟨w,hw⟩
    cases w with
    | nil => exact (TreeN.succ_ne_zero n hw.symm).elim
    | cons c u => exact omegaHaarConstantCodePot_cons q hq a c u
  rw [he]
  exact omegaCylinderLevelMean_zero q n

theorem p96_orthogonal_rootCode {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (p : FinPot q)
    (hp : p.fn [] = 𝟘) (a : QStar) :
    omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarConstantCode q a)) p = 𝟘 := by
  apply omegaHaarWeightedPair_zero_of_product
  intro w
  cases w with
  | nil => rw [hp,mul_zero]
  | cons c u => rw [omegaHaarConstantCodePot_cons q hq a c u,zero_mul]

theorem p96_split_root_meanFree {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (p : FinPot q) :
    FinPot.Eqv p
      ((omegaCylinderCodePot hq (omegaHaarConstantCode q (p.fn []))).add (r181MeanFreePot p)) := by
  intro w
  cases w with
  | nil =>
    change p.fn [] = (omegaCylinderCodePot hq (omegaHaarConstantCode q (p.fn []))).fn [] + 𝟘
    rw [omegaHaarConstantCodePot_nil,add_zero]
  | cons c u =>
    change p.fn (c::u) = (omegaCylinderCodePot hq (omegaHaarConstantCode q (p.fn []))).fn (c::u) + p.fn (c::u)
    rw [omegaHaarConstantCodePot_cons,zero_add]

theorem p96_root_zero_mode_obstruction (q : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    ∃ r : FinPot q, OmegaHaarFiniteBalanced r ∧
        FinPot.Eqv (omegaHaarSpectralPot r) FinPot.zero ∧
        omegaHaarWeightedPair r r ≠ 𝟘 ∧
        (∀ p : FinPot q, p.fn [] = 𝟘 → omegaHaarWeightedPair r p = 𝟘) := by
  let r := omegaCylinderCodePot hq (omegaHaarConstantCode q 𝟙)
  refine ⟨r,p96_rootCode_balanced q hq 𝟙,omegaHaarSpectralPot_constant q hq 𝟙,?_,?_⟩
  · intro h
    have hz := omegaHaarWeightedForm_definite q hq r h ([] : Word (Child q))
    change r.fn [] = 𝟘 at hz
    exact TField.zero_ne_one ((omegaHaarConstantCodePot_nil q hq 𝟙).symm.trans hz).symm
  · intro p hp
    exact p96_orthogonal_rootCode hq p hp 𝟙

theorem p96_inverse_composites_meanFree (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (p : FinPot (TreeN.succ b)) :
    FinPot.Eqv (p3coInverseSpectralPot (omegaHaarSpectralPot p)) (r181MeanFreePot p) ∧
      FinPot.Eqv (omegaHaarSpectralPot (p3coInverseSpectralPot p)) (r181MeanFreePot p) := by
  have hl := p3co_spectral_inverse_left b hb (r181MeanFreePot p) rfl
  have hr := p3co_spectral_inverse_right b hb (r181MeanFreePot p) rfl
  constructor
  · intro w
    cases w with
    | nil =>
      change inv (𝟘 : QStar) * (𝟘 * p.fn []) = 𝟘
      rw [zero_mul,mul_zero]
    | cons c u => exact hl (c::u)
  · intro w
    cases w with
    | nil =>
      change (𝟘 : QStar) * (inv 𝟘 * p.fn []) = 𝟘
      rw [zero_mul]
    | cons c u => exact hr (c::u)

end LocalStar.Rootless
