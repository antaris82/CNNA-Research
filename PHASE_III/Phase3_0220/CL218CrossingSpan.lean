import Phase3_0220.CL218StarCompression
import Phase3_0201.FoilR249CrossingRange
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): support source knowledge/reports/PAPER_H/local_global/CrossingSpanDraft.lean bound by sha256 in the accepted candidate's support.tsv, body verbatim; integrated as native module Phase3_0220.CL218CrossingSpan; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.StarCompression

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "V" => ffMCSibV
local notation "Q" => r249Base
local notation "J" k => Child (r248Arity k)

def crossing_coeff (p : N) (k m : TreeN) (x : H p) (i : J k) : F :=
    B p x (P p (cut p k m i) (V p k i))

theorem crossing_child (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (x : H p) (hx : P p (Q p k) x = Z p) (i : J k) :
    P p (Q p k) (P p (cut p k m i) x) =
        S p (crossing_coeff p k m x i) (V p k i) := by
    have hy := ff_r249_middle_contains_crossing p (Q p k) (cut p k m i)
        (r249CL k m [i]) (r249CN k m [i])
        (r249C_path_poly p k m (TreeN.le_of_lt hkm) i []) (r249C_normalizes k m hkm i []) x hx
    have ht := hy.symm.trans (r249C_path_rank_one p k m hkm i [] _)
    have hi : r249Eta p k [i] = r249Eval p k [] i := by
        rw [r249_eta_cons]
        change A p (S p _ (Z p)) _ = _
        rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    have hn : r249NormSq k (Word.depth [i]) = 𝟙 := by
        change (inv (r249P k)*inv (r249P k))*𝟘+𝟙 = 𝟙
        rw [mul_zero,zero_add]
    have hk := r249C_kappa k i []
    rw [hn,ofQ_one,mul_one] at hk
    rw [hi,hk,one_mul,omegaHaarCompletion_reminimize_selfAdjoint,r249_eval_fixed,
      omegaHaarCompletion_reminimize_selfAdjoint] at ht
    exact ht

theorem crossing_family (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (x : H p) (hx : P p (Q p k) x = Z p) (L : List (J k)) :
    P p (Q p k) (family p k m L x) =
        p3bFiniteLinearSum p L (V p k) (crossing_coeff p k m x) := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons i L ih =>
        rw [family_cons,omegaHaarCompletion_reminimize_add,crossing_child p k m hkm x hx i,ih]
        rfl

theorem crossing_exact (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (x : H p) (hx : P p (Q p k) x = Z p) :
    P p (Q p k) (star p k m x) = visible p k (crossing_coeff p k m x) :=
    crossing_family p k m hkm x hx (Child.enum (r248Arity k))

theorem crossing_span (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (x : H p) (hx : P p (Q p k) x = Z p) :
    ∃ f : (J k) → F, P p (Q p k) (star p k m x) = visible p k f :=
    ⟨crossing_coeff p k m x,crossing_exact p k m hkm x hx⟩

def crossing_preimage (p : N) (k m : TreeN) (f : (J k) → F) : H p :=
    S p (-normalizer k m) (transfer p k m f)

theorem crossing_preimage_zero (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (f : (J k) → F) : P p (Q p k) (crossing_preimage p k m f) = Z p := by
    rw [crossing_preimage,omegaHaarCompletion_reminimize_scale,transfer_zero p k m hkm,
      omegaHaarCompletion_scale_zeroVector]

theorem crossing_preimage_exact (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (f : (J k) → F) :
    P p (Q p k) (star p k m (crossing_preimage p k m f)) = visible p k f := by
    have he : star p k m (crossing_preimage p k m f) =
        S p (-normalizer k m) (star p k m (transfer p k m f)) := by
      apply omegaHaarCompletion_pair_ext p
      intro x
      rw [crossing_preimage,← star_pair,omegaHaarCompletion_pair_scale_right,
        star_pair,omegaHaarCompletion_pair_scale_right]
    have hn : (-normalizer k m) * ((normalizer k m * (ofQ (gain k m) + -𝟙)) * ofQ (gain k m)) = 𝟙 := by
      rw [mul_assoc (normalizer k m),← mul_assoc (-normalizer k m),neg_mul,
        neg_mul,← mul_neg (normalizer k m * normalizer k m),← neg_mul (ofQ (gain k m) + -𝟙),neg_add,neg_neg,
        add_comm (-ofQ (gain k m)),mul_comm (𝟙 + -ofQ (gain k m)),normalizes k m hkm]
    rw [he,star_transfer,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
      compression p k m (TreeN.le_of_lt hkm),omegaHaarCompletion_scale_mul p _ (normalizer k m * _),
      omegaHaarCompletion_scale_mul,hn,omegaHaarCompletion_scale_one]

theorem crossing_image (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (y : H p) :
    (∃ x : H p, P p (Q p k) x = Z p ∧ P p (Q p k) (star p k m x) = y) ↔
      ∃ f : (J k) → F, y = visible p k f := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact crossing_span p k m hkm x hx
    · rintro ⟨f,rfl⟩
      exact ⟨crossing_preimage p k m f,crossing_preimage_zero p k m hkm f,
        crossing_preimage_exact p k m hkm f⟩

theorem crossing_adjoint (p : N) (k m : TreeN) (x : H p) (hx : P p (Q p k) x = Z p)
    (f : (J k) → F) :
    B p x (transfer p k m f) =
      (-normalizer k m) * B p (P p (Q p k) (star p k m x)) (visible p k f) := by
    have hv : B p x (visible p k f) = 𝟘 := by
      rw [← visible_fixed p k f,← omegaHaarCompletion_reminimize_selfAdjoint,
        hx,omegaHaarCompletion_pair_zero_left]
    rw [transfer,detail,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      hv,mul_zero,zero_add,mul_neg,omegaHaarCompletion_reminimize_selfAdjoint,
      visible_fixed,star_pair,neg_mul]

theorem crossing_kernel (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (x : H p) (hx : P p (Q p k) x = Z p) :
    P p (Q p k) (star p k m x) = Z p ↔ ∀ f : (J k) → F, B p x (transfer p k m f) = 𝟘 := by
    constructor
    · intro hz f
      rw [crossing_adjoint p k m x hx,hz,omegaHaarCompletion_pair_zero_left,mul_zero]
    · intro ht
      obtain ⟨f,hf⟩ := crossing_span p k m hkm x hx
      have hh := ht f
      rw [crossing_adjoint p k m x hx,← hf] at hh
      have hn : -normalizer k m ≠ 𝟘 := by
        intro he
        have hn := normalizes k m hkm
        rw [← neg_neg (normalizer k m),he,neg_zero,mul_zero,zero_mul] at hn
        exact TreeR.zero_ne_one hn
      apply (omegaHaarCompletion_pair_definite p _).mp
      exact TreeR.mul_left_cancel_of_ne hn (hh.trans (mul_zero _).symm)

end LocalStar.Rootless.StarCompression
