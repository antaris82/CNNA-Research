import Phase3_0243.CL140NativeMemoryCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperFMemoryCost

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "K" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference

variable (p : N) (old target : K)

theorem reverse_separation (hd : ∀ v, P p target (P p old v) = Z p) (x : H p) :
    P p old (P p target x) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,← omegaHaarCompletion_reminimize_selfAdjoint,
        hd,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]

def correction (x : H p) (k t : F) :=
    A p (S p (-k) (P p target x)) (S p t (Q p target x))

theorem correction_old (hd : ∀ v, P p target (P p old v) = Z p)
    (x : H p) (hx : P p old x = Z p) (k t : F) :
    P p old (correction p target x k t) = Z p := by
    have hu : P p old (Q p target x) = Z p := by
        change P p old (D p x (P p target x)) = _
        rw [omegaHaarCompletion_reminimize_difference,hx,reverse_separation p old target hd]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    rw [correction,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,hu,reverse_separation p old target hd,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_zero_add]

theorem correction_target (x : H p) (k t : F) :
    P p target (correction p target x k t) = S p (-k) (P p target x) := by
    have hu : P p target (Q p target x) = Z p := by
        change P p target (D p x (P p target x)) = _
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    rw [correction,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,hu,omegaHaarCompletion_reminimize_idem,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem correction_perp (x : H p) (k t : F)
    (ht : t * E p (Q p target x) = k * E p (P p target x)) :
    B p x (correction p target x k t) = 𝟘 := by
    have hu := omegaHaarCompletion_reminimize_residual_pair_zero p target x x
    have hv := (omegaHaarCompletion_pair_comm p _ _).trans hu
    have hp : B p x (P p target x) = E p (P p target x) := by
        calc
            _ = B p (A p (P p target x) (Q p target x)) (P p target x) :=
                congrArg (fun z => B p z (P p target x)) (omegaHaarCompletion_residual_decompose p target x).symm
            _ = _ := by rw [omegaHaarCompletion_pair_add_left,hv,add_zero,omegaHaarCompletion_pair_self]
    have hq : B p x (Q p target x) = E p (Q p target x) := by
        calc
            _ = B p (A p (P p target x) (Q p target x)) (Q p target x) :=
                congrArg (fun z => B p z (Q p target x)) (omegaHaarCompletion_residual_decompose p target x).symm
            _ = _ := by rw [omegaHaarCompletion_pair_add_left,hu,zero_add,omegaHaarCompletion_pair_self]
    rw [correction,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,hp,hq,ht,neg_mul,neg_add_cancel]

theorem correction_energy (x : H p) (k t : F) :
    E p (correction p target x k t) =
        k*k*E p (P p target x) + t*t*E p (Q p target x) := by
    have hu := omegaHaarCompletion_reminimize_residual_pair_zero p target x x
    have hv := (omegaHaarCompletion_pair_comm p _ _).trans hu
    rw [correction,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        hu,hv,omegaHaarCompletion_pair_self,mul_zero,zero_add,add_zero,omegaHaarCompletion_energy_scale,neg_mul_neg]

theorem correction_cost (b c k t : F) (ht : t*c = k*b) :
    c * (k*k*b + t*t*c) = k*k*b*(b+c) := by
    have h₂ : c*(t*t*c) = k*k*b*b := by
        calc
            _ = (t*c)*(t*c) := by rw [mul_mul_mul_comm t c t c,mul_comm c,mul_assoc (t*t)]
            _ = _ := by rw [ht,mul_mul_mul_comm k b k b,mul_assoc (k*k)]
    rw [left_distrib,h₂,mul_comm c,add_comm,left_distrib]

theorem attain_cost (hd : ∀ v, P p target (P p old v) = Z p)
    (x m : H p) (hx : P p old x = Z p) (hm : P p old m = m)
    (hc : 𝟘 < E p (Q p target x)) (k : F) :
    ∃ y, B p x y = 𝟘 ∧ P p old y = m ∧
        P p target (A p x y) = S p (𝟙 + -k) (P p target x) ∧
        E p (P p target (A p x y)) = (𝟙 + -k)*(𝟙 + -k)*E p (P p target x) ∧
        E p (Q p target x)*E p (Q p old y) = k*k*E p (P p target x)*E p x := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := E p (Q p target x)) (Or.inr hc)
    let t := k*E p (P p target x)*i
    have ht : t * E p (Q p target x) = k * E p (P p target x) := by
        rw [show t = _ from rfl,mul_assoc _ i,mul_comm i,hi,mul_one]
    let z := correction p target x k t
    let y := A p m z
    have hxy : B p x y = 𝟘 := by
        have hxm : B p x m = 𝟘 := by
            rw [← hm,← omegaHaarCompletion_reminimize_selfAdjoint,hx,omegaHaarCompletion_pair_zero_left]
        unfold y z
        rw [omegaHaarCompletion_pair_add_right,hxm,zero_add,correction_perp p target x k t ht]
    have hy : P p old y = m := by
        unfold y z
        rw [omegaHaarCompletion_reminimize_add,hm,correction_old p old target hd x hx,
            omegaHaarCompletion_add_zero]
    have hr : Q p old y = z := by
        apply omegaHaarCompletion_pair_ext p
        intro u
        have hh := congrArg (B p u) (omegaHaarCompletion_residual_decompose p old y)
        rw [omegaHaarCompletion_pair_add_right,hy] at hh
        change B p u m + B p u (Q p old y) = B p u (A p m z) at hh
        rw [omegaHaarCompletion_pair_add_right] at hh
        exact add_left_cancel hh
    have hp : P p target (A p x y) = S p (𝟙 + -k) (P p target x) := by
        rw [unretained_part p old target hd,hr,omegaHaarCompletion_reminimize_add,
            correction_target,omegaHaarCompletion_scale_add_scalar,omegaHaarCompletion_scale_one]
    refine ⟨y,hxy,hy,hp,?_,?_⟩
    · rw [hp,omegaHaarCompletion_energy_scale]
    · rw [hr,correction_energy,correction_cost _ _ k t ht,omegaHaarCompletion_reminimize_pythagoras p target x]

end CNNA.PaperFMemoryCost
