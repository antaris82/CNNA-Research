import Phase3_0215.CL113FullEdge
import Phase3_0215.CL113Quartet
-- CL-113 (claim 544f92715d2d47be9fdd55112f6c1260): accepted candidate file candidates/CL-113/544f92715d2d47be9fdd55112f6c1260/CL113Matrix.lean, body verbatim; integrated as native module Phase3_0215.CL113Matrix; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

private theorem gf113_symmetric_action_dot (B : List V) (K : V → V → QStar)
    (hK : ∀ x, InL x B → ∀ y, InL y B → K x y = K y x) (q f : V → QStar) :
    gf113Dot B q (gf113Act K B f) = gf113Dot B (gf113Act K B q) f := by
    unfold gf113Dot gf113Act
    calc
      _ = sumL B (fun x => sumL B (fun y => q x * K x y * f y)) := by
        apply sumL_congr
        intro x _
        rw [← sumL_mul_left]
        apply sumL_congr
        intro y _
        rw [mul_assoc]
      _ = sumL B (fun y => sumL B (fun x => q x * K x y * f y)) := sumL_swap B B _
      _ = _ := by
        apply sumL_congr
        intro y hy
        rw [← sumL_mul_right]
        apply sumL_congr
        intro x hx
        rw [hK x hx y hy,mul_comm (q x)]

def gf113WeightedDtN (a : V) (e : E) (r : QStar) (B : List V)
    (ha : InL a B) (x y : V) : QStar :=
    let u := gf113BaselineSolve a B ha (gf113Chi a e)
    let d := r + -𝟙
    let z := gf113Dot B (gf113Chi a e) u
    let k := inv (𝟙 + d*z)*d
    omegaFiniteDtNMatrix a B ha x y + -(k*(u x*u y))

theorem gf113_weighted_dtn_symmetric (a : V) (e : E) (r : QStar)
    (B : List V) (ha : InL a B) (x y : V) (hx : InL x B) (hy : InL y B) :
    gf113WeightedDtN a e r B ha x y = gf113WeightedDtN a e r B ha y x := by
    unfold gf113WeightedDtN
    dsimp only
    rw [omegaFiniteDtNMatrix_symmetric a B ha x y hx hy,
        mul_comm (gf113BaselineSolve a B ha (gf113Chi a e) x)]

theorem gf113_weighted_dtn_action (a : V) (e : E) (r : QStar)
    (B : List V) (ha : InL a B) (f : V → QStar) (x : V) :
    gf113Act (gf113WeightedDtN a e r B ha) B f x = gf113GroundedWeightedSolve a e r B ha f x := by
    let u := gf113BaselineSolve a B ha (gf113Chi a e)
    let d := r + -𝟙
    let z := gf113Dot B (gf113Chi a e) u
    let k := inv (𝟙 + d*z)*d
    let K := omegaFiniteDtNMatrix a B ha
    have hh : gf113Dot B (gf113Chi a e) (gf113BaselineSolve a B ha f) = gf113Dot B u f :=
        gf113_symmetric_action_dot B K
          (fun x hx y hy => omegaFiniteDtNMatrix_symmetric a B ha x y hx hy) _ f
    change sumL B (fun y => (K x y + -(k*(u x*u y)))*f y) =
      sumL B (fun y => K x y*f y) +
          -(inv (𝟙+d*z)*(d*gf113Dot B (gf113Chi a e) (gf113BaselineSolve a B ha f))*u x)
    rw [hh]
    have hsplit : sumL B (fun y => (K x y + -(k*(u x*u y)))*f y) =
        sumL B (fun y => K x y*f y + -((k*u x)*(u y*f y))) := by
      apply sumL_congr
      intro y _
      rw [right_distrib,neg_mul]
      apply congrArg (fun z : QStar => K x y*f y + -z)
      change (k*(u x*u y))*f y = (k*u x)*(u y*f y)
      simp only [mul_assoc]
    rw [hsplit,sumL_add,sumL_neg,sumL_mul_left]
    have hR : inv (𝟙+d*z)*(d*gf113Dot B u f)*u x = k*(u x*gf113Dot B u f) := by
      change inv (𝟙+d*z)*(d*gf113Dot B u f)*u x =
        (inv (𝟙+d*z)*d)*(u x*gf113Dot B u f)
      rw [← mul_assoc (inv (𝟙+d*z)) d (gf113Dot B u f),
          mul_assoc (inv (𝟙+d*z)*d) (gf113Dot B u f) (u x),mul_comm (gf113Dot B u f) (u x)]
    rw [hR,mul_assoc k]
    rfl


theorem gf113_weighted_dtn_right_inverse (a : V) (e : E) (r : QStar) (hr : 𝟘 < r)
    (B : List V) (ha : InL a B) (hB : NodupL B) (x t : V)
    (hx : InL x B) (ht : InL t B) (hta : a ≠ t) :
    sumL B (fun v => gf113WeightedGreen a e r x v * gf113WeightedDtN a e r B ha v t) =
      pt t x := by
    have h := gf113_grounded_weighted_solve a e r hr B ha hB (pt t) (pt_ne hta) x hx
    have hf : gf113GroundedWeightedSolve a e r B ha (pt t) =
        gf113Act (gf113WeightedDtN a e r B ha) B (pt t) :=
      funext (fun z => (gf113_weighted_dtn_action a e r B ha (pt t) z).symm)
    rw [hf] at h
    rw [← h]
    unfold gf113Act
    apply sumL_congr
    intro v _
    rw [sumL_mul_pt hB ht]

theorem gf113_weighted_dtn_left_inverse (a : V) (e : E) (r : QStar) (hr : 𝟘 < r)
    (B : List V) (ha : InL a B) (hB : NodupL B) (x t : V)
    (hx : InL x B) (ht : InL t B) (hxa : a ≠ x) :
    sumL B (fun v => gf113WeightedDtN a e r B ha x v * gf113WeightedGreen a e r v t) =
      pt t x := by
    rw [pt_comm,← gf113_weighted_dtn_right_inverse a e r hr B ha hB t x ht hx hxa]
    apply sumL_congr
    intro v hv
    rw [gf113_weighted_dtn_symmetric a e r B ha x v hx hv,
        gf113_weighted_symmetric a v t e r,mul_comm]

theorem gf113_full_terminal_matrix_leverage (a : V) (e : E) (B : List V)
    (ha : InL a B) (hB : NodupL B) (hp : InL e.1 B) (hc : InL (gf113Far e) B) :
    gf113Dot B (gf113Chi a e) (gf113BaselineSolve a B ha (gf113Chi a e)) = 𝟙 := by
    let u := gf113BaselineSolve a B ha (gf113Chi a e)
    let v := gf113EdgeLoad a e
    let g := omegaGreenUnitColumn a
    let c := gf113Chi a e
    change gf113Dot B c u = 𝟙
    calc
      _ = gf113Dot B (gf113Act g B v) u := by
        unfold gf113Dot
        apply sumL_congr
        intro x _
        rw [gf113_full_edge_load_solves a e B hB hp hc x]
      _ = gf113Dot B v (gf113Act g B u) :=
        (gf113_symmetric_action_dot B g
          (fun x _ y _ => omegaGreenUnitColumn_symmetric_unconditional a x y) v u).symm
      _ = gf113Dot B c v := by
        unfold gf113Dot
        apply sumL_congr
        intro x hx
        rw [gf113_baseline_solve a B ha hB c (gf113_chi_anchor a e) x hx,mul_comm]
      _ = 𝟙 := gf113_full_edge_leverage a e B hB hp hc

theorem gf113_full_terminal_matrix_denominator (a : V) (e : E) (B : List V) (r : QStar)
    (ha : InL a B) (hB : NodupL B) (hp : InL e.1 B) (hc : InL (gf113Far e) B) :
    𝟙+(r + -𝟙)*gf113Dot B (gf113Chi a e) (gf113BaselineSolve a B ha (gf113Chi a e)) = r := by
    rw [gf113_full_terminal_matrix_leverage a e B ha hB hp hc,mul_one,add_comm,add_assoc,
        neg_add_cancel,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.gf113_weighted_dtn_action
#print axioms LocalStar.Rootless.gf113_weighted_dtn_symmetric
#print axioms LocalStar.Rootless.gf113_weighted_dtn_right_inverse
#print axioms LocalStar.Rootless.gf113_weighted_dtn_left_inverse
#print axioms LocalStar.Rootless.gf113_full_terminal_matrix_leverage
#print axioms LocalStar.Rootless.gf113_full_terminal_matrix_denominator
