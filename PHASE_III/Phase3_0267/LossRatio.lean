import Phase3_0267.GateLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperETemporal.GateLedger
namespace CNNA.PaperELimit.LossRatio

local notation "F" => TreeR QStar

def slope (q e : F) := (𝟙 + -q)*e
def response (q e : F) (x : Bool) := q + slope q e*chance 𝟘 x
def one (q e : F) (f : Gate → Bool) := total (fun g => response q e (f g))
def pair (a b e f : F) :=
  total (fun g => response a e (left g) * response b f (right g))
def excess (q e : F) (x : Gate → Bool) (gs : List Gate) := one q e x gs + -(q*massH gs)
def corrected (a b e f : F) (gs : List Gate) :=
  pair a b e f gs + (a*b)*massH gs + -(b*one a e left gs + a*one b f right gs)

private theorem local_product (a b x y : F) :
    (a+x)*(b+y)+(a*b)*𝟙+ -(b*(a+x)+a*(b+y))=x*y := by
  let A := PE.var TreeN.zero
  let B := PE.var TreeN.one
  let X := PE.var TreeN.two
  let Y := PE.var (TreeN.succ TreeN.two)
  exact polyCheck_sound (lookup [a,b,x,y]) (show polyCheck
    ((A+X)*(B+Y)+(A*B)*PE.one+ -(B*(A+X)+A*(B+Y))) (X*Y) = true from by decide +kernel)

theorem one_factor (q e : F) (x : Gate → Bool) (gs : List Gate) :
    excess q e x gs = slope q e * asReal (tally x gs) := by
  rw [← total_tally]
  unfold excess one massH
  induction gs with
  | nil => rw [total,total,total,mul_zero,mul_zero,neg_zero,add_zero]
  | cons g gs ih =>
    rw [total,total,total,left_distrib q,neg_add,add_add_add_comm,ih,response,mul_one,
      add_right_comm q,add_neg_cancel,zero_add,left_distrib]

private theorem product_bit (x y : Bool) :
    chance 𝟘 x * chance 𝟘 y = chance 𝟘 (x && y) := by
  cases x
  · exact zero_mul _
  · exact one_mul _

theorem pair_factor (a b e f : F) (gs : List Gate) :
    corrected a b e f gs = (slope a e*slope b f)*asReal (tally signals gs) := by
  rw [← total_tally]
  unfold corrected pair massH one
  induction gs with
  | nil => simp only [total,mul_zero,add_zero,neg_zero]
  | cons g gs ih =>
    rw [total,total,total,total,total,left_distrib (a*b),left_distrib b,left_distrib a,
      add_add_add_comm,add_add_add_comm (b*_ ) (b*_ ),neg_add,add_add_add_comm,ih]
    unfold response
    rw [local_product,mul_mul_mul_comm (slope a e),product_bit,← left_distrib]
    rfl

theorem loss_invariance (a b e f : F) (gs : List Gate) :
    corrected a b e f gs * (asReal (tally left gs)*asReal (tally right gs)) =
    asReal (tally signals gs)*(excess a e left gs*excess b f right gs) := by
  rw [pair_factor,one_factor,one_factor,
    mul_mul_mul_comm (slope a e) (asReal (tally left gs)),mul_comm (slope a e*slope b f),
    mul_assoc]

theorem calibrated_exclusion (j : Child (r248Arity TreeN.zero)) (a b e f : F)
    (gs : List Gate) (h : ∀ g ∈ gs, g.a = g.b) : corrected a b e f gs = 𝟘 := by
  have he : tally signals gs = TreeN.zero := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [tally,same_block j g (h g (List.mem_cons_self ..)),ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
      rfl
  rw [pair_factor,he]
  change _ * ofQ (𝟘 : QStar) = _
  rw [ofQ_zero,mul_zero]

end CNNA.PaperELimit.LossRatio
