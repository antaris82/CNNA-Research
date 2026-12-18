import Rootless_Global.G734GreenOverlapAndDtNInverse
import Phase3_0193.GenesisFoilPulledFeedback
-- CL-113 (claim 544f92715d2d47be9fdd55112f6c1260): accepted candidate file candidates/CL-113/544f92715d2d47be9fdd55112f6c1260/CL113Update.lean, body verbatim; integrated as native module Phase3_0215.CL113Update.

open CSR CRing TField TOField ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

def gf113Chi (a : V) (e : E) (x : V) : QStar :=
    if memB e (omegaComputedPairHullEdges a x) then 𝟙 else 𝟘

def gf113WeightedGreen (a : V) (e : E) (r : QStar) (x y : V) : QStar :=
    sumL (omegaComputedPairHullEdges a y)
        (fun f => gf113Chi a f x * (if f = e then r else 𝟙))

private theorem gf113_count {α : Type} (p : α → Bool) (L : List α) :
    sumL L (fun e => if p e then (𝟙 : QStar) else 𝟘) = natCast (countP p L) := by
    induction L with
    | nil => rfl
    | cons e L ih =>
        rw [sumL_cons]
        cases hb : p e
        · rw [countP, hb]
          change (𝟘 : QStar) + sumL L _ = natCast (countP p L)
          rw [zero_add, ih]
        · rw [countP, hb]
          change (𝟙 : QStar) + sumL L _ = natCast (TreeN.succ (countP p L))
          rw [ih]
          rfl

theorem gf113_rank_one (a x y : V) (e : E) (r : QStar) :
    gf113WeightedGreen a e r x y =
        omegaGreenUnitColumn a x y + (r + -𝟙) * (gf113Chi a e x * gf113Chi a e y) := by
    let L := omegaComputedPairHullEdges a y
    have hh : ∀ f : E, (if f = e then r else 𝟙) =
        𝟙 + (r + -𝟙) * LocalStar.pt e f := by
        intro f
        by_cases h : f = e
        · subst f
          rw [ite_eq_left rfl, LocalStar.pt_self, mul_one, add_comm, add_assoc,
              neg_add_cancel, add_zero]
        · rw [ite_eq_right h, LocalStar.pt_ne h, mul_zero, add_zero]
    unfold gf113WeightedGreen
    change sumL L _ = _
    simp only [hh, left_distrib, mul_one]
    rw [sumL_add]
    have hbase : sumL L (fun f => gf113Chi a f x) = omegaGreenUnitColumn a x y := by
        rw [r190Green_common_edge_count]
        exact gf113_count _ _
    rw [hbase]
    have hlin : sumL L (fun f => gf113Chi a f x * ((r + -𝟙) * LocalStar.pt e f)) =
        (r + -𝟙) * sumL L (fun f => LocalStar.pt e f * gf113Chi a f x) := by
        rw [← sumL_mul_left]
        apply sumL_congr
        intro f _
        rw [mul_comm (gf113Chi a f x), mul_assoc]
    have hn : NodupL L := omegaConfluentPath_edges_nodup a y (omegaComputedConfluentPath a y)
    rw [hlin, sumL_pt hn]
    have hi : ind (memB e L) = gf113Chi a e y := by
        change ind (memB e L) = (if memB e L then 𝟙 else 𝟘)
        cases hb : memB e L <;> rfl
    rw [hi]
    rw [mul_comm (gf113Chi a e y) (gf113Chi a e x)]

theorem gf113_unit (a x y : V) (e : E) :
    gf113WeightedGreen a e 𝟙 x y = omegaGreenUnitColumn a x y := by
    rw [gf113_rank_one, add_neg_cancel, zero_mul, add_zero]

theorem gf113_weighted_symmetric (a x y : V) (e : E) (r : QStar) :
    gf113WeightedGreen a e r x y = gf113WeightedGreen a e r y x := by
    rw [gf113_rank_one, gf113_rank_one, omegaGreenUnitColumn_symmetric_unconditional a x y,
        mul_comm (gf113Chi a e x) (gf113Chi a e y)]

def gf113Distance (a : V) (e : E) (r : QStar) (x y : V) : QStar :=
    (gf113WeightedGreen a e r x x + gf113WeightedGreen a e r y y) +
        -(gf113WeightedGreen a e r x y + gf113WeightedGreen a e r x y)

private theorem gf113_distance_poly (u v b h i j : QStar) :
    ((u+h*(i*i)) + (v+h*(j*j))) + -((b+h*(i*j))+(b+h*(i*j))) =
        (u+v) + -(b+b) + h*((i + -j)*(i + -j)) := by
    let a := PE.var TreeN.zero
    let c := PE.var (TreeN.succ TreeN.zero)
    let d := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
    let k := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
    let m := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
    let n := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))
    have hc : polyCheck (((a+k*(m*m))+(c+k*(n*n))) + -((d+k*(m*n))+(d+k*(m*n))))
        ((a+c) + -(d+d) + k*((m + -n)*(m + -n))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u,v,b,h,i,j]) hc

theorem gf113_distance_update (a x y : V) (e : E) (r : QStar) :
    gf113Distance a e r x y = natCast (omegaComputedDistance x y) +
        (r + -𝟙) * ((gf113Chi a e x + -gf113Chi a e y)*(gf113Chi a e x + -gf113Chi a e y)) := by
    unfold gf113Distance
    simp only [gf113_rank_one]
    rw [gf113_distance_poly, ← omegaGreenDipoleQuadratic_eq_distance a x y]
    rfl

end LocalStar.Rootless
