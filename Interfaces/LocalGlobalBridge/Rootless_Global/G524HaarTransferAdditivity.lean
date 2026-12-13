import Rootless_Global.G522NestedNullTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealMeanSquareNull_add {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (V W : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaSelectedRealMeanSquareNull root q V) (hW : OmegaSelectedRealMeanSquareNull root q W) :
    OmegaSelectedRealMeanSquareNull root q (fun v => V v + W v) := by
  intro k
  let l := TreeN.succ (TreeN.succ k)
  obtain ⟨N,hN⟩ := hV l
  obtain ⟨M,hM⟩ := hW l
  refine ⟨TreeN.maxN N M,fun H hH => ?_⟩
  let a := fun w : Word (Child q) => V (omegaSelectedWordNode TreeN.zero root w)
  let b := fun w : Word (Child q) => W (omegaSelectedWordNode TreeN.zero root w)
  change omegaRealCylinderPair q H (fun w => a w + b w) (fun w => a w + b w) ≤ _
  apply TreeR.le_trans (omegaRealCylinderPair_triangle q H hq a b)
  have hh := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hN H (TreeN.le_of_maxN_le_left hH)))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hM H (TreeN.le_of_maxN_le_right hH)))
  rw [omegaRealFourEps_shift k] at hh
  exact hh

theorem omegaHaarSectorTransfer_add (b d : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x t : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl (Comp.add x t) =
      Comp.add (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x) (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl t) := by
  let a := omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x
  let c := omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl t
  let U := omegaHaarRealLift b root hq hp z label hl x
  let V := omegaHaarRealLift b root hq hp z label hl t
  let A := omegaHaarRealLift d other hr hs z label hl a
  let C := omegaHaarRealLift d other hr hs z label hl c
  have hU := omegaRealCylinderTrace_same_null hr other U A _
    (omegaHaarSectorTransfer_sameTrace b d root other hq hp hr hs hposr z label hl x)
    (omegaHaarRealLift_trace_projected d other hr hs hposr z label hl a)
  have hV := omegaRealCylinderTrace_same_null hr other V C _
    (omegaHaarSectorTransfer_sameTrace b d root other hq hp hr hs hposr z label hl t)
    (omegaHaarRealLift_trace_projected d other hr hs hposr z label hl c)
  have hn := omegaRealMeanSquareNull_add hr other (fun v => U v + -A v) (fun v => V v + -C v) hU hV
  have he : (fun v => (U v + -A v) + (V v + -C v)) =
      fun v => (U v + V v) + -(A v + C v) := by
    funext v
    exact LocalStar.sub_add_sub_comm (U v) (A v) (V v) (C v)
  rw [he] at hn
  have htarget := omegaHaarRealLift_trace_projected d other hr hs hposr z label hl (Comp.add a c)
  have ha : omegaHaarFormBalanceProjection hr hs a = a :=
    omegaHaarSectorTransfer_projection_fixed b d root other hq hp hr hs hposr z label hl x
  have hc : omegaHaarFormBalanceProjection hr hs c = c :=
    omegaHaarSectorTransfer_projection_fixed b d root other hq hp hr hs hposr z label hl t
  rw [omegaHaarFormBalanceProjection_add hr hs a c,ha,hc,
    omegaHaarRealLift_add d other hr hs z label hl a c] at htarget
  have htrace := omegaRealCylinderTrace_of_nullDifference hr other (fun v => A v + C v) (fun v => U v + V v) _ htarget hn
  apply omegaHaarSectorTransfer_eq_of_trace b d root other hq hp hr hs hposr z label hl (Comp.add x t)
  rw [omegaHaarRealLift_add]
  exact htrace

end Rootless
end LocalStar
