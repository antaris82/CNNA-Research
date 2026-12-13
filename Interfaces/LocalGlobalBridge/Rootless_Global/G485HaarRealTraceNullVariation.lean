import Rootless_Global.G482HaarRealLiftDirichlet

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealCylinderTrace_same_null {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (U V : OmegaNode TreeN.zero → TreeR QStar)
    (x : OmegaHaarCompletion q hq) (hU : OmegaRealCylinderTraceOf hq root U x)
    (hV : OmegaRealCylinderTraceOf hq root V x) :
    OmegaSelectedRealMeanSquareNull root q (fun v => U v + -V v) := by
  intro k
  let s := TreeN.succ k
  let t := TreeN.succ s
  let l := TreeN.succ t
  obtain ⟨N,hN⟩ := hU l
  obtain ⟨M,hM⟩ := hV l
  refine ⟨TreeN.maxN N M,fun H hH => ?_⟩
  obtain ⟨f,hf,hu⟩ := hN H (TreeN.le_of_maxN_le_left hH)
  obtain ⟨g,hg,hv⟩ := hM H (TreeN.le_of_maxN_le_right hH)
  let u := fun w : Word (Child q) => U (omegaSelectedWordNode TreeN.zero root w)
  let v := fun w : Word (Child q) => V (omegaSelectedWordNode TreeN.zero root w)
  let a := fun w : Word (Child q) => TreeR.ofQ (f w)
  let b := fun w : Word (Child q) => TreeR.ofQ (g w)
  have hf' : cdist2 (omegaRealTraceCylinderEmbed hq H f) x ≤ TreeR.ofQ (epsq l) := by
    rw [Energy.cdist2_comm (omegaRealTraceCylinderEmbed hq H f) x]
    exact hf
  have hab := Energy.cdist2_tri_eps (k := t) hf' hg
  rw [omegaRealTraceCylinderEmbed_distance] at hab
  have hu' : omegaRealCylinderPair q H (fun w => u w + -a w) (fun w => u w + -a w) ≤ TreeR.ofQ (epsq t) :=
    Energy.le_epsq_mono hu (TreeN.le_of_lt (TreeN.lt_succ_self t))
  have hv' : omegaRealCylinderPair q H (fun w => v w + -b w) (fun w => v w + -b w) ≤ TreeR.ofQ (epsq s) :=
    Energy.le_epsq_mono (Energy.le_epsq_mono hv (TreeN.le_of_lt (TreeN.lt_succ_self t))) (TreeN.le_of_lt (TreeN.lt_succ_self s))
  have huv := omegaRealCylinder_sub_triangle_eps hq H s u a b hu' hab
  have hbv : omegaRealCylinderPair q H (fun w => b w + -v w) (fun w => b w + -v w) ≤ TreeR.ofQ (epsq s) := by
    rw [omegaRealCylinder_sub_reverse H b v]
    exact hv'
  exact TreeR.le_trans (omegaRealCylinder_sub_triangle_eps hq H k u b v huv hbv)
    (TreeR.ofQ_le_ofQ (epsq_le_eps k))

theorem omegaRealCylinderTrace_add_null {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (U V : OmegaNode TreeN.zero → TreeR QStar)
    (x : OmegaHaarCompletion q hq) (hU : OmegaRealCylinderTraceOf hq root U x)
    (hV : OmegaSelectedRealMeanSquareNull root q V) :
    OmegaRealCylinderTraceOf hq root (fun v => U v + V v) x := by
  intro k
  let l := TreeN.succ k
  obtain ⟨N,hN⟩ := hU l
  obtain ⟨M,hM⟩ := hV (l+l)
  refine ⟨TreeN.maxN N M,fun H hH => ?_⟩
  obtain ⟨f,hf,hu⟩ := hN H (TreeN.le_of_maxN_le_left hH)
  refine ⟨f,Energy.le_epsq_mono hf (TreeN.le_of_lt (TreeN.lt_succ_self k)),?_⟩
  let u := fun w : Word (Child q) => U (omegaSelectedWordNode TreeN.zero root w)
  let v := fun w : Word (Child q) => V (omegaSelectedWordNode TreeN.zero root w)
  let a := fun w : Word (Child q) => TreeR.ofQ (f w)
  have hv := hM H (TreeN.le_of_maxN_le_right hH)
  rw [eps_add] at hv
  have he : (fun w => (u w + v w) + -u w) = v := by
    funext w
    rw [add_right_comm,add_neg_cancel,zero_add]
  have hb : omegaRealCylinderPair q H (fun w => (u w + v w) + -u w)
      (fun w => (u w + v w) + -u w) ≤ TreeR.ofQ (epsq l) := by
    rw [he]
    exact hv
  exact omegaRealCylinder_sub_triangle_eps hq H k (fun w => u w + v w) u a hb hu

theorem omegaHaarRealLift_sameTrace_minimum (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (W : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)))
    (hout : ∀ v, ¬ OmegaInCone TreeN.zero root v → W v + -omegaHaarRealLift b root hq hp z label hl x v = 𝟘)
    (hside : OmegaRealSelectedSideConstant root (omegaSelectedChildIndices (TreeN.succ b))
      (fun v => W v + -omegaHaarRealLift b root hq hp z label hl x v))
    (htail : OmegaRealTailTight (fun v => W v + -omegaHaarRealLift b root hq hp z label hl x v))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M) :
    omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) ≤ M := by
  let U := omegaHaarRealLift b root hq hp z label hl x
  let V := fun v => W v + -U v
  have hU := omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x
  have hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V :=
    omegaRealCylinderTrace_same_null hq root W U _ hW hU
  have he : (fun v => U v + V v) = W := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (U v) (W v),add_assoc,add_neg_cancel,add_zero]
  apply omegaHaarRealLift_null_variation_minimum b root hq hp hpos z label hl x V hout hside htail hn M
  rw [he]
  exact hM

theorem omegaHaarRealLift_sameTrace_unique (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (W : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)))
    (hout : ∀ v, ¬ OmegaInCone TreeN.zero root v → W v + -omegaHaarRealLift b root hq hp z label hl x v = 𝟘)
    (hside : OmegaRealSelectedSideConstant root (omegaSelectedChildIndices (TreeN.succ b))
      (fun v => W v + -omegaHaarRealLift b root hq hp z label hl x v))
    (htail : OmegaRealTailTight (fun v => W v + -omegaHaarRealLift b root hq hp z label hl x v))
    (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)) :
    W = omegaHaarRealLift b root hq hp z label hl x := by
  let U := omegaHaarRealLift b root hq hp z label hl x
  let V := fun v => W v + -U v
  have hU := omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x
  have hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V :=
    omegaRealCylinderTrace_same_null hq root W U _ hW hU
  have hd := omegaSelectedRealNull_dense root (TreeN.succ b) hpos V hout hside htail hn
  have he : (fun v => U v + V v) = W := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (U v) (W v),add_assoc,add_neg_cancel,add_zero]
  have hz := omegaHaarRealLift_null_variation_unique b root hq hp z label hl x V hd hn (by rw [he]; exact hM)
  funext v
  have h := congrArg (fun a : TreeR QStar => a + U v) (hz v)
  change (W v + -U v) + U v = 𝟘 + U v at h
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at h
  exact h

end Rootless
end LocalStar
