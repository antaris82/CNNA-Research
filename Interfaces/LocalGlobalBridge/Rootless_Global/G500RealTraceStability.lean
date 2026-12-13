import Rootless_Global.G499HaarCrossSectorMinimum

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealMeanSquareNull_sub {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (V W : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaSelectedRealMeanSquareNull root q V) (hW : OmegaSelectedRealMeanSquareNull root q W) :
    OmegaSelectedRealMeanSquareNull root q (fun v => V v + -W v) := by
  intro k
  let l := TreeN.succ (TreeN.succ k)
  obtain ⟨N,hN⟩ := hV l
  obtain ⟨M,hM⟩ := hW l
  refine ⟨TreeN.maxN N M,fun H hH => ?_⟩
  let a := fun w : Word (Child q) => V (omegaSelectedWordNode TreeN.zero root w)
  let b := fun w : Word (Child q) => W (omegaSelectedWordNode TreeN.zero root w)
  change omegaRealCylinderPair q H (fun w => a w + -b w) (fun w => a w + -b w) ≤ _
  have h := omegaRealCylinderPair_triangle q H hq a (fun w => -b w)
  rw [omegaRealCylinderPair_neg_self] at h
  apply TreeR.le_trans h
  have hh := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hN H (TreeN.le_of_maxN_le_left hH)))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hM H (TreeN.le_of_maxN_le_right hH)))
  rw [omegaRealFourEps_shift k] at hh
  exact hh

theorem omegaRealTrace_distance_of_uniformCylinder {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (U V : OmegaNode TreeN.zero → TreeR QStar)
    (x y : OmegaHaarCompletion q hq) (hU : OmegaRealCylinderTraceOf hq root U x)
    (hV : OmegaRealCylinderTraceOf hq root V y) (k : TreeN)
    (hUV : ∀ H, omegaRealCylinderPair q H
      (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -V (omegaSelectedWordNode TreeN.zero root w))
      (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -V (omegaSelectedWordNode TreeN.zero root w)) ≤
        TreeR.ofQ (epsq (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))))) :
    cdist2 x y ≤ TreeR.ofQ (epsq k) := by
  let s := TreeN.succ k
  let t := TreeN.succ s
  let l := TreeN.succ t
  let m := TreeN.succ l
  obtain ⟨N,hN⟩ := hU m
  obtain ⟨M,hM⟩ := hV m
  let H := TreeN.maxN N M
  obtain ⟨f,hf,hu⟩ := hN H (TreeN.le_maxN_left N M)
  obtain ⟨g,hg,hv⟩ := hM H (TreeN.le_maxN_right N M)
  let a := fun w : Word (Child q) => TreeR.ofQ (f w)
  let b := fun w : Word (Child q) => TreeR.ofQ (g w)
  let u := fun w : Word (Child q) => U (omegaSelectedWordNode TreeN.zero root w)
  let v := fun w : Word (Child q) => V (omegaSelectedWordNode TreeN.zero root w)
  have ha : omegaRealCylinderPair q H (fun w => a w + -u w) (fun w => a w + -u w) ≤ TreeR.ofQ (epsq m) := by
    rw [omegaRealCylinder_sub_reverse H a u]
    exact hu
  have hab := omegaRealCylinder_sub_triangle_eps hq H l a u v ha (hUV H)
  have hv' : omegaRealCylinderPair q H (fun w => v w + -b w) (fun w => v w + -b w) ≤ TreeR.ofQ (epsq l) :=
    Energy.le_epsq_mono hv (TreeN.le_of_lt (TreeN.lt_succ_self l))
  have hfg : cdist2 (omegaRealTraceCylinderEmbed hq H f) (omegaRealTraceCylinderEmbed hq H g) ≤ TreeR.ofQ (epsq t) := by
    rw [omegaRealTraceCylinderEmbed_distance]
    exact omegaRealCylinder_sub_triangle_eps hq H t a v b hab hv'
  have hf' : cdist2 x (omegaRealTraceCylinderEmbed hq H f) ≤ TreeR.ofQ (epsq t) :=
    Energy.le_epsq_mono (Energy.le_epsq_mono hf (TreeN.le_of_lt (TreeN.lt_succ_self l))) (TreeN.le_of_lt (TreeN.lt_succ_self t))
  have hg' : cdist2 (omegaRealTraceCylinderEmbed hq H g) y ≤ TreeR.ofQ (epsq s) := by
    rw [Energy.cdist2_comm (omegaRealTraceCylinderEmbed hq H g) y]
    exact Energy.le_epsq_mono (Energy.le_epsq_mono (Energy.le_epsq_mono hg (TreeN.le_of_lt (TreeN.lt_succ_self l)))
      (TreeN.le_of_lt (TreeN.lt_succ_self t))) (TreeN.le_of_lt (TreeN.lt_succ_self s))
  exact Energy.cdist2_tri_eps (k := k) (Energy.cdist2_tri_eps (k := s) hf' hfg) hg'

theorem omegaRealTrace_uniformApprox_limit {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (A : TreeN → OmegaNode TreeN.zero → TreeR QStar) (a : TreeN → OmegaHaarCompletion q hq)
    (x : OmegaHaarCompletion q hq) (hA : ∀ n, OmegaRealCylinderTraceOf hq root (A n) (a n))
    (happrox : ∀ k, ∃ n, cdist2 x (a n) ≤ TreeR.ofQ (epsq k) ∧
      ∀ H, omegaRealCylinderPair q H
        (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -A n (omegaSelectedWordNode TreeN.zero root w))
        (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -A n (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (epsq k)) :
    OmegaRealCylinderTraceOf hq root U x := by
  intro k
  let l := TreeN.succ k
  obtain ⟨n,hn,hc⟩ := happrox l
  obtain ⟨N,hN⟩ := hA n l
  refine ⟨N,fun H hH => ?_⟩
  obtain ⟨f,hf,hu⟩ := hN H hH
  refine ⟨f,Energy.cdist2_tri_eps (k := k) hn hf,?_⟩
  exact omegaRealCylinder_sub_triangle_eps hq H k
    (fun w => U (omegaSelectedWordNode TreeN.zero root w))
    (fun w => A n (omegaSelectedWordNode TreeN.zero root w)) (fun w => TreeR.ofQ (f w)) (hc H) hu

end Rootless
end LocalStar
