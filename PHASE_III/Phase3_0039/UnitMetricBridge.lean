import Phase3_0038.PrefixBridge
import Phase3_0038.CylinderLimit
import LocalStar.GlobalResistance
import Rootless_Global.G696HaarCriticalGreenResistance
import Foundation.WordAlgebra

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open FTree

theorem p3ao_common_depth_diverge {q : TreeN} (a c m : Word (Child q))
    (hd : Diverge a c) (h : Word.depth a = Word.depth c) :
    r165CommonPrefixDepth (appL a m) (appL c m) = Word.depth m := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact r165CommonPrefixDepth_self m
    | cons y c => exact False.elim (TreeN.succ_ne_zero _ h.symm)
  | cons x a ih =>
    cases c with
    | nil => exact False.elim (TreeN.succ_ne_zero _ h)
    | cons y c =>
      have hn : x :: a ≠ y :: c := by
        intro he
        have hz := hd [] [] (x :: a) rfl he.symm
        cases hz
      have hn' : x :: appL a m ≠ y :: appL c m := by
        intro he
        exact hn (appL_cancel_right (x :: a) (y :: c) he)
      change r165CommonPrefixDepth (x :: appL a m) (y :: appL c m) = Word.depth m
      rw [r165CommonPrefixDepth_step x y _ _ hn']
      exact ih c (diverge_sym (diverge_tail (diverge_sym (diverge_tail hd)))) (TreeN.succ_injective h)

theorem p3ao_common_depth_lca {q : TreeN} {u v a c m : Word (Child q)}
    (h : DivergeAt u v a c m) (he : Word.depth u = Word.depth v) :
    r165CommonPrefixDepth u v = Word.depth m := by
  rw [h.left,h.right] at he ⊢
  rw [WordAlg.depth_appL,WordAlg.depth_appL] at he
  exact p3ao_common_depth_diverge a c m h.div (TreeN.add_right_cancel he)

theorem p3ao_bdR_common_depth {q : TreeN} (T : FTree q) {u v : Word (Child q)}
    (hu : InL u T.verts) (hv : InL v T.verts) (he : Word.depth u = Word.depth v) :
    bdR T u v = (𝟙+𝟙)*(natCast (Word.depth u) + -natCast (r165CommonPrefixDepth u v)) := by
  obtain ⟨a,c,m,h⟩ := lca_exists u v
  have hq : depthQ u = depthQ v := by rw [depthQ_eq_natCast,depthQ_eq_natCast,he]
  rw [bdR_formula T hu hv hq h,depthQ_eq_natCast,depthQ_eq_natCast,p3ao_common_depth_lca h he]

theorem p3ao_globalR_common_depth {q : TreeN} (u v : Word (Child q))
    (he : Word.depth u = Word.depth v) :
    globalR u v = (𝟙+𝟙)*(natCast (Word.depth u) + -natCast (r165CommonPrefixDepth u v)) :=
  p3ao_bdR_common_depth (pairHull u v) (pairHull_left u v) (pairHull_right u v) he

theorem p3ao_globalR_ray_cap {q : TreeN} (r s : Ray (Child q)) (n : TreeN) :
    globalR (Ray.prefixAt r n) (Ray.prefixAt s n) =
      (𝟙+𝟙)*(natCast n + -natCast (p3amPrefixCap r s n)) := by
  have he : Word.depth (Ray.prefixAt r n) = Word.depth (Ray.prefixAt s n) := by
    rw [Ray.depth_prefixAt,Ray.depth_prefixAt]
  rw [p3ao_globalR_common_depth _ _ he,Ray.depth_prefixAt,← p3am_cap_is_common_depth]

theorem p3ao_upper_word {K : Type} [TOField K] {q : TreeN} (S : P3amScale K)
    (r s : Ray (Child q)) (n : TreeN) :
    p3amUpper S r s n = S.weight (r165CommonPrefixDepth (Ray.prefixAt r n) (Ray.prefixAt s n)) := by
  unfold p3amUpper
  rw [p3am_cap_is_common_depth]

theorem p3ao_green_resistance_unit {b : TreeN} (n : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (a c : Word (Child (TreeN.succ b))) (ha : Word.depth a = n) (hc : Word.depth c = n) (hne : a ≠ c) :
    natCast b * r182Resistance b n a c = natCast b * globalR a c + (𝟙+𝟙) := by
  rw [r182Resistance_scaled b n hb a c ha hc hne,p3ao_globalR_common_depth a c (ha.trans hc.symm),ha,
    left_distrib,mul_one,mul_left_comm (natCast b : QStar) (𝟙+𝟙)]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ao_common_depth_diverge
#print axioms LocalStar.Rootless.p3ao_common_depth_lca
#print axioms LocalStar.Rootless.p3ao_bdR_common_depth
#print axioms LocalStar.Rootless.p3ao_globalR_common_depth
#print axioms LocalStar.Rootless.p3ao_globalR_ray_cap
#print axioms LocalStar.Rootless.p3ao_upper_word
#print axioms LocalStar.Rootless.p3ao_green_resistance_unit
