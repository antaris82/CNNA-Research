import Phase3_0107.DepthContraction
import RESEARCH_R237_GENESIS_DYNAMICS.R237_Translation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem cnnaPast_prefix_distance {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (w a b : Word (Child q)) (h : Word.depth a = Word.depth b) :
    omegaWordLevelCount q (Word.depth w) * r181CylinderDistance (appL a w) (appL b w) =
      r181CylinderDistance a b := by
  induction w generalizing a b with
  | nil =>
    change 𝟙 * r181CylinderDistance (appL a []) (appL b []) = _
    rw [appL_nil,appL_nil,one_mul]
  | cons c w ih =>
    have hd : Word.depth (appL a [c]) = Word.depth (appL b [c]) := by
      rw [WordAlg.depth_appL,WordAlg.depth_appL,h]
    have ha : appL a (c::w) = appL (appL a [c]) w := (appL_assoc a [c] w).symm
    have hb : appL b (c::w) = appL (appL b [c]) w := (appL_assoc b [c] w).symm
    rw [ha,hb]
    change (natCast q*omegaWordLevelCount q (Word.depth w)) *
      r181CylinderDistance (appL (appL a [c]) w) (appL (appL b [c]) w) = _
    rw [mul_assoc,ih _ _ hd,cnnaDepth_distance_into_child hq c a b h]

theorem cnnaPast_prefix_separation {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (w a b : Word (Child q)) (h : Word.depth a = Word.depth b) (hne : a ≠ b) :
    omegaWordLevelCount q (Word.depth w) * r181CylinderDistance (appL a w) (appL b w) ≠ 𝟘 := by
  rw [cnnaPast_prefix_distance hq w a b h]
  exact fun hz => hne ((r181CylinderDistance_zero_iff hq a b).mp hz)

theorem cnnaPast_height_moved (v : OmegaNode TreeN.zero) (n : TreeN) :
    omegaHeight TreeN.zero (omegaTranslate TreeN.zero (-TreeZ.ofN n) v) =
      omegaHeight TreeN.zero v + -TreeZ.ofN n :=
  r237_height_translate _ _

section
open PolyId

private def twoP : PE := PE.one+PE.one
private def threeP : PE := twoP+PE.one
private def fourP : PE := threeP+PE.one
private def fiveP : PE := fourP+PE.one
private def uP : PE := PE.var TreeN.zero
private def vP : PE := PE.var TreeN.one
private def wP : PE := PE.var TreeN.two
private def midP (u v w : PE) := twoP*u+twoP*v+w

def cnnaGasketMidNumerator (u v w : QStar) : QStar :=
  (𝟙+𝟙)*u+(𝟙+𝟙)*v+w

private theorem cnnaGasket_mid_cert :
    polyCheck (fourP*midP uP vP wP)
      (fiveP*uP+fiveP*vP+midP uP wP vP+midP vP wP uP) = true := by decide +kernel

theorem cnnaGasket_glued_harmonic (u v w : QStar) :
    (((𝟙+𝟙)+𝟙)+𝟙)*cnnaGasketMidNumerator u v w =
      ((((𝟙+𝟙)+𝟙)+𝟙)+𝟙)*u+((((𝟙+𝟙)+𝟙)+𝟙)+𝟙)*v+
        cnnaGasketMidNumerator u w v+cnnaGasketMidNumerator v w u :=
  polyCheck_sound (lookup [u,v,w]) cnnaGasket_mid_cert

private theorem cnnaGasket_current_cert :
    polyCheck (fiveP*(twoP*uP) + -midP uP vP wP + -midP uP wP vP)
      (threeP*(twoP*uP + -vP + -wP)) = true := by decide +kernel

theorem cnnaGasket_glued_current (u v w : QStar) :
    ((((𝟙+𝟙)+𝟙)+𝟙)+𝟙)*((𝟙+𝟙)*u) +
      -cnnaGasketMidNumerator u v w + -cnnaGasketMidNumerator u w v =
      ((𝟙+𝟙)+𝟙)*((𝟙+𝟙)*u + -v + -w) :=
  polyCheck_sound (lookup [u,v,w]) cnnaGasket_current_cert
end

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaPast_prefix_distance
#print axioms LocalStar.Rootless.cnnaPast_prefix_separation
#print axioms LocalStar.Rootless.cnnaPast_height_moved
#print axioms LocalStar.Rootless.cnnaGasket_glued_harmonic
#print axioms LocalStar.Rootless.cnnaGasket_glued_current

#print axioms LocalStar.Rootless.cnnaGasketMidNumerator
