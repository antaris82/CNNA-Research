import Phase3_0271.ScreenRegister

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NullScreen CNNA.PaperETemporal CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEScreen

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "C" => r173RotationCoord
local notation "A" => Cliff.addV4
local notation "S" => Cliff.smulV4
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => NullPair.pair
local notation "T" => NullPair.rate
local notation "N" => OmegaNode o
local notation "H" => c109Half

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def extractPair (x : V) : ResponseCone.NullPair :=
  (H*(x.y1+x.y2), H*(x.y1 + -x.y2))

theorem extract_stokes (a b r : F) : extractPair (stokes a b r) = (a,b) := by
  dsimp only [extractPair,stokes]
  rw [add_add_add_comm a b a (-b),add_neg_cancel,add_zero,neg_add,neg_neg,
    add_add_add_comm a b (-a) b,add_neg_cancel,zero_add,left_distrib,left_distrib,
    ← right_distrib,← right_distrib,c109_half_double,one_mul,one_mul]

def axialTime (K : ResponseCone.Boost) : F := H*(K.u + K.v)
def axialSpace (K : ResponseCone.Boost) : F := H*(K.u + -K.v)

theorem axial_components (K : ResponseCone.Boost) :
    axialTime K + axialSpace K = K.u ∧ axialTime K + -axialSpace K = K.v := by
  rw [axialTime,axialSpace,← left_distrib,← mul_neg,← left_distrib]
  exact Prod.mk.inj (extract_stokes K.u K.v 𝟘)

theorem axial_unit (K : ResponseCone.Boost) :
    axialTime K * axialTime K + -(axialSpace K * axialSpace K) = 𝟙 := by
  have h (x y : F) : x*x + -(y*y) = (x+y)*(x + -y) := by
    rw [left_distrib,right_distrib,right_distrib,mul_neg,mul_neg,
      mul_comm y x,add_add_add_comm,add_assoc (x*x),← add_assoc (-(x*y)),neg_add_cancel,zero_add]
  rw [h,(axial_components K).1,(axial_components K).2,K.unit]

def liftBoost (K : ResponseCone.Boost) : Lorentz :=
  NullScreen.boost (axialTime K) (axialSpace K) (axial_unit K)

private theorem mix (t x a b : F) :
    t*(a+b)+x*(a + -b) = (t+x)*a+(t + -x)*b ∧
    x*(a+b)+t*(a + -b) = (t+x)*a + -((t + -x)*b) := by
  constructor
  · rw [left_distrib,left_distrib,right_distrib,right_distrib,neg_mul,mul_neg,
      add_add_add_comm]
  · rw [left_distrib,left_distrib,right_distrib,right_distrib,neg_mul,mul_neg,
      neg_add,neg_neg,add_add_add_comm,add_comm (x*a),add_comm (x*b)]

theorem lift_action (K : ResponseCone.Boost) (a b r : F) :
    let w := ResponseCone.boost K (a,b)
    (liftBoost K).run (stokes a b r) = stokes w.1 w.2 r := by
  obtain ⟨hl,hr⟩ := mix (axialTime K) (axialSpace K) a b
  rw [(axial_components K).1,(axial_components K).2] at hl hr
  exact Cliff.v4_ext hl hr rfl rfl

variable (p : N) (q : C)

theorem lift_register (K : ResponseCone.Boost) (k n : TreeN) :
    let X := (liftBoost K).run (reading p q k n)
    extractPair X = ResponseCone.boost K (P p q k n) ∧ X.y3 = T p q k n + T p q k n := by
  dsimp only
  rw [reading,lift_action,extract_stokes]
  exact ⟨rfl,rfl⟩

theorem positive_rate_frame (k n : TreeN) (ht : 𝟘 < T p q k n) :
    let r := T p q k n
    ∃ K : ResponseCone.Boost, (liftBoost K).run (stokes r r r) = reading p q k n := by
  obtain ⟨K,hK⟩ := NullPair.boost p q k n ht
  refine ⟨K,?_⟩
  rw [lift_action,hK]
  rfl

private theorem along (a b : F) (x : V) :
    A (S a x) (S (-𝟙) (S b x)) = S (a + -b) x := by
  apply Cliff.v4_ext <;>
    simp only [Cliff.addV4,Cliff.smulV4,neg_mul,one_mul,right_distrib]

theorem no_fixed_ray (hp : 𝟘 < capacity q) (k n m : TreeN) (L : Lorentz) (x : V)
    (hx : metric x x = 𝟘) (a b : F) :
    ¬ (L.run (reading p q k n) = S a x ∧ L.run (reading p q (s k) m) = S b x) := by
  rintro ⟨h,h'⟩
  have hh := spacelike p q hp k n m L
  dsimp only at hh
  rw [L.add,L.scale,h,h',along,homogeneous,symmetric,homogeneous,hx,mul_zero,mul_zero] at hh
  exact TreeR.lt_irrefl _ hh

end CNNA.PaperEScreen
