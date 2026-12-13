import Phase3_0097.CoreIteration

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

def p3cuConstantPosition (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar) : R186DiracCore q :=
  (FinPot.zero,omegaCylinderCodePot hq (omegaHaarConstantCode q a))

theorem p3cu_constant_position_read (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar) :
    (p3cuConstantPosition q hq a).2.fn [] = a :=
  omegaHaarConstantCodePot_nil q hq a

theorem p3cu_constant_position_radical (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar) (v : R186DiracCore q) :
    r186DiracPair q (p3cuConstantPosition q hq a) v = 𝟘 := by
  unfold r186DiracPair omegaHaarFiniteEnergyPair
  change omegaHaarWeightedPair FinPot.zero v.1 +
    omegaHaarWeightedPair (omegaHaarSpectralPot (omegaCylinderCodePot hq (omegaHaarConstantCode q a))) v.2 = 𝟘
  rw [omegaHaarWeightedPair_congr (omegaHaarSpectralPot_constant q hq a) (FinPot.Eqv.refl v.2)]
  have hz (w : FinPot q) : omegaHaarWeightedPair FinPot.zero w = 𝟘 := by
    apply omegaHaarWeightedPair_zero_of_product
    intro x
    change (𝟘 : QStar)*w.fn x = 𝟘
    rw [zero_mul]
  rw [hz,hz,zero_add]

theorem p3cu_constant_position_not_pointwise_zero (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar)
    (ha : a ≠ 𝟘) : ¬ FinPot.Eqv (p3cuConstantPosition q hq a).2 FinPot.zero := by
  intro h
  apply ha
  have e := h []
  change (p3cuConstantPosition q hq a).2.fn [] = 𝟘 at e
  rw [p3cu_constant_position_read] at e
  exact e

theorem p3cu_constant_position_frozen (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a k : QStar) (n : TreeN) :
    let u := p3cuConstantPosition q hq a
    let v := p3cuCoreIterate q k n u
    (v.2.fn [],v.1.fn []) = (a,𝟘) := by
  dsimp only
  rw [p3cu_core_iterate_constant]
  change ((p3cuConstantPosition q hq a).2.fn [],𝟘) = _
  rw [p3cu_constant_position_read]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cuConstantPosition
#print axioms LocalStar.Rootless.p3cu_constant_position_read
#print axioms LocalStar.Rootless.p3cu_constant_position_radical
#print axioms LocalStar.Rootless.p3cu_constant_position_not_pointwise_zero
#print axioms LocalStar.Rootless.p3cu_constant_position_frozen
