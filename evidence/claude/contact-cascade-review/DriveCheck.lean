import Series
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.DriveCheck
open CNNA.Cascade CNNA.Propagation CNNA.Contact CNNA.Lab CNNA.TransferCheck CNNA.AutoPhase
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "R" => TreeR QStar
variable (p : N)

theorem minusSquare : (-𝟙 : R)*(-𝟙) = 𝟙 := by rw [neg_mul_neg,one_mul]

/-- The unmodified return, with an internal coordinate that changes sign in every cycle. -/
theorem alternatingIsReversed (n : TreeN) (x b : R) :
    B p (V p) (roundTrip p n (state p x b))*gain = -b ↔
    B p (V p) (phase p (roundTrip p n (state p x b)))*gain = b := by
  rw [(binding p n x b).2,(binding p n x b).1,
    circuitExact p _ _ _ _ (one_mul _),circuitExact p _ _ _ _ minusSquare,
    (Cascade.observed p _ _ _).2,(Cascade.observed p _ _ _).2]
  simp only [mul_one,mul_neg]
  constructor
  · intro h
    rw [h,neg_neg]
  · intro h
    have g := congrArg (fun q : R => -q) h
    rwa [neg_neg] at g

/-- Same reading at the external port for both circuits. -/
theorem sameRead (n : TreeN) (x b : R) :
    B p (Contact.U p) (phase p (roundTrip p n (state p x b))) =
    B p (Contact.U p) (roundTrip p n (state p x b)) := by
  rw [(binding p n x b).2,(binding p n x b).1,
    circuitExact p _ _ _ _ (one_mul _),circuitExact p _ _ _ _ minusSquare,
    (Cascade.observed p _ _ _).1,(Cascade.observed p _ _ _).1]

/-- Without any added reflection, an alternating steady state has amplitude ratio -24/25. -/
theorem alternatingRatio (n : TreeN) (x b : R)
    (h : B p (V p) (roundTrip p n (state p x b))*gain = -b) :
    denominator * B p (Contact.U p) (roundTrip p n (state p x b)) = -(numerator*x) := by
  rw [← sameRead]
  exact (measured p n x b).2 ((alternatingIsReversed p n x b).1 h)

/-- Such a steady state exists for every drive amplitude. -/
theorem alternatingExists (n : TreeN) (x : R) :
    ∃ b, B p (V p) (roundTrip p n (state p x b))*gain = -b := by
  obtain ⟨b,h⟩ := (sameDrive p n x).2
  exact ⟨b,(alternatingIsReversed p n x b).2 h⟩

/-- The next cycle with the opposite drive returns to the same coordinate. -/
theorem nextCycle (n : TreeN) (x b : R)
    (h : B p (V p) (roundTrip p n (state p x b))*gain = -b) :
    B p (V p) (roundTrip p n (state p (-x) (-b)))*gain = b ∧
    B p (Contact.U p) (roundTrip p n (state p (-x) (-b))) =
      -(B p (Contact.U p) (roundTrip p n (state p x b))) := by
  rw [(binding p n x b).1,circuitExact p _ _ _ _ (one_mul _),(Cascade.observed p _ _ _).2] at h
  rw [(binding p n x b).1,(binding p n (-x) (-b)).1,
    circuitExact p _ _ _ _ (one_mul _),circuitExact p _ _ _ _ (one_mul _),
    (Cascade.observed p _ _ _).2,(Cascade.observed p _ _ _).1,(Cascade.observed p _ _ _).1]
  have v : outV (-x) (-b) = -(outV x b) := by
    unfold outV
    rw [mul_neg,mul_neg,neg_add]
  have u : outU (-x) (-b) = -(outU x b) := by
    unfold outU
    rw [mul_neg,mul_neg,neg_add]
  rw [v,u]
  refine ⟨?_,rfl⟩
  simp only [neg_mul] at h ⊢
  rw [h,neg_neg]
/-- Turning twice in the same sense gives the sign change for either orientation.
Turning back by the inverse gives none. -/
theorem quarterTurns {X : Type} (neg J : X → X) (h : ∀ x, J (J x) = neg x)
    (hn : ∀ x, neg (neg x) = x) (hc : ∀ x, J (neg x) = neg (J x)) (x : X) :
    J (J x) = neg x ∧ neg (J (neg (J x))) = neg x ∧ neg (J (J x)) = x := by
  refine ⟨h x,?_,?_⟩
  · rw [hc,hn,h]
  · rw [h,hn]

end CNNA.DriveCheck
