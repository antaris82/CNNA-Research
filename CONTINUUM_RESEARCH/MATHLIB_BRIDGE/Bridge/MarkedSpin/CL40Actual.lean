import Bridge.MarkedSpin.CL40Cliff
import Bridge.AlgebraEvaluation
import Bridge.ResponseChart
import Phase3_0126.SpinFaithfulness
import Rootless_Global.G647HaarQuaternionLieBridge
-- CL-40 (claim 581a8cba23634f82935da90498281d3c): accepted candidate CL40Actual.lean, body verbatim; integrated as comparison module Bridge.MarkedSpin.CL40Actual.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

noncomputable section

namespace CL40
open Task9
open LocalStar LocalStar.Rootless Energy FTree Ground
open CSR CRing TField TOField TreeR
open CNNAComparison

private theorem quaternion_add (q r : Quat.H4 R175Scalar) :
    quaternionValue (Quat.addH q r) = quaternionValue q + quaternionValue r := by
  apply Quaternion.ext <;> exact real_add _ _

private theorem quaternion_neg (q : Quat.H4 R175Scalar) :
    quaternionValue (Quat.negH q) = -quaternionValue q := by
  apply Quaternion.ext <;> exact real_neg _

theorem liftQ_add (q r : Quaternion ℝ) : liftQ (q+r) = liftQ q + liftQ r := by
  simp only [liftQ, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    add_smul]
  abel

def actualRead (o : OmegaNode TreeN.zero) (F : R175Frame o)
    (u : OmegaHaarNamedEnergyCompletion o) : Cl3 :=
  liftQ (quaternionValue (p3ea_readH o F u))

theorem actual_left (o : OmegaNode TreeN.zero) (F : R175Frame o)
    (q : Quat.H4 R175Scalar) (u : OmegaHaarNamedEnergyCompletion o) :
    actualRead o F (p3ea_leftH o F q u) =
      liftQ (quaternionValue q) * actualRead o F u := by
  rw [actualRead, p3ea_leftH, p3ea_read_writeH, quaternionValue_mul, liftQ_mul, ← actualRead]

theorem actual_bivector (o : OmegaNode TreeN.zero) (F : R175Frame o)
    (B : r175Biv) (u : OmegaHaarNamedEnergyCompletion o) :
    actualRead o F (r175BivAction o F B u) + actualRead o F (r175BivAction o F B u) =
      -(liftQ (quaternionValue (r175QuatPlus 𝟘 B)) * actualRead o F u +
        actualRead o F u * liftQ (quaternionValue (r175QuatMinus 𝟘 B))) := by
  have h := congrArg (fun q => liftQ (quaternionValue q)) (r175QuaternionAction_global o F B u)
  simp only [quaternion_add, quaternion_neg, quaternionValue_mul, liftQ_add, liftQ_neg, liftQ_mul] at h
  exact h

theorem actual_spatial_bivector (o : OmegaNode TreeN.zero) (F : R175Frame o)
    (B : r175Biv) (u : OmegaHaarNamedEnergyCompletion o)
    (h12 : B.b12 = 𝟘) (h13 : B.b13 = 𝟘) (h14 : B.b14 = 𝟘) :
    let a := liftQ (quaternionValue (r175QuatPlus 𝟘 B))
    let x := actualRead o F u
    actualRead o F (r175BivAction o F B u) + actualRead o F (r175BivAction o F B u) =
      x * a - a * x := by
  have hm : r175QuatMinus 𝟘 B = Quat.negH (r175QuatPlus 𝟘 B) := by
    apply Quat.h4_ext <;>
      simp only [r175QuatPlus, r175QuatMinus, Quat.negH, h12, h13, h14, CSR.zero_add, CRing.neg_zero, CRing.neg_neg]
  dsimp only
  rw [actual_bivector, hm, quaternion_neg, liftQ_neg, _root_.mul_neg]
  abel

theorem actual_signature (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x : R175Coordinates) :
    realValue (r176TwistedPair o (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
      (r175Embed o (p3fFrame4 o b c ρ) x) (r175Embed o (p3fFrame4 o b c ρ) x)) =
      Task11.qN (spinCoordinates x) := by
  rw [actual_spin_form]
  rfl

theorem actual_signature_basis (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) :
    let form := fun s : Spin =>
      realValue (r176TwistedPair o (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
        (r175Embed o (p3fFrame4 o b c ρ) (spinInput s))
        (r175Embed o (p3fFrame4 o b c ρ) (spinInput s)))
    form sOne = 1 ∧ ∀ i : Fin 3, form (Task10.bvec i) = -1 := by
  dsimp only
  constructor
  · rw [actual_signature, spinCoordinates_input]
    exact Task11.lorentz_square_convention.1
  · intro i
    rw [actual_signature, spinCoordinates_input]
    exact Task11.lorentz_square_convention.2 i

def markQ (q : ResponseSpinFixture.LiftedUnit) : Quaternion ℝ :=
  quaternionValue (p3ebHamiltonLift q)

def markCl (q : ResponseSpinFixture.LiftedUnit) : Cl3 := liftQ (markQ q)

theorem marked_lift_mul (q r : ResponseSpinFixture.LiftedUnit) :
    markCl (ResponseSpinFixture.mul q r) = markCl q * markCl r := by
  simp only [markCl, markQ, p3eb_hamilton_lift_mul, quaternionValue_mul, liftQ_mul]

private theorem markQ_unit (q : ResponseSpinFixture.LiftedUnit) :
    markQ q * star (markQ q) = 1 := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;> apply Quaternion.ext <;>
    simp only [markQ, p3ebHamiltonLift, quaternionValue, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_one, Quaternion.imI_one,
      Quaternion.imJ_one, Quaternion.imK_one, real_zero, real_one, real_neg] <;> norm_num

theorem marked_spin_unit (q : ResponseSpinFixture.LiftedUnit) : Task11.IsSpinElem (markCl q) :=
  liftQ_spin_element _ (markQ_unit q) (by
    rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, markQ_unit])

theorem markCl_A : markCl (true,false,false) = bi 0 := by
  simp only [markCl, markQ, p3ebHamiltonLift, quaternionValue, liftQ, real_zero, real_one,
    zero_smul, one_smul, _root_.add_zero, _root_.zero_add]

theorem markCl_B : markCl (false,true,false) = bi 2 := by
  simp only [markCl, markQ, p3ebHamiltonLift, quaternionValue, liftQ, real_zero, real_one,
    zero_smul, one_smul, _root_.zero_add]

theorem markCl_AB : markCl (ResponseSpinFixture.mul (true,false,false) (false,true,false)) =
    -bi 1 := by rw [marked_lift_mul, markCl_A, markCl_B, bi_02]

private theorem markQ_scalar (q : ResponseSpinFixture.LiftedUnit) (x : Quaternion ℝ) :
    (markQ q * x * star (markQ q)).re = x.re := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;>
    simp only [markQ, p3ebHamiltonLift, quaternionValue, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, real_zero, real_one, real_neg] <;> ring

private theorem spin_coord_quat (x : R175Coordinates) :
    spinCoordinates x =
      ((quaternionValue (r175ToHamilton x)).re,
        ![(quaternionValue (r175ToHamilton x)).imI,(quaternionValue (r175ToHamilton x)).imJ,
          (quaternionValue (r175ToHamilton x)).imK]) := rfl

theorem marked_conjugation (q : ResponseSpinFixture.LiftedUnit) (x : R175Coordinates) :
    Task11.spinAct (markCl q) (spinCoordinates x) =
      spinToCl (spinCoordinates (p3ebHamiltonConj q x)) := by
  have h : quaternionValue (r175ToHamilton (p3ebHamiltonConj q x)) =
       markQ q * quaternionValue (r175ToHamilton x) * star (markQ q) := by
    rw [p3ebHamiltonConj, r175ToHamilton_from, quaternionValue_mul, quaternionValue_mul,
      quaternionValue_conj]
    rfl
  rw [markCl, spin_coord_quat x, liftQ_twisted _ _ (markQ_unit q) (markQ_scalar q _),
    spin_coord_quat (p3ebHamiltonConj q x), h]

theorem actual_visible (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (q : ResponseSpinFixture.LiftedUnit) (x : R175Coordinates) :
    spinToCl (spinCoordinates (r175Coords o (p3fFrame4 o b c ρ)
      (p3ebVisibleAct o b (c::ρ) (ResponseSpinFixture.visible q)
        (r175Embed o (p3fFrame4 o b c ρ) x)))) =
      Task11.spinAct (markCl q) (spinCoordinates x) := by
  rw [p3ed_response_all_lifts, r175Coords_embed, marked_conjugation]

end CL40
