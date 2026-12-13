import Kinematics.CompatibilityImports
import Kinematics.Task10Affine
import Kinematics.Task24Final

/-!
# Task 28 — probe 1: continuity of the affine action from the causal order alone

This is a *second-generation* probe: it consumes output of the **affine branch**
(`Task10.GP`, `Task10.pact`, and the already proved causal invariance
`Task10.CLt_poincare`) together with output of the **causal branch**
(`Task24.alexandrovTopology` and the recovery theorem
`Task24.alexandrovTopology_eq_canonical`), and produces something neither branch
alone provides:

* each affine transformation `pact g` is an order isomorphism for the chronological
  relation, hence maps Alexandrov diamonds onto Alexandrov diamonds
  (`Task28.pact_preimage_alexandrovInterval`, `Task28.pact_image_alexandrovInterval`);
* therefore `pact g` is continuous **for the Alexandrov topology**, i.e. by purely
  order-theoretic reasoning, with no use of linearity, of finite dimension, or of any
  norm (`Task28.pact_continuous_alexandrov`);
* combining with the Task-24 identification `τ_Alex = τ_𝒮`, one obtains continuity for
  the canonical carrier topology and a `Homeomorph` (`Task28.pactHomeo`) whose proof of
  continuity no longer uses the linear-algebraic route.

Nothing here is a new definition of a previously available object: the point is the
*derivation path*.  The topological group action of `G_P` on the carrier is recoverable
from the chronological order.
-/

namespace Task28

open Task9 Task10 Task24 Topology

/-! ## Bijectivity of the affine action -/

theorem pact_left_inv (g : GP) (x : Spin) : pact g⁻¹ (pact g x) = x := by
  rw [← pact_mul, inv_mul_cancel, pact_one]

theorem pact_right_inv (g : GP) (x : Spin) : pact g (pact g⁻¹ x) = x := by
  rw [← pact_mul, mul_inv_cancel, pact_one]

/-- Each affine transformation is a bijection of the carrier. -/
theorem pact_bijective (g : GP) : Function.Bijective (pact g) :=
  Function.bijective_iff_has_inverse.2 ⟨pact g⁻¹, pact_left_inv g, pact_right_inv g⟩

/-! ## Diamonds are permuted by the affine group -/

/-- The preimage of a chronological diamond under an affine transformation is a
chronological diamond.  Only `Task10.CLt_poincare` is used. -/
theorem pact_preimage_alexandrovInterval (g : GP) (x y : Spin) :
    pact g ⁻¹' (AlexandrovInterval (pact g x) (pact g y)) = AlexandrovInterval x y := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(CLt_poincare g x z).2 h1, (CLt_poincare g z y).2 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(CLt_poincare g x z).1 h1, (CLt_poincare g z y).1 h2⟩

/-- The preimage of an arbitrary chronological diamond, written with the inverse group
element. -/
theorem pact_preimage_alexandrovInterval' (g : GP) (p q : Spin) :
    pact g ⁻¹' (AlexandrovInterval p q)
      = AlexandrovInterval (pact g⁻¹ p) (pact g⁻¹ q) := by
  have hp : pact g (pact g⁻¹ p) = p := pact_right_inv g p
  have hq : pact g (pact g⁻¹ q) = q := pact_right_inv g q
  calc pact g ⁻¹' (AlexandrovInterval p q)
      = pact g ⁻¹' (AlexandrovInterval (pact g (pact g⁻¹ p)) (pact g (pact g⁻¹ q))) := by
        rw [hp, hq]
    _ = AlexandrovInterval (pact g⁻¹ p) (pact g⁻¹ q) :=
        pact_preimage_alexandrovInterval g _ _

/-- The image of a chronological diamond under an affine transformation is the diamond
between the images. -/
theorem pact_image_alexandrovInterval (g : GP) (x y : Spin) :
    pact g '' (AlexandrovInterval x y) = AlexandrovInterval (pact g x) (pact g y) := by
  rw [← pact_preimage_alexandrovInterval g x y]
  exact Set.image_preimage_eq _ (pact_bijective g).2

/-! ## Continuity derived from the order -/

/-- **Probe 1 (central).**  Every element of the intrinsic affine group acts continuously
for the Alexandrov topology of the intrinsic chronology.  The proof uses only the
order-invariance of the action. -/
theorem pact_continuous_alexandrov (g : GP) :
    @Continuous Spin Spin alexandrovTopology alexandrovTopology (pact g) := by
  have h : ∀ U ∈ alexandrovGenerators, IsOpen[alexandrovTopology] (pact g ⁻¹' U) := by
    rintro U ⟨⟨p, q⟩, rfl⟩
    rw [show (fun pq : Spin × Spin => AlexandrovInterval pq.1 pq.2) (p, q)
        = AlexandrovInterval p q from rfl, pact_preimage_alexandrovInterval' g p q]
    exact isOpen_alexandrov_of_mem_generators (mem_alexandrovGenerators _ _)
  exact continuous_generateFrom_iff.2 h

/-- The same statement transported through the Task-24 recovery theorem: continuity for
the canonical carrier topology, obtained without the linear-algebraic argument. -/
theorem pact_continuous_of_causal (g : GP) : Continuous (pact g) := by
  have h := pact_continuous_alexandrov g
  rwa [alexandrovTopology_eq_canonical] at h

/-- Each affine transformation is a homeomorphism of the carrier; here the continuity of
both directions comes from the chronological order. -/
def pactHomeo (g : GP) : Spin ≃ₜ Spin where
  toFun := pact g
  invFun := pact g⁻¹
  left_inv := pact_left_inv g
  right_inv := pact_right_inv g
  continuous_toFun := pact_continuous_of_causal g
  continuous_invFun := pact_continuous_of_causal g⁻¹

end Task28
