import Rootless_Global.G0j17IntrinsicPolarization

open CSR CRing TField TOField ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

theorem harm_smul (T : FTree b) {B : Word (Child b) → Bool}
    (hB : T.BNonempty B) (a : QStar) (f : Word (Child b) → QStar) :
    ∀ w, InL w T.verts →
      T.harm B (fun x => a * f x) w = a * T.harm B f w := by
  apply harm_eq T hB
  refine ⟨?_, ?_⟩
  · intro w hw hb
    change a * harm T B f w = a * f w
    rw [(harm_spec T hB f).1 w hw hb]
  · intro w hw hb
    change actT T (fun x => a * harm T B f x) w = 𝟘
    rw [actT_smul, (harm_spec T hB f).2 w hw hb, mul_zero]

end FTree

namespace Rootless

variable {b d : TreeN}
variable {hb : TreeN.PathLT TreeN.zero b} {hd : TreeN.PathLT TreeN.zero d}

/-- Chart-free polarization relation: the three scalar energies are intrinsic. -/
def OmegaFiniteFreeCrossEnergy
    (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar) : Prop :=
  ∃ E F G : QStar,
    OmegaFiniteFreeEnergy vs g E ∧
    OmegaFiniteFreeEnergy vs h F ∧
    OmegaFiniteFreeEnergy vs (fun v => g v + h v) G ∧
    G = E + (𝟙 + 𝟙) * B + F

theorem omegaFiniteFreeCrossEnergy_cancel
    (E F G B D : QStar)
    (hB : G = E + (𝟙 + 𝟙) * B + F)
    (hD : G = E + (𝟙 + 𝟙) * D + F) : B = D := by
  have h : E + (𝟙 + 𝟙) * B + F = E + (𝟙 + 𝟙) * D + F :=
    hB.symm.trans hD
  have h' : E + (𝟙 + 𝟙) * B = E + (𝟙 + 𝟙) * D :=
    CRing.add_right_cancel h
  have h'' : (𝟙 + 𝟙) * B = (𝟙 + 𝟙) * D :=
    CRing.add_left_cancel h'
  exact TField.mul_left_cancel' (two_ne_zero' (K := QStar)) h''

theorem omegaFiniteFreeCrossEnergy_unique
    (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar) (B D : QStar)
    (hB : OmegaFiniteFreeCrossEnergy vs g h B)
    (hD : OmegaFiniteFreeCrossEnergy vs g h D) : B = D := by
  obtain ⟨E, F, G, hE, hF, hG, hPol⟩ := hB
  obtain ⟨E', F', G', hE', hF', hG', hPol'⟩ := hD
  have he : E = E' := omegaFiniteFreeEnergy_unique vs g E E' hE hE'
  have hf : F = F' := omegaFiniteFreeEnergy_unique vs h F F' hF hF'
  have hg : G = G' := omegaFiniteFreeEnergy_unique vs (fun v => g v + h v) G G' hG hG'
  rw [← he, ← hf, ← hg] at hPol'
  exact omegaFiniteFreeCrossEnergy_cancel E F G B D hPol hPol'

theorem omegaFiniteFreeCrossEnergy_of_chart
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g h : OmegaNode TreeN.zero → QStar)
    (E F G : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hF : OmegaFiniteFreeEnergy vs h F)
    (hG : OmegaFiniteFreeEnergy vs (fun v => g v + h v) G) :
    OmegaFiniteFreeCrossEnergy vs g h
      (omegaChartFreeCrossEnergy C
        (fun w => g (omegaChartVertex C w))
        (fun w => h (omegaChartVertex C w))) := by
  exact ⟨E, F, G, hE, hF, hG,
    omegaFiniteFreeEnergy_polarization_chart vs hne C hcover g h E F G hE hF hG⟩

theorem omegaFiniteFreeCrossEnergy_exists
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    ∃ B : QStar, OmegaFiniteFreeCrossEnergy vs g h B := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  obtain ⟨E, hE⟩ := omegaFiniteFreeEnergy_exists vs hne g
  obtain ⟨F, hF⟩ := omegaFiniteFreeEnergy_exists vs hne h
  obtain ⟨G, hG⟩ := omegaFiniteFreeEnergy_exists vs hne (fun v => g v + h v)
  exact ⟨omegaChartFreeCrossEnergy C
    (fun w => g (omegaChartVertex C w))
    (fun w => h (omegaChartVertex C w)),
    omegaFiniteFreeCrossEnergy_of_chart vs hne C hcover g h E F G hE hF hG⟩

theorem omegaFiniteFreeCrossEnergy_chart_value
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hB : OmegaFiniteFreeCrossEnergy vs g h B) :
    B = omegaChartFreeCrossEnergy C
      (fun w => g (omegaChartVertex C w))
      (fun w => h (omegaChartVertex C w)) := by
  obtain ⟨E, F, G, hE, hF, hG, hPol⟩ := hB
  exact omegaFiniteFreeCrossEnergy_cancel E F G B
    (omegaChartFreeCrossEnergy C
      (fun w => g (omegaChartVertex C w))
      (fun w => h (omegaChartVertex C w)))
    hPol (omegaFiniteFreeEnergy_polarization_chart vs hne C hcover
      g h E F G hE hF hG)

theorem omegaChartFreeCrossEnergy_independent
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (hcoverC : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (hcoverD : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w D.terminals.list ∧ omegaChartVertex D w = v)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaChartFreeCrossEnergy C
        (fun w => g (omegaChartVertex C w))
        (fun w => h (omegaChartVertex C w)) =
      omegaChartFreeCrossEnergy D
        (fun w => g (omegaChartVertex D w))
        (fun w => h (omegaChartVertex D w)) := by
  obtain ⟨E, hE⟩ := omegaFiniteFreeEnergy_exists vs hne g
  obtain ⟨F, hF⟩ := omegaFiniteFreeEnergy_exists vs hne h
  obtain ⟨G, hG⟩ := omegaFiniteFreeEnergy_exists vs hne (fun v => g v + h v)
  exact omegaFiniteFreeCrossEnergy_unique vs g h _ _
    (omegaFiniteFreeCrossEnergy_of_chart vs hne C hcoverC g h E F G hE hF hG)
    (omegaFiniteFreeCrossEnergy_of_chart vs hne D hcoverD g h E F G hE hF hG)

theorem omegaFiniteFreeCrossEnergy_symm
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hB : OmegaFiniteFreeCrossEnergy vs g h B) :
    OmegaFiniteFreeCrossEnergy vs h g B := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  have he : B = omegaChartFreeCrossEnergy C
      (fun w => g (omegaChartVertex C w))
      (fun w => h (omegaChartVertex C w)) :=
    omegaFiniteFreeCrossEnergy_chart_value vs hne C hcover g h B hB
  have he' : B = omegaChartFreeCrossEnergy C
      (fun w => h (omegaChartVertex C w))
      (fun w => g (omegaChartVertex C w)) :=
    he.trans (omegaChartFreeCrossEnergy_symm C _ _)
  obtain ⟨E, hE⟩ := omegaFiniteFreeEnergy_exists vs hne h
  obtain ⟨F, hF⟩ := omegaFiniteFreeEnergy_exists vs hne g
  obtain ⟨G, hG⟩ := omegaFiniteFreeEnergy_exists vs hne (fun v => h v + g v)
  rw [he']
  exact omegaFiniteFreeCrossEnergy_of_chart vs hne C hcover h g E F G hE hF hG

theorem omegaFiniteFreeCrossEnergy_add_left
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h k : OmegaNode TreeN.zero → QStar) (A B : QStar)
    (hA : OmegaFiniteFreeCrossEnergy vs g k A)
    (hB : OmegaFiniteFreeCrossEnergy vs h k B) :
    OmegaFiniteFreeCrossEnergy vs (fun v => g v + h v) k (A + B) := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  have ha := omegaFiniteFreeCrossEnergy_chart_value vs hne C hcover g k A hA
  have hb' := omegaFiniteFreeCrossEnergy_chart_value vs hne C hcover h k B hB
  have hcross : omegaChartFreeCrossEnergy C
      (fun w => g (omegaChartVertex C w) + h (omegaChartVertex C w))
      (fun w => k (omegaChartVertex C w)) = A + B := by
    rw [omegaChartFreeCrossEnergy_add_left C, ← ha, ← hb']
  obtain ⟨E, hE⟩ := omegaFiniteFreeEnergy_exists vs hne (fun v => g v + h v)
  obtain ⟨F, hF⟩ := omegaFiniteFreeEnergy_exists vs hne k
  obtain ⟨G, hG⟩ := omegaFiniteFreeEnergy_exists vs hne
    (fun v => (g v + h v) + k v)
  have hresult := omegaFiniteFreeCrossEnergy_of_chart vs hne C hcover
    (fun v => g v + h v) k E F G hE hF hG
  rw [hcross] at hresult
  exact hresult

theorem omegaFiniteFreeCrossEnergy_add_right
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h k : OmegaNode TreeN.zero → QStar) (A B : QStar)
    (hA : OmegaFiniteFreeCrossEnergy vs g h A)
    (hB : OmegaFiniteFreeCrossEnergy vs g k B) :
    OmegaFiniteFreeCrossEnergy vs g (fun v => h v + k v) (A + B) := by
  exact omegaFiniteFreeCrossEnergy_symm vs hne (fun v => h v + k v) g (A + B)
    (omegaFiniteFreeCrossEnergy_add_left vs hne h k g A B
      (omegaFiniteFreeCrossEnergy_symm vs hne g h A hA)
      (omegaFiniteFreeCrossEnergy_symm vs hne g k B hB))

theorem omegaChartFreeCrossEnergy_smul_left
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (a : QStar) (f g : Word (Child b) → QStar) :
    omegaChartFreeCrossEnergy C (fun w => a * f w) g =
      a * omegaChartFreeCrossEnergy C f g := by
  unfold omegaChartFreeCrossEnergy
  let T := FTree.hull C.terminals
  have hh : ∀ w, InL w T.verts →
      T.harm C.terminals.memB (fun x => a * f x) w =
        a * T.harm C.terminals.memB f w :=
    FTree.harm_smul T (FTree.hull_bnonempty C.terminals) a f
  have hcong : FTree.ebilT T
      (T.harm C.terminals.memB (fun x => a * f x))
      (T.harm C.terminals.memB g) =
        FTree.ebilT T (fun x => a * T.harm C.terminals.memB f x)
          (T.harm C.terminals.memB g) :=
    Energy.ebilT_congr T hh (fun _ _ => rfl)
  exact hcong.trans (Energy.ebilT_smul_left T a
    (T.harm C.terminals.memB f) (T.harm C.terminals.memB g))

theorem omegaFiniteFreeCrossEnergy_smul_left
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h : OmegaNode TreeN.zero → QStar) (B a : QStar)
    (hB : OmegaFiniteFreeCrossEnergy vs g h B) :
    OmegaFiniteFreeCrossEnergy vs (omegaScale TreeN.zero a g) h (a * B) := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  have he := omegaFiniteFreeCrossEnergy_chart_value vs hne C hcover g h B hB
  have hcross : omegaChartFreeCrossEnergy C
      (fun w => omegaScale TreeN.zero a g (omegaChartVertex C w))
      (fun w => h (omegaChartVertex C w)) = a * B := by
    change omegaChartFreeCrossEnergy C
      (fun w => a * g (omegaChartVertex C w))
      (fun w => h (omegaChartVertex C w)) = a * B
    rw [omegaChartFreeCrossEnergy_smul_left C,
      ← he]
  obtain ⟨E, hE⟩ := omegaFiniteFreeEnergy_exists vs hne (omegaScale TreeN.zero a g)
  obtain ⟨F, hF⟩ := omegaFiniteFreeEnergy_exists vs hne h
  obtain ⟨G, hG⟩ := omegaFiniteFreeEnergy_exists vs hne
    (fun v => omegaScale TreeN.zero a g v + h v)
  have hresult := omegaFiniteFreeCrossEnergy_of_chart vs hne C hcover
    (omegaScale TreeN.zero a g) h E F G hE hF hG
  rw [hcross] at hresult
  exact hresult

theorem omegaFiniteFreeCrossEnergy_smul_right
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h : OmegaNode TreeN.zero → QStar) (B a : QStar)
    (hB : OmegaFiniteFreeCrossEnergy vs g h B) :
    OmegaFiniteFreeCrossEnergy vs g (omegaScale TreeN.zero a h) (a * B) := by
  exact omegaFiniteFreeCrossEnergy_symm vs hne (omegaScale TreeN.zero a h) g (a * B)
    (omegaFiniteFreeCrossEnergy_smul_left vs hne h g B a
      (omegaFiniteFreeCrossEnergy_symm vs hne g h B hB))

theorem omegaFiniteFreeCrossEnergy_self
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar) (B E : QStar)
    (hB : OmegaFiniteFreeCrossEnergy vs g g B)
    (hE : OmegaFiniteFreeEnergy vs g E) : B = E := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  have hc := omegaFiniteFreeCrossEnergy_chart_value vs hne C hcover g g B hB
  obtain ⟨U, hU⟩ := hE
  have he := (omegaFiniteFreeResponse_eq_chart vs hne g U E C hcover hU).2
  calc
    B = omegaChartFreeCrossEnergy C
        (fun w => g (omegaChartVertex C w))
        (fun w => g (omegaChartVertex C w)) := hc
    _ = omegaChartFreeEnergy C (fun w => g (omegaChartVertex C w)) := rfl
    _ = E := he.symm

end Rootless
end LocalStar
