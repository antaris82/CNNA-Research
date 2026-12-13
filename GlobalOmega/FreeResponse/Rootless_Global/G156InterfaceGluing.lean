import Rootless_Global.G115FiniteInterfaceCurrentBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaRegionEndpoints (axis : TreeN) (F : List (OmegaOrientedEdge axis)) :
    List (OmegaNode axis) :=
  appL (mapL (fun e : OmegaOrientedEdge axis => e.1) F)
    (mapL (fun e : OmegaOrientedEdge axis => omegaStep axis e.1 e.2) F)

theorem omegaRegionEndpoints_left (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (e : OmegaOrientedEdge axis) (he : InL e F) :
    InL e.1 (omegaRegionEndpoints axis F) := by
  exact inL_appL_left _ (inL_mapL (fun e : OmegaOrientedEdge axis => e.1) he)

theorem omegaRegionEndpoints_right (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (e : OmegaOrientedEdge axis) (he : InL e F) :
    InL (omegaStep axis e.1 e.2) (omegaRegionEndpoints axis F) := by
  exact inL_appL_right _ (inL_mapL
    (fun e : OmegaOrientedEdge axis => omegaStep axis e.1 e.2) he)

def omegaRegionGlue (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (U V : OmegaNode axis → QStar) (x : OmegaNode axis) : QStar :=
  if memB x (omegaRegionEndpoints axis F) then U x else V x

theorem omegaRegionGlue_left (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (U V : OmegaNode axis → QStar) (x : OmegaNode axis)
    (hx : InL x (omegaRegionEndpoints axis F)) : omegaRegionGlue axis F U V x = U x := by
  unfold omegaRegionGlue
  rw [memB_true hx]
  rfl

theorem omegaRegionGlue_right (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (U V : OmegaNode axis → QStar)
    (hshared : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (x : OmegaNode axis) (hx : InL x (omegaRegionEndpoints axis G)) :
    omegaRegionGlue axis F U V x = V x := by
  cases hb : memB x (omegaRegionEndpoints axis F) with
  | true =>
      have h : InL x (omegaRegionEndpoints axis F) := (memB_iff _ _).mp hb
      exact (omegaRegionGlue_left axis F U V x h).trans (hshared x h hx)
  | false =>
      unfold omegaRegionGlue
      rw [hb]
      rfl

theorem omegaFiniteCrossEnergy_endpoints_congr_left
    (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (U V W : OmegaNode axis → QStar)
    (h : ∀ x, InL x (omegaRegionEndpoints axis F) → U x = V x) :
    omegaFiniteCrossEnergy axis F U W = omegaFiniteCrossEnergy axis F V W := by
  unfold omegaFiniteCrossEnergy
  apply sumL_congr
  intro e he
  unfold omegaEdgeDrop omegaOutFlux
  rw [h e.1 (omegaRegionEndpoints_left axis F e he),
    h (omegaStep axis e.1 e.2) (omegaRegionEndpoints_right axis F e he)]

theorem omegaRegionGlue_energy_left
    (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (U V : OmegaNode axis → QStar) :
    omegaEnergyOn axis (omegaRegionGlue axis F U V) F = omegaEnergyOn axis U F := by
  apply omegaEnergyOn_endpoints_congr
  intro e he
  exact ⟨omegaRegionGlue_left axis F U V e.1 (omegaRegionEndpoints_left axis F e he),
    omegaRegionGlue_left axis F U V (omegaStep axis e.1 e.2)
      (omegaRegionEndpoints_right axis F e he)⟩

theorem omegaRegionGlue_energy_right
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (U V : OmegaNode axis → QStar)
    (hshared : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x) :
    omegaEnergyOn axis (omegaRegionGlue axis F U V) G = omegaEnergyOn axis V G := by
  apply omegaEnergyOn_endpoints_congr
  intro e he
  exact ⟨omegaRegionGlue_right axis F G U V hshared e.1 (omegaRegionEndpoints_left axis G e he),
    omegaRegionGlue_right axis F G U V hshared (omegaStep axis e.1 e.2)
      (omegaRegionEndpoints_right axis G e he)⟩

theorem omegaRegionGlue_finiteLeast_of_current_balance
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U V : OmegaNode axis → QStar)
    (hU : ∀ x, B x → U x = g x) (hV : ∀ x, B x → V x = g x)
    (hshared : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (hbalance : ∀ W : OmegaNode axis → QStar, (∀ x, B x → W x = 𝟘) →
      omegaFiniteCrossEnergy axis F U W + omegaFiniteCrossEnergy axis G V W = 𝟘) :
    omegaFiniteDirichletLeast axis (appL F G) B g (omegaRegionGlue axis F U V) := by
  apply omegaFiniteDirichletLeast_of_orthogonal
  · intro x hx
    cases hm : memB x (omegaRegionEndpoints axis F) with
    | true =>
        have hin : InL x (omegaRegionEndpoints axis F) := (memB_iff _ _).mp hm
        exact (omegaRegionGlue_left axis F U V x hin).trans (hU x hx)
    | false =>
        unfold omegaRegionGlue
        rw [hm]
        exact hV x hx
  · intro W hW
    rw [omegaFiniteCrossEnergy_appL]
    have hf := omegaFiniteCrossEnergy_endpoints_congr_left axis F
      (omegaRegionGlue axis F U V) U W (omegaRegionGlue_left axis F U V)
    have hg := omegaFiniteCrossEnergy_endpoints_congr_left axis G
      (omegaRegionGlue axis F U V) V W (omegaRegionGlue_right axis F G U V hshared)
    rw [hf, hg]
    exact hbalance W hW

def omegaRegionInterfacePart (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis))
    (W : OmegaNode axis → QStar) (x : OmegaNode axis) : QStar :=
  if memB x (omegaRegionEndpoints axis F) then
    if memB x (omegaRegionEndpoints axis G) then W x else 𝟘
  else 𝟘

theorem omegaRegionInterfacePart_on (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis)) (W : OmegaNode axis → QStar)
    (x : OmegaNode axis) (hF : InL x (omegaRegionEndpoints axis F))
    (hG : InL x (omegaRegionEndpoints axis G)) :
    omegaRegionInterfacePart axis F G W x = W x := by
  unfold omegaRegionInterfacePart
  rw [memB_true hF, memB_true hG]
  rfl

theorem omegaRegionInterfacePart_off (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis)) (W : OmegaNode axis → QStar)
    (x : OmegaNode axis)
    (h : ¬ (InL x (omegaRegionEndpoints axis F) ∧ InL x (omegaRegionEndpoints axis G))) :
    omegaRegionInterfacePart axis F G W x = 𝟘 := by
  cases hb : memB x (omegaRegionEndpoints axis F) with
  | true =>
      have hF : InL x (omegaRegionEndpoints axis F) := (memB_iff _ _).mp hb
      have hG : ¬ InL x (omegaRegionEndpoints axis G) := fun hg => h ⟨hF, hg⟩
      unfold omegaRegionInterfacePart
      rw [hb, memB_false hG]
      rfl
  | false =>
      unfold omegaRegionInterfacePart
      rw [hb]
      rfl

theorem omegaRegionInterfacePart_zero (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis)) (W : OmegaNode axis → QStar)
    (x : OmegaNode axis) (hW : W x = 𝟘) :
    omegaRegionInterfacePart axis F G W x = 𝟘 := by
  unfold omegaRegionInterfacePart
  rw [hW]
  split
  · split <;> rfl
  · rfl

theorem omegaRegionGlue_finiteLeast_of_interface_balance
    (axis : TreeN) (F G : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U V : OmegaNode axis → QStar)
    (hU : ∀ x, B x → U x = g x) (hV : ∀ x, B x → V x = g x)
    (hshared : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (hF : omegaFiniteDirichletLeast axis F
      (fun x => B x ∨ (InL x (omegaRegionEndpoints axis F) ∧
        InL x (omegaRegionEndpoints axis G))) U U)
    (hG : omegaFiniteDirichletLeast axis G
      (fun x => B x ∨ (InL x (omegaRegionEndpoints axis F) ∧
        InL x (omegaRegionEndpoints axis G))) V V)
    (hinterface : ∀ W : OmegaNode axis → QStar,
      (∀ x, B x → W x = 𝟘) →
      (∀ x, ¬ (InL x (omegaRegionEndpoints axis F) ∧
        InL x (omegaRegionEndpoints axis G)) → W x = 𝟘) →
      omegaFiniteCrossEnergy axis F U W + omegaFiniteCrossEnergy axis G V W = 𝟘) :
    omegaFiniteDirichletLeast axis (appL F G) B g (omegaRegionGlue axis F U V) := by
  apply omegaRegionGlue_finiteLeast_of_current_balance axis F G B g U V hU hV hshared
  intro W hW
  let I := omegaRegionInterfacePart axis F G W
  let D : OmegaNode axis → QStar := fun x => W x + -I x
  have hIboundary : ∀ x, B x → I x = 𝟘 := by
    intro x hx
    exact omegaRegionInterfacePart_zero axis F G W x (hW x hx)
  have hIsupport : ∀ x, ¬ (InL x (omegaRegionEndpoints axis F) ∧
      InL x (omegaRegionEndpoints axis G)) → I x = 𝟘 := by
    intro x hx
    exact omegaRegionInterfacePart_off axis F G W x hx
  have hDzero : ∀ x, (B x ∨ (InL x (omegaRegionEndpoints axis F) ∧
      InL x (omegaRegionEndpoints axis G))) → D x = 𝟘 := by
    intro x hx
    cases hx with
    | inl hb =>
        change W x + -I x = 𝟘
        rw [hW x hb, hIboundary x hb, neg_zero, add_zero]
    | inr hi =>
        change W x + -I x = 𝟘
        have hIx : I x = W x := omegaRegionInterfacePart_on axis F G W x hi.1 hi.2
        rw [hIx, add_neg_cancel]
  have hDF := omegaFiniteDirichletLeast_orthogonal axis F _ U U D hF hDzero
  have hDG := omegaFiniteDirichletLeast_orthogonal axis G _ V V D hG hDzero
  have hWdecomp : (fun x => I x + (𝟙 : QStar) * D x) = W := by
    funext x
    change I x + (𝟙 : QStar) * (W x + -I x) = W x
    rw [one_mul, add_comm (W x) (-I x), ← add_assoc, add_neg_cancel, zero_add]
  have hCF := omegaFiniteCrossEnergy_add_scaled_right axis F U I D 𝟙
  have hCG := omegaFiniteCrossEnergy_add_scaled_right axis G V I D 𝟙
  rw [hWdecomp, one_mul, hDF, add_zero] at hCF
  rw [hWdecomp, one_mul, hDG, add_zero] at hCG
  rw [hCF, hCG]
  exact hinterface I hIboundary hIsupport

end Rootless
end LocalStar
