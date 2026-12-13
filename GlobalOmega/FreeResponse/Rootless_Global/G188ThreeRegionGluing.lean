import Rootless_Global.G156InterfaceGluing
import Rootless_Global.G179TripleRegionBalanceConverse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaThreeRegionGlue (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis))
    (U V W : OmegaNode axis → QStar) : OmegaNode axis → QStar :=
  omegaRegionGlue axis F U (omegaRegionGlue axis G V W)

theorem omegaThreeRegionGlue_first (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis)) (U V W : OmegaNode axis → QStar)
    (x : OmegaNode axis) (hx : InL x (omegaRegionEndpoints axis F)) :
    omegaThreeRegionGlue axis F G U V W x = U x :=
  omegaRegionGlue_left axis F U (omegaRegionGlue axis G V W) x hx

theorem omegaThreeRegionGlue_second (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis)) (U V W : OmegaNode axis → QStar)
    (hFG : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (x : OmegaNode axis) (hx : InL x (omegaRegionEndpoints axis G)) :
    omegaThreeRegionGlue axis F G U V W x = V x := by
  have h : ∀ y, InL y (omegaRegionEndpoints axis F) →
      InL y (omegaRegionEndpoints axis G) →
      U y = omegaRegionGlue axis G V W y := by
    intro y hyF hyG
    rw [omegaRegionGlue_left axis G V W y hyG]
    exact hFG y hyF hyG
  exact (omegaRegionGlue_right axis F G U (omegaRegionGlue axis G V W) h x hx).trans
    (omegaRegionGlue_left axis G V W x hx)

theorem omegaThreeRegionGlue_third (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (U V W : OmegaNode axis → QStar)
    (hFH : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis H) → U x = W x)
    (hGH : ∀ x, InL x (omegaRegionEndpoints axis G) →
      InL x (omegaRegionEndpoints axis H) → V x = W x)
    (x : OmegaNode axis) (hx : InL x (omegaRegionEndpoints axis H)) :
    omegaThreeRegionGlue axis F G U V W x = W x := by
  have h : ∀ y, InL y (omegaRegionEndpoints axis F) →
      InL y (omegaRegionEndpoints axis H) →
      U y = omegaRegionGlue axis G V W y := by
    intro y hyF hyH
    rw [omegaRegionGlue_right axis G H V W hGH y hyH]
    exact hFH y hyF hyH
  exact (omegaRegionGlue_right axis F H U (omegaRegionGlue axis G V W) h x hx).trans
    (omegaRegionGlue_right axis G H V W hGH x hx)

theorem omegaRegionGlue_trace (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U V : OmegaNode axis → QStar)
    (hU : ∀ x, B x → U x = g x) (hV : ∀ x, B x → V x = g x)
    (x : OmegaNode axis) (hx : B x) : omegaRegionGlue axis F U V x = g x := by
  cases hm : memB x (omegaRegionEndpoints axis F) with
  | true =>
    exact (omegaRegionGlue_left axis F U V x ((memB_iff _ _).mp hm)).trans (hU x hx)
  | false =>
    unfold omegaRegionGlue
    rw [hm]
    exact hV x hx

theorem omegaThreeRegionGlue_trace (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis)) (B : OmegaNode axis → Prop)
    (g U V W : OmegaNode axis → QStar)
    (hU : ∀ x, B x → U x = g x) (hV : ∀ x, B x → V x = g x)
    (hW : ∀ x, B x → W x = g x) :
    ∀ x, B x → omegaThreeRegionGlue axis F G U V W x = g x := by
  intro x hx
  apply omegaRegionGlue_trace axis F B g U (omegaRegionGlue axis G V W) hU
  · intro y hy
    exact omegaRegionGlue_trace axis G B g V W hV hW y hy
  · exact hx

theorem omegaThreeRegionGlue_cross_first (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis)) (U V W T : OmegaNode axis → QStar) :
    omegaFiniteCrossEnergy axis F (omegaThreeRegionGlue axis F G U V W) T =
      omegaFiniteCrossEnergy axis F U T :=
  omegaFiniteCrossEnergy_endpoints_congr_left axis F _ U T
    (omegaThreeRegionGlue_first axis F G U V W)

theorem omegaThreeRegionGlue_cross_second (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis)) (U V W T : OmegaNode axis → QStar)
    (hFG : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x) :
    omegaFiniteCrossEnergy axis G (omegaThreeRegionGlue axis F G U V W) T =
      omegaFiniteCrossEnergy axis G V T :=
  omegaFiniteCrossEnergy_endpoints_congr_left axis G _ V T
    (omegaThreeRegionGlue_second axis F G U V W hFG)

theorem omegaThreeRegionGlue_cross_third (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (U V W T : OmegaNode axis → QStar)
    (hFH : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis H) → U x = W x)
    (hGH : ∀ x, InL x (omegaRegionEndpoints axis G) →
      InL x (omegaRegionEndpoints axis H) → V x = W x) :
    omegaFiniteCrossEnergy axis H (omegaThreeRegionGlue axis F G U V W) T =
      omegaFiniteCrossEnergy axis H W T :=
  omegaFiniteCrossEnergy_endpoints_congr_left axis H _ W T
    (omegaThreeRegionGlue_third axis F G H U V W hFH hGH)

theorem omegaThreeRegionGlue_least_iff_current_balance (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (B : OmegaNode axis → Prop)
    (g U V W : OmegaNode axis → QStar)
    (hU : ∀ x, B x → U x = g x) (hV : ∀ x, B x → V x = g x)
    (hW : ∀ x, B x → W x = g x)
    (hFG : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (hFH : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis H) → U x = W x)
    (hGH : ∀ x, InL x (omegaRegionEndpoints axis G) →
      InL x (omegaRegionEndpoints axis H) → V x = W x) :
    omegaFiniteDirichletLeast axis (appL (appL F G) H) B g
      (omegaThreeRegionGlue axis F G U V W) ↔
    ∀ T : OmegaNode axis → QStar, (∀ x, B x → T x = 𝟘) →
      (omegaFiniteCrossEnergy axis F U T + omegaFiniteCrossEnergy axis G V T) +
        omegaFiniteCrossEnergy axis H W T = 𝟘 := by
  rw [omegaFiniteRegion_threeLeast_iff_balance axis F G H B g _
    (omegaThreeRegionGlue_trace axis F G B g U V W hU hV hW)]
  constructor
  · intro h T hT
    have hh := h T hT
    rw [omegaThreeRegionGlue_cross_first, omegaThreeRegionGlue_cross_second axis F G U V W T hFG,
      omegaThreeRegionGlue_cross_third axis F G H U V W T hFH hGH] at hh
    exact hh
  · intro h T hT
    rw [omegaThreeRegionGlue_cross_first, omegaThreeRegionGlue_cross_second axis F G U V W T hFG,
      omegaThreeRegionGlue_cross_third axis F G H U V W T hFH hGH]
    exact h T hT

theorem omegaThreeRegionGlue_energy (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (U V W : OmegaNode axis → QStar)
    (hFG : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (hFH : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis H) → U x = W x)
    (hGH : ∀ x, InL x (omegaRegionEndpoints axis G) →
      InL x (omegaRegionEndpoints axis H) → V x = W x) :
    omegaEnergyOn axis (omegaThreeRegionGlue axis F G U V W) (appL (appL F G) H) =
      (omegaEnergyOn axis U F + omegaEnergyOn axis V G) + omegaEnergyOn axis W H := by
  have hf : omegaEnergyOn axis (omegaThreeRegionGlue axis F G U V W) F =
      omegaEnergyOn axis U F := by
    apply omegaEnergyOn_endpoints_congr
    intro e he
    exact ⟨omegaThreeRegionGlue_first axis F G U V W e.1 (omegaRegionEndpoints_left axis F e he),
      omegaThreeRegionGlue_first axis F G U V W (omegaStep axis e.1 e.2)
        (omegaRegionEndpoints_right axis F e he)⟩
  have hg : omegaEnergyOn axis (omegaThreeRegionGlue axis F G U V W) G =
      omegaEnergyOn axis V G := by
    apply omegaEnergyOn_endpoints_congr
    intro e he
    exact ⟨omegaThreeRegionGlue_second axis F G U V W hFG e.1 (omegaRegionEndpoints_left axis G e he),
      omegaThreeRegionGlue_second axis F G U V W hFG (omegaStep axis e.1 e.2)
        (omegaRegionEndpoints_right axis G e he)⟩
  have hh : omegaEnergyOn axis (omegaThreeRegionGlue axis F G U V W) H =
      omegaEnergyOn axis W H := by
    apply omegaEnergyOn_endpoints_congr
    intro e he
    exact ⟨omegaThreeRegionGlue_third axis F G H U V W hFH hGH e.1 (omegaRegionEndpoints_left axis H e he),
      omegaThreeRegionGlue_third axis F G H U V W hFH hGH (omegaStep axis e.1 e.2)
        (omegaRegionEndpoints_right axis H e he)⟩
  rw [omegaEnergyOn_appL, omegaEnergyOn_appL, hf, hg, hh]

theorem omegaThreeRegions_nodup (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis))
    (hF : NodupL F) (hG : NodupL G) (hH : NodupL H)
    (hFG : ∀ e, InL e F → InL e G → False)
    (hFH : ∀ e, InL e F → InL e H → False)
    (hGH : ∀ e, InL e G → InL e H → False) :
    NodupL (appL (appL F G) H) := by
  apply nodup_appL_of_disj (appL F G) H
  · exact nodup_appL_of_disj F G hF hG hFG
  · exact hH
  · intro e heF heH
    cases inL_appL_cases F G heF with
    | inl he => exact hFH e he heH
    | inr he => exact hGH e he heH

def OmegaThreeRegionInterface (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (x : OmegaNode axis) : Prop :=
  (InL x (omegaRegionEndpoints axis F) ∧ InL x (omegaRegionEndpoints axis G)) ∨
  (InL x (omegaRegionEndpoints axis F) ∧ InL x (omegaRegionEndpoints axis H)) ∨
  (InL x (omegaRegionEndpoints axis G) ∧ InL x (omegaRegionEndpoints axis H))

def omegaThreeRegionInterfaceTest (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis))
    (T : OmegaNode axis → QStar) (x : OmegaNode axis) : QStar :=
  if memB x (omegaRegionEndpoints axis F) then
    if memB x (omegaRegionEndpoints axis G) then T x
    else if memB x (omegaRegionEndpoints axis H) then T x else 𝟘
  else if memB x (omegaRegionEndpoints axis G) then
    if memB x (omegaRegionEndpoints axis H) then T x else 𝟘
  else 𝟘

theorem omegaThreeRegionInterfaceTest_on (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (T : OmegaNode axis → QStar)
    (x : OmegaNode axis) (hx : OmegaThreeRegionInterface axis F G H x) :
    omegaThreeRegionInterfaceTest axis F G H T x = T x := by
  unfold OmegaThreeRegionInterface at hx
  cases hx with
  | inl hfg =>
    unfold omegaThreeRegionInterfaceTest
    rw [memB_true hfg.1, memB_true hfg.2]
    rfl
  | inr hx =>
    cases hx with
    | inl hfh =>
      unfold omegaThreeRegionInterfaceTest
      rw [memB_true hfh.1, memB_true hfh.2]
      cases memB x (omegaRegionEndpoints axis G) <;> rfl
    | inr hgh =>
      unfold omegaThreeRegionInterfaceTest
      rw [memB_true hgh.1, memB_true hgh.2]
      cases memB x (omegaRegionEndpoints axis F) <;> rfl

theorem omegaThreeRegionInterfaceTest_off (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (T : OmegaNode axis → QStar)
    (x : OmegaNode axis) (hx : ¬ OmegaThreeRegionInterface axis F G H x) :
    omegaThreeRegionInterfaceTest axis F G H T x = 𝟘 := by
  cases hf : memB x (omegaRegionEndpoints axis F) with
  | true =>
    have hF : InL x (omegaRegionEndpoints axis F) := (memB_iff _ _).mp hf
    have hG : ¬ InL x (omegaRegionEndpoints axis G) := fun hg => hx (Or.inl ⟨hF, hg⟩)
    have hH : ¬ InL x (omegaRegionEndpoints axis H) := fun hh => hx (Or.inr (Or.inl ⟨hF, hh⟩))
    unfold omegaThreeRegionInterfaceTest
    rw [hf, memB_false hG, memB_false hH]
    rfl
  | false =>
    cases hg : memB x (omegaRegionEndpoints axis G) with
    | false =>
      unfold omegaThreeRegionInterfaceTest
      rw [hf, hg]
      rfl
    | true =>
      have hG : InL x (omegaRegionEndpoints axis G) := (memB_iff _ _).mp hg
      have hH : ¬ InL x (omegaRegionEndpoints axis H) := fun hh => hx (Or.inr (Or.inr ⟨hG, hh⟩))
      unfold omegaThreeRegionInterfaceTest
      rw [hf, hg, memB_false hH]
      rfl

theorem omegaThreeRegionInterfaceTest_zero (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (T : OmegaNode axis → QStar)
    (x : OmegaNode axis) (hx : T x = 𝟘) :
    omegaThreeRegionInterfaceTest axis F G H T x = 𝟘 := by
  unfold omegaThreeRegionInterfaceTest
  rw [hx]
  split
  · split
    · rfl
    · split <;> rfl
  · split
    · split <;> rfl
    · rfl

theorem omegaThreeRegionGlue_least_of_interface_balance (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (B : OmegaNode axis → Prop)
    (g U V W : OmegaNode axis → QStar)
    (hU : ∀ x, B x → U x = g x) (hV : ∀ x, B x → V x = g x)
    (hW : ∀ x, B x → W x = g x)
    (hFG : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (hFH : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis H) → U x = W x)
    (hGH : ∀ x, InL x (omegaRegionEndpoints axis G) →
      InL x (omegaRegionEndpoints axis H) → V x = W x)
    (hF : omegaFiniteDirichletLeast axis F
      (fun x => B x ∨ OmegaThreeRegionInterface axis F G H x) U U)
    (hG : omegaFiniteDirichletLeast axis G
      (fun x => B x ∨ OmegaThreeRegionInterface axis F G H x) V V)
    (hH : omegaFiniteDirichletLeast axis H
      (fun x => B x ∨ OmegaThreeRegionInterface axis F G H x) W W)
    (hinterface : ∀ T : OmegaNode axis → QStar,
      (∀ x, B x → T x = 𝟘) →
      (∀ x, ¬ OmegaThreeRegionInterface axis F G H x → T x = 𝟘) →
      (omegaFiniteCrossEnergy axis F U T + omegaFiniteCrossEnergy axis G V T) +
        omegaFiniteCrossEnergy axis H W T = 𝟘) :
    omegaFiniteDirichletLeast axis (appL (appL F G) H) B g
      (omegaThreeRegionGlue axis F G U V W) := by
  apply (omegaThreeRegionGlue_least_iff_current_balance axis F G H B g U V W
    hU hV hW hFG hFH hGH).mpr
  intro T hT
  let I := omegaThreeRegionInterfaceTest axis F G H T
  let D : OmegaNode axis → QStar := fun x => T x + -I x
  have hIboundary : ∀ x, B x → I x = 𝟘 := by
    intro x hx
    exact omegaThreeRegionInterfaceTest_zero axis F G H T x (hT x hx)
  have hIsupport : ∀ x, ¬ OmegaThreeRegionInterface axis F G H x → I x = 𝟘 := by
    intro x hx
    exact omegaThreeRegionInterfaceTest_off axis F G H T x hx
  have hDzero : ∀ x, (B x ∨ OmegaThreeRegionInterface axis F G H x) → D x = 𝟘 := by
    intro x hx
    cases hx with
    | inl hb =>
      change T x + -I x = 𝟘
      rw [hT x hb, hIboundary x hb, neg_zero, add_zero]
    | inr hi =>
      change T x + -I x = 𝟘
      have hIx : I x = T x := omegaThreeRegionInterfaceTest_on axis F G H T x hi
      rw [hIx, add_neg_cancel]
  have hDF := omegaFiniteDirichletLeast_orthogonal axis F _ U U D hF hDzero
  have hDG := omegaFiniteDirichletLeast_orthogonal axis G _ V V D hG hDzero
  have hDH := omegaFiniteDirichletLeast_orthogonal axis H _ W W D hH hDzero
  have hTdecomp : (fun x => I x + (𝟙 : QStar) * D x) = T := by
    funext x
    change I x + (𝟙 : QStar) * (T x + -I x) = T x
    rw [one_mul, add_comm (T x) (-I x), ← add_assoc, add_neg_cancel, zero_add]
  have hCF := omegaFiniteCrossEnergy_add_scaled_right axis F U I D 𝟙
  have hCG := omegaFiniteCrossEnergy_add_scaled_right axis G V I D 𝟙
  have hCH := omegaFiniteCrossEnergy_add_scaled_right axis H W I D 𝟙
  rw [hTdecomp, one_mul, hDF, add_zero] at hCF
  rw [hTdecomp, one_mul, hDG, add_zero] at hCG
  rw [hTdecomp, one_mul, hDH, add_zero] at hCH
  rw [hCF, hCG, hCH]
  exact hinterface I hIboundary hIsupport

theorem omegaThreeRegionGlue_least_iff_interface_balance (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (B : OmegaNode axis → Prop)
    (g U V W : OmegaNode axis → QStar)
    (hU : ∀ x, B x → U x = g x) (hV : ∀ x, B x → V x = g x)
    (hW : ∀ x, B x → W x = g x)
    (hFG : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (hFH : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis H) → U x = W x)
    (hGH : ∀ x, InL x (omegaRegionEndpoints axis G) →
      InL x (omegaRegionEndpoints axis H) → V x = W x)
    (hF : omegaFiniteDirichletLeast axis F
      (fun x => B x ∨ OmegaThreeRegionInterface axis F G H x) U U)
    (hG : omegaFiniteDirichletLeast axis G
      (fun x => B x ∨ OmegaThreeRegionInterface axis F G H x) V V)
    (hH : omegaFiniteDirichletLeast axis H
      (fun x => B x ∨ OmegaThreeRegionInterface axis F G H x) W W) :
    omegaFiniteDirichletLeast axis (appL (appL F G) H) B g
      (omegaThreeRegionGlue axis F G U V W) ↔
    ∀ T : OmegaNode axis → QStar,
      (∀ x, B x → T x = 𝟘) →
      (∀ x, ¬ OmegaThreeRegionInterface axis F G H x → T x = 𝟘) →
      (omegaFiniteCrossEnergy axis F U T + omegaFiniteCrossEnergy axis G V T) +
        omegaFiniteCrossEnergy axis H W T = 𝟘 := by
  constructor
  · intro hleast T hT _
    exact (omegaThreeRegionGlue_least_iff_current_balance axis F G H B g U V W
      hU hV hW hFG hFH hGH).mp hleast T hT
  · exact omegaThreeRegionGlue_least_of_interface_balance axis F G H B g U V W
      hU hV hW hFG hFH hGH hF hG hH

theorem omegaThreeRegionGlue_energyBound (axis : TreeN)
    (F G H : List (OmegaOrientedEdge axis)) (U V W : OmegaNode axis → QStar)
    (E : QStar)
    (hFG : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis G) → U x = V x)
    (hFH : ∀ x, InL x (omegaRegionEndpoints axis F) →
      InL x (omegaRegionEndpoints axis H) → U x = W x)
    (hGH : ∀ x, InL x (omegaRegionEndpoints axis G) →
      InL x (omegaRegionEndpoints axis H) → V x = W x)
    (hF : NodupL F) (hG : NodupL G) (hH : NodupL H)
    (hdFG : ∀ e, InL e F → InL e G → False)
    (hdFH : ∀ e, InL e F → InL e H → False)
    (hdGH : ∀ e, InL e G → InL e H → False)
    (hbound : omegaEnergyBound axis (omegaThreeRegionGlue axis F G U V W) E) :
    (omegaEnergyOn axis U F + omegaEnergyOn axis V G) + omegaEnergyOn axis W H ≤ E := by
  rw [← omegaThreeRegionGlue_energy axis F G H U V W hFG hFH hGH]
  exact hbound (appL (appL F G) H)
    (omegaThreeRegions_nodup axis F G H hF hG hH hdFG hdFH hdGH)

end Rootless
end LocalStar
