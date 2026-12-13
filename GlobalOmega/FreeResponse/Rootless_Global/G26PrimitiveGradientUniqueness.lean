import Rootless_Global.G23FiniteSaturationRigidity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless


theorem omegaPotential_eq_of_anchor_and_drops
    (U V : OmegaNode TreeN.zero → QStar) (anchor : OmegaNode TreeN.zero)
    (hanchor : U anchor = V anchor)
    (hdrops : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaEdgeDrop TreeN.zero U e = omegaEdgeDrop TreeN.zero V e) :
    U = V := by
  funext w
  have hcompat : ∀ {x y : OmegaNode TreeN.zero}, OmegaReach TreeN.zero x y →
      (U x = V x ↔ U y = V y) := by
    intro x y h
    induction h with
    | refl x => exact Iff.rfl
    | forward x c =>
      have hd := hdrops (x, c)
      change U x + -U (omegaStep TreeN.zero x c) =
        V x + -V (omegaStep TreeN.zero x c) at hd
      constructor
      · intro hx
        rw [hx] at hd
        have hn : -U (omegaStep TreeN.zero x c) =
            -V (omegaStep TreeN.zero x c) := CRing.add_left_cancel hd
        have hn' := congrArg (fun q : QStar => -q) hn
        rw [neg_neg, neg_neg] at hn'
        exact hn'
      · intro hx
        rw [hx] at hd
        exact CRing.add_right_cancel hd
    | reverse _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hcompat (omega_primitive_connected anchor w)).mp hanchor

theorem omegaPotential_eq_of_finite_support_drops
    (U V : OmegaNode TreeN.zero → QStar) (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hanchor : U anchor = V anchor)
    (hinside : ∀ e, InL e F →
      omegaEdgeDrop TreeN.zero U e = omegaEdgeDrop TreeN.zero V e)
    (houtU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (houtV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘) :
    U = V := by
  apply omegaPotential_eq_of_anchor_and_drops U V anchor hanchor
  intro e
  cases hb : memB e F with
  | true =>
      exact hinside e ((memB_iff e F).mp hb)
  | false =>
      have he : ¬ InL e F := by
        intro h
        have hm := (memB_iff e F).mpr h
        rw [hb] at hm
        cases hm
      rw [houtU e he, houtV e he]

end Rootless
end LocalStar
