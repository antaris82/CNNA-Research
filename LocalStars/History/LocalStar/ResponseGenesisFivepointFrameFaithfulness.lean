module

public import LocalStar.ResponseGenesisFivepointFrameTransport

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b22k_frame_faithful {X Y : Op four}
    (hX : FullLie.DoubleZero X) (hY : FullLie.DoubleZero Y)
    (h : ∀ v : Cliff.V4 QStar,
      b22jFrameAct X v = b22jFrameAct Y v) : X = Y := by
  funext u w
  let z : LV four → QStar := fun t => FullLie.uDZ four t w
  have hU : FullLie.DoubleZero (FullLie.uDZ four) :=
    FullLie.uDZ_doubleZero
  have hz : sumV four z = 𝟘 := hU.2 w
  have hLift : b22FrameLift (b22FrameRead z) = z := by
    funext t
    exact b22_frame_lift_read z hz t
  have hRead := h (b22FrameRead z)
  change
    b22FrameRead (act X (b22FrameLift (b22FrameRead z))) =
      b22FrameRead (act Y (b22FrameLift (b22FrameRead z))) at hRead
  rw [hLift] at hRead
  have hAct : act X z u = act Y z u := by
    calc
      act X z u = b22FrameLift (b22FrameRead (act X z)) u :=
        (b22_frame_lift_read (act X z)
          (b22j_act_zeroSum hX z) u).symm
      _ = b22FrameLift (b22FrameRead (act Y z)) u := by
        rw [hRead]
      _ = act Y z u :=
        b22_frame_lift_read (act Y z) (b22j_act_zeroSum hY z) u
  have hXu : act X z u = X u w := by
    change opMul X (FullLie.uDZ four) u w = X u w
    rw [FullLie.mul_uDZ hX]
  have hYu : act Y z u = Y u w := by
    change opMul Y (FullLie.uDZ four) u w = Y u w
    rw [FullLie.mul_uDZ hY]
  exact hXu.symm.trans (hAct.trans hYu)

theorem b22k_frame_eq_iff {X Y : Op four}
    (hX : FullLie.DoubleZero X) (hY : FullLie.DoubleZero Y) :
    (∀ v : Cliff.V4 QStar,
      b22jFrameAct X v = b22jFrameAct Y v) ↔ X = Y := by
  constructor
  · intro h
    exact b22k_frame_faithful hX hY h
  · intro h v
    rw [h]

end PLie
end LocalStar
