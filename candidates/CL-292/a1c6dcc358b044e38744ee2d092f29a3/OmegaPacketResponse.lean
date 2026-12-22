import OmegaCellTreeN
import PacketResponse

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.OmegaCellTreeN CNNA.TreeCellCoordinates CNNA.PacketMoment CNNA.PacketResponse
namespace CNNA.OmegaPacketResponse
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local infix:50 " <ₚ " => TreeN.PathLT

theorem outgoing (p : N) (c : CNNA.SixArm.Site) (w J : TreeN) (hw : J <ₚ w)
        (b : TreeN) (x : H p) (hs : supported J (cell p c x)) (j : TreeZ) :
        ((cell p c (word p c w (coin b) U x) (j+𝟙)).1,
         (cell p c (word p c w (coin b) U x) (j+ -𝟙)).2) = M (coin b) (cell p c x j) := by
    rw [whole_step p c w J hw _ U (coin_unit b) r173Rotation_one_unit x hs,
        no_clock,no_clock,next_prev,prev_next]

def incoming (p : N) (c : CNNA.SixArm.Site) (pos : TreeZ → F)
        (x : H p) (js : List TreeZ) : List (F × C) := js.map (fun j => (pos j,cell p c x j))

def outgoingRead (p : N) (c : CNNA.SixArm.Site) (pos : TreeZ → F)
        (x : H p) (js : List TreeZ) : List (F × C) :=
    js.map (fun j => (pos j,((cell p c x (j+𝟙)).1,(cell p c x (j+ -𝟙)).2)))

theorem moment_on_outgoing (p : N) (c : CNNA.SixArm.Site) (w J : TreeN) (hw : J <ₚ w)
        (b : TreeN) (pos : TreeZ → F) (x : H p) (hs : supported J (cell p c x))
        (js : List TreeZ) :
        shiftedMoment ((outgoingRead p c pos (word p c w (coin b) U x) js).map read) =
        firstMoment ((incoming p c pos x js).map read) +
            CNNA.ModeClock.total CNNA.ModeClock.current
                ((outgoingRead p c pos (word p c w (coin b) U x) js).map Prod.snd) := by
    have hh : outgoingRead p c pos (word p c w (coin b) U x) js =
        (incoming p c pos x js).map (turn (coin b)) := by
      unfold outgoingRead incoming
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      change (pos j,((cell p c (word p c w (coin b) U x) (j+𝟙)).1,
                      (cell p c (word p c w (coin b) U x) (j+ -𝟙)).2)) =
            (pos j,M (coin b) (cell p c x j))
      rw [outgoing p c w J hw b x hs]
    rw [hh]
    exact rotated_shift (coin b) (coin_unit b) _

def nextMoment (p : N) (c : CNNA.SixArm.Site) (pos : TreeZ → F)
        (x : H p) : List TreeZ → F
    | [] => 𝟘
    | j::js =>
        let r := (cell p c x (j+𝟙)).1
        let l := (cell p c x (j+ -𝟙)).2
        (pos (j+𝟙)*(r*r)+pos (j+ -𝟙)*(l*l))+nextMoment p c pos x js

theorem positioned (p : N) (c : CNNA.SixArm.Site) (pos : TreeZ → F)
        (hplus : ∀ j, pos (j+𝟙) = pos j+𝟙) (hminus : ∀ j, pos (j+ -𝟙) = pos j+ -𝟙)
        (x : H p) (js : List TreeZ) :
        nextMoment p c pos x js = shiftedMoment ((outgoingRead p c pos x js).map read) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      unfold outgoingRead at ih ⊢
      rw [nextMoment,List.map_cons,List.map_cons,shiftedMoment,hplus,hminus,ih]
      rfl

theorem measured_step (p : N) (c : CNNA.SixArm.Site) (w J : TreeN) (hw : J <ₚ w)
        (b : TreeN) (pos : TreeZ → F)
        (hplus : ∀ j, pos (j+𝟙) = pos j+𝟙) (hminus : ∀ j, pos (j+ -𝟙) = pos j+ -𝟙)
        (x : H p) (hs : supported J (cell p c x)) (js : List TreeZ) :
        nextMoment p c pos (word p c w (coin b) U x) js =
        firstMoment ((incoming p c pos x js).map read) +
            CNNA.ModeClock.total CNNA.ModeClock.current
                ((outgoingRead p c pos (word p c w (coin b) U x) js).map Prod.snd) := by
    rw [positioned p c pos hplus hminus,moment_on_outgoing p c w J hw b pos x hs]

end CNNA.OmegaPacketResponse
