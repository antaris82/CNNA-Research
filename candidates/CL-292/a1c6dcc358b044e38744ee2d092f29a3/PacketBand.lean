import OmegaPacketResponse
import TreeAnalysis.Instances

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.OmegaCellTreeN CNNA.OmegaPacketResponse
namespace CNNA.PacketBand
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "J" => CNNA.ModeClock.current
local infix:50 " <ₚ " => TreeN.PathLT

theorem unit_right (j : TreeZ) : ofZR (j+𝟙) = ofZR j+𝟙 := by
    have h : ofZR (𝟙 : TreeZ) = (𝟙 : F) := by
      change ofZR (TreeZ.ofN TreeN.one) = _
      rw [← natR_eq_ofZR,TreeR.natR_one]
    rw [ofZR_add,h]

theorem unit_left (j : TreeZ) : ofZR (j+ -𝟙) = ofZR j+ -𝟙 := by
    have h := unit_right (j+ -𝟙)
    rw [CNNA.TreeCellCoordinates.prev_next] at h
    have h' := congrArg (fun x : F => x+ -𝟙) h
    rw [add_assoc,add_neg_cancel,add_zero] at h'
    exact h'.symm

theorem intrinsic_cell_moment (p : N) (c : CNNA.SixArm.Site) (w radius : TreeN)
        (hw : radius <ₚ w) (b : TreeN) (x : H p) (hs : supported radius (cell p c x))
        (js : List TreeZ) :
        nextMoment p c ofZR (word p c w (coin b) r173RotationOne x) js =
        CNNA.PacketMoment.firstMoment ((incoming p c ofZR x js).map CNNA.PacketResponse.read) +
            CNNA.ModeClock.total J
                ((outgoingRead p c ofZR (word p c w (coin b) r173RotationOne x) js).map Prod.snd) :=
    measured_step p c w radius hw b ofZR unit_right unit_left x hs js

structure Mode where
    amplitude : F
    spinor : C

def weight (x : Mode) : F := x.amplitude*x.amplitude

def packetWeight : List Mode → F
    | [] => 𝟘
    | x::xs => weight x + packetWeight xs

def weighted (v : Mode → F) : List Mode → F
    | [] => 𝟘
    | x::xs => weight x*v x+weighted v xs

theorem current_weighted (xs : List Mode) :
        CNNA.ModeClock.total J
            (xs.map (fun x => CNNA.ModeClock.scale x.amplitude x.spinor)) =
        weighted (fun x => J x.spinor) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,CNNA.ModeClock.total,weighted,CNNA.PacketResponse.weighted_current_mode,ih]
      rfl

theorem weighted_upper (v : Mode → F) (b : F) (xs : List Mode)
        (h : ∀ x, x ∈ xs → v x ≤ b) :
        weighted v xs ≤ b*packetWeight xs := by
    induction xs with
    | nil => rw [weighted,packetWeight,mul_zero]; exact TreeR.le_refl _
    | cons x xs ih =>
      rw [weighted,packetWeight,left_distrib,mul_comm b (weight x)]
      exact TreeR.add_le_add
          (TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg x.amplitude) (h x List.mem_cons_self))
          (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem weighted_lower (v : Mode → F) (b : F) (xs : List Mode)
        (h : ∀ x, x ∈ xs → b ≤ v x) :
        b*packetWeight xs ≤ weighted v xs := by
    induction xs with
    | nil => rw [weighted,packetWeight,mul_zero]; exact TreeR.le_refl _
    | cons x xs ih =>
      rw [weighted,packetWeight,left_distrib,mul_comm b (weight x)]
      exact TreeR.add_le_add
          (TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg x.amplitude) (h x List.mem_cons_self))
          (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem band_bound (xs : List Mode) (center err : F) (hn : packetWeight xs = 𝟙)
        (h : ∀ x, x ∈ xs → center+ -err ≤ J x.spinor ∧ J x.spinor ≤ center+err) :
        center+ -err ≤ weighted (fun x => J x.spinor) xs ∧
        weighted (fun x => J x.spinor) xs ≤ center+err := by
    have hl := weighted_lower (fun x => J x.spinor) (center+ -err) xs (fun x hx => (h x hx).1)
    have hu := weighted_upper (fun x => J x.spinor) (center+err) xs (fun x hx => (h x hx).2)
    rw [hn,mul_one] at hl hu
    exact ⟨hl,hu⟩

end CNNA.PacketBand
