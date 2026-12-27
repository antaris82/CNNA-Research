import Phase3_0269.DarkCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.DarkCost
namespace CNNA.DarkPath

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "A" => cl104A
local notation "T" => cl104Beta
local notation "R" => nativeOutletSurvival

def bank (b : TreeN) (w : State) (n : TreeN) : C := (run b (rotor b) w n).x

def loss (b : TreeN) (w : State) : TreeN → F
    | [] => 𝟘
    | _::n => sq (bias b (bank b w n) (w.inlet n)) + loss b w n

def silent (b : TreeN) (w : State) : Prop :=
    ∀ n, negAxis (pulse b (rotor b) w n) = 𝟘

theorem at_tick (b : TreeN) (w : State) (n : TreeN) :
        (bank b w (s n),pulse b (rotor b) w n) =
        collision b (rotor b) (bank b w n,w.inlet n) := by
    let v := run b (rotor b) w n
    change ((step b (rotor b) v).x,(step b (rotor b) v).stored o) = _
    change collision b (rotor b) ((run b (rotor b) w n).x,(run b (rotor b) w n).inlet o) = _
    rw [inlet_clock,TreeN.add_zero]
    rfl

theorem loss_nonneg (b : TreeN) (w : State) (n : TreeN) : 𝟘 ≤ loss b w n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons d n ih => exact c109_add_nonneg (c109_mul_self_nonneg _) ih

theorem path_identity (b : TreeN) (w : State) (h : silent b w) (n : TreeN) :
        R b*(inputPrefix w.inlet n+inputPrefix w.inlet n) + cost b (bank b w n) =
            cost b w.x + loss b w n := by
    induction n with
    | nil =>
        change R b*(𝟘+𝟘)+cost b w.x=cost b w.x+𝟘
        rw [add_zero,mul_zero,zero_add,add_zero]
    | cons d n ih =>
        cases d
        have hd := h n
        have hh := at_tick b w n
        have hs : negAxis (collision b (rotor b) (bank b w n,w.inlet n)).2 = 𝟘 := by
            rw [← hh]
            exact hd
        have ha := one_step _ _ _ hs
        rw [← hh] at ha
        change R b*(D (w.inlet n)+D (w.inlet n))+cost b (bank b w (s n)) =
            cost b (bank b w n)+sq (bias b (bank b w n) (w.inlet n)) at ha
        change R b*((D (w.inlet n)+inputPrefix w.inlet n)+(D (w.inlet n)+inputPrefix w.inlet n)) +
            cost b (bank b w (s n)) = cost b w.x+
            (sq (bias b (bank b w n) (w.inlet n))+loss b w n)
        rw [add_add_add_comm,left_distrib,add_comm (R b*(_+_)) _,add_assoc,ha,
            ← add_assoc,ih,add_assoc,add_comm (loss b w n)]

theorem path_lower (b : TreeN) (w : State) (h : silent b w) (n : TreeN) :
        cost b w.x ≤ R b*(inputPrefix w.inlet n+inputPrefix w.inlet n) + cost b (bank b w n) := by
    rw [path_identity b w h n]
    have hh := TreeR.add_le_add_left (cost b w.x) (loss_nonneg b w n)
    rwa [add_zero] at hh

theorem loss_mono (b : TreeN) (w : State) {n m : TreeN} (h : TreeN.PathLE n m) :
        loss b w n ≤ loss b w m := by
    obtain ⟨k,hk⟩ := TreeN.exists_of_le h
    rw [hk]
    clear hk
    induction k with
    | nil => change loss b w n ≤ loss b w (n+o); rw [TreeN.add_zero]; exact TreeR.le_refl _
    | cons d k ih =>
        cases d
        change loss b w n ≤ loss b w (n+s k)
        rw [TreeN.add_succ]
        have hl := TreeR.add_le_add_right (loss b w (n+k))
            (c109_mul_self_nonneg (bias b (bank b w (n+k)) (w.inlet (n+k))))
        rw [zero_add] at hl
        exact TreeR.le_trans ih hl

theorem no_loss (b : TreeN) (w : State)
        (hp : ∀ n, bias b (bank b w n) (w.inlet n) = 𝟘) (n : TreeN) : loss b w n = 𝟘 := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        change sq (bias b (bank b w n) (w.inlet n))+loss b w n = 𝟘
        rw [hp,ih,sq,mul_zero,add_zero]

end CNNA.DarkPath
