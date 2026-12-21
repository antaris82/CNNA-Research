import Phase3_0247.CR56640a52PacketAge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.JointWriter
open Energy PacketAge

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "C" => ffDRPRegisterCut
local notation "R" => TreeR QStar

variable (p : N)

def Preserves (U : H p → H p) : Prop := ∀ x y, B p (U x) (U y) = B p x y

theorem forced_add {U : H p → H p} (h : Preserves p U) (x y : H p) :
    U (A p x y) = A p (U x) (U y) := by
    let d := D p (U (A p x y)) (A p (U x) (U y))
    have hd (z : H p) : B p (U z) d = 𝟘 := by
        dsimp only [d]
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            h,h,h,omegaHaarCompletion_pair_add_right,add_neg_cancel]
    have hz : B p d d = 𝟘 := by
        change B p (D p _ _) d = _
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_add_left,hd,hd,hd,
            add_zero,neg_zero,add_zero]
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply omegaHaarCompletion_pair_ext p
    intro z
    have e := (omegaHaarCompletion_pair_self_zero p d).mp hz
    have eq : d = Z p := omegaHaarNamedEnergyCompletion_pinned_injective p (e.trans (omegaHaarCompletion_zero_pinned p).symm)
    exact congrArg (B p z) eq

theorem bound (x y : H p) :
    E p x ≤ (E p (A p x y) + E p (A p x y)) + (E p y + E p y) := by
    have e : D p (A p x y) y = x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_assoc,add_neg_cancel,add_zero]
    rw [← omegaHaarCompletion_parallelogram,e]
    have h := TreeR.add_le_add_left (E p x) (omegaHaarCompletion_energy_nonneg p (A p (A p x y) y))
    rwa [add_zero] at h

variable (g : FFLateralSite)

def power (b : Bool) (x : H p) := E p (P p (C g b) x)

theorem leakage {U : H p → H p} (h : Preserves p U) (x y : H p) (b : Bool) (t : R)
    (hy : power p g b (U y) ≤ t) (hx : (t+t)+(t+t) < power p g b (U x)) :
    ¬ power p g b (U (A p x y)) ≤ t := by
    intro he
    rw [forced_add p h,power,omegaHaarCompletion_reminimize_add] at he
    have z := TreeR.le_trans (bound p (P p (C g b) (U x)) (P p (C g b) (U y)))
        (TreeR.add_le_add (TreeR.add_le_add he he) (TreeR.add_le_add hy hy))
    exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt z hx)

def Eventually (Q : TreeN → Prop) : Prop :=
    ∃ k, ∀ n, TreeN.PathLE k n → Q n

theorem jointly {Q T : TreeN → Prop} (hq : Eventually Q) (ht : Eventually T) :
    Eventually (fun n => Q n ∧ T n) := by
    obtain ⟨i,hi⟩ := hq
    obtain ⟨j,hj⟩ := ht
    rcases TreeN.le_total i j with h|h
    · exact ⟨j,fun n hn => ⟨hi n (TreeN.le_trans h hn),hj n hn⟩⟩
    · exact ⟨i,fun n hn => ⟨hi n hn,hj n (TreeN.le_trans h hn)⟩⟩

theorem persistent_obstruction (U : TreeN → H p → H p) (h : ∀ n, Preserves p (U n))
    (x y : H p) (hl : Eventually (fun n => Exclusive p g (U n x) false))
    (hr : Eventually (fun n => Exclusive p g (U n y) true)) :
    Eventually (fun n => ∀ b, P p (C g b) (U n (A p x y)) ≠ Z p) ∧
    ¬ Eventually (fun n => ∃ b, Exclusive p g (U n (A p x y)) b) := by
    obtain ⟨k,hk⟩ := jointly hl hr
    have z : Eventually (fun n => ∀ b, P p (C g b) (U n (A p x y)) ≠ Z p) := by
        refine ⟨k,fun n hn b => ?_⟩
        obtain ⟨⟨a,c⟩,d,e⟩ := hk n hn
        change P p (C g true) _ = _ at c
        change P p (C g false) _ = _ at e
        rw [forced_add p (h n),omegaHaarCompletion_reminimize_add]
        cases b
        · rwa [e,omegaHaarCompletion_add_zero]
        · rwa [c,omegaHaarCompletion_zero_add]
    refine ⟨z,fun w => ?_⟩
    obtain ⟨j,hj⟩ := jointly z w
    obtain ⟨hv,b,_,hb⟩ := hj j (TreeN.le_refl j)
    exact hv (!b) hb

local notation "S" => omegaHaarCompletion_scale

theorem forced_scale {U : H p → H p} (h : Preserves p U) (x : H p) (a : R) :
    U (S p a x) = S p a (U x) := by
    let d := D p (U (S p a x)) (S p a (U x))
    have hd (z : H p) : B p (U z) d = 𝟘 := by
        dsimp only [d]
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            h,h,omegaHaarCompletion_pair_scale_right,add_neg_cancel]
    have hz : B p d d = 𝟘 := by
        change B p (D p _ _) d = _
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,hd,hd,
            mul_zero,neg_zero,add_zero]
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    exact omegaHaarNamedEnergyCompletion_pinned_injective p
        (((omegaHaarCompletion_pair_self_zero p d).mp hz).trans (omegaHaarCompletion_zero_pinned p).symm)

theorem scale_visible (x : H p) {a a' : R} (ha : a'*a = 𝟙) (hx : x ≠ Z p) : S p a x ≠ Z p := by
    intro he
    have hu := congrArg (S p a') he
    rw [omegaHaarCompletion_scale_mul,ha,omegaHaarCompletion_scale_one,
        omegaHaarCompletion_scale_zeroVector] at hu
    exact hx hu

def mixture (x y r : H p) (a d c : R) :=
    A p (A p (S p a x) (S p d y)) (S p c r)

theorem calibrated_mixture (U : TreeN → H p → H p) (h : ∀ n, Preserves p (U n))
    (x y r : H p) (a d c a' d' : R) (ha : a'*a = 𝟙) (hd : d'*d = 𝟙)
    (hl : Eventually (fun n => Exclusive p g (U n x) false))
    (hr : Eventually (fun n => Exclusive p g (U n y) true))
    (hb : Eventually (fun n => ∀ b, P p (C g b) (U n r) = Z p)) :
    Eventually (fun n => ∀ b, P p (C g b) (U n (mixture p x y r a d c)) ≠ Z p) := by
    obtain ⟨k,hk⟩ := jointly (jointly hl hr) hb
    refine ⟨k,fun n hn b => ?_⟩
    obtain ⟨⟨⟨hx,ex⟩,hy,ey⟩,ez⟩ := hk n hn
    change P p (C g true) _ = _ at ex
    change P p (C g false) _ = _ at ey
    rw [mixture,forced_add p (h n),forced_add p (h n),forced_scale p (h n),forced_scale p (h n),
        forced_scale p (h n),omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,ez,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]
    cases b
    · rw [ey,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
      exact scale_visible p _ ha hx
    · rw [ex,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
      exact scale_visible p _ hd hy

theorem robust_obstruction (U : TreeN → H p → H p) (h : ∀ n, Preserves p (U n))
    (x y : H p) (t : R)
    (hl : Eventually (fun n => (t+t)+(t+t) < power p g false (U n x) ∧ power p g true (U n x) ≤ t))
    (hr : Eventually (fun n => (t+t)+(t+t) < power p g true (U n y) ∧ power p g false (U n y) ≤ t)) :
    ¬ (∀ k, ∃ n, TreeN.PathLE k n ∧ ∃ b, power p g b (U n (A p x y)) ≤ t) := by
    intro hinf
    obtain ⟨k,hk⟩ := jointly hl hr
    obtain ⟨n,hn,b,hb⟩ := hinf k
    obtain ⟨⟨u,v⟩,d,e⟩ := hk n hn
    cases b
    · exact leakage p g (h n) x y false t e u hb
    · rw [omegaHaarCompletion_add_comm p x y] at hb
      exact leakage p g (h n) y x true t v d hb

end LocalStar.Rootless.JointWriter
