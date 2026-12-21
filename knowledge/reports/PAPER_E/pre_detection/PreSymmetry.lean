import Init

namespace PreSymmetry

universe u v w

def orbit {X : Type u} (step : Nat → X → X) (x : X) : Nat → X
  | 0 => x
  | n + 1 => step n (orbit step x n)

theorem fixed_orbit {X : Type u} (step : Nat → X → X) (swap : X → X)
    (x : X) (hstart : swap x = x)
    (hdyn : ∀ n z, swap (step n z) = step n (swap z)) (n : Nat) :
    swap (orbit step x n) = orbit step x n := by
  induction n with
  | zero => exact hstart
  | succ n ih =>
    rw [orbit, hdyn, ih]

theorem equal_probes {X : Type u} {I : Type v} {A : Type w}
    (step : Nat → X → X) (swap : X → X) (x : X)
    (read : I → X → Bool → A)
    (hstart : swap x = x)
    (hdyn : ∀ n z, swap (step n z) = step n (swap z))
    (hread : ∀ i z, read i (swap z) false = read i z true)
    (i : I) (n : Nat) :
    read i (orbit step x n) false = read i (orbit step x n) true := by
  have h := hread i (orbit step x n)
  rw [fixed_orbit step swap x hstart hdyn n] at h
  exact h

def Exclusive (hit : Bool → Prop) : Prop :=
  (hit false ∧ ¬ hit true) ∨ (hit true ∧ ¬ hit false)

theorem no_exclusive {A : Type u} (read : Bool → A) (keep : A → Prop)
    (h : read false = read true) :
    ¬ Exclusive (fun side => keep (read side)) := by
  intro single
  rcases single with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact hr ((congrArg keep h).mp hl)
  · exact hl ((congrArg keep h).mpr hr)

theorem no_exclusive_history {X : Type u} {I : Type v} {A : Type w}
    (step : Nat → X → X) (swap : X → X) (x : X)
    (read : I → X → Bool → A)
    (hstart : swap x = x)
    (hdyn : ∀ n z, swap (step n z) = step n (swap z))
    (hread : ∀ i z, read i (swap z) false = read i z true)
    (keep : (I → Nat → A) → Prop) :
    ¬ Exclusive (fun side => keep (fun i n => read i (orbit step x n) side)) := by
  apply no_exclusive (fun side i n => read i (orbit step x n) side) keep
  funext i n
  exact equal_probes step swap x read hstart hdyn hread i n

def budget (initial : Nat) (defect : Nat → Nat) : Nat → Nat
  | 0 => initial
  | n + 1 => budget initial defect n + defect n

theorem orbit_bound {X : Type u} (step : Nat → X → X) (swap : X → X)
    (x : X) (close : X → X → Nat → Prop) (initial : Nat) (defect : Nat → Nat)
    (hstart : close (swap x) x initial)
    (htri : ∀ a b c e f, close a b e → close b c f → close a c (e + f))
    (hstep : ∀ n a b e, close a b e → close (step n a) (step n b) e)
    (hdefect : ∀ n z, close (swap (step n z)) (step n (swap z)) (defect n))
    (n : Nat) :
    close (swap (orbit step x n)) (orbit step x n) (budget initial defect n) := by
  induction n with
  | zero => exact hstart
  | succ n ih =>
    rw [orbit, budget, Nat.add_comm]
    exact htri _ _ _ _ _ (hdefect n _) (hstep n _ _ _ ih)

def Within (e a b : Nat) : Prop := a ≤ b + e ∧ b ≤ a + e

def Gap (g : Nat) (p : Bool → Nat) : Prop :=
  p false + g ≤ p true ∨ p true + g ≤ p false

theorem visible_bound {X : Type u} (swap : X → X) (z : X)
    (close : X → X → Nat → Prop) (read : X → Bool → Nat) (e r : Nat)
    (hz : close (swap z) z e)
    (hread : ∀ a b d, close a b d → Within d (read a false) (read b false))
    (hprobe : Within r (read (swap z) false) (read z true)) :
    Within (e + r) (read z false) (read z true) := by
  have h := hread _ _ _ hz
  unfold Within at h hprobe ⊢
  constructor <;> omega

theorem no_gap (g e : Nat) (p : Bool → Nat)
    (h : Within e (p false) (p true)) (hsmall : e < g) : ¬ Gap g p := by
  unfold Within at h
  unfold Gap
  omega

theorem no_persistent_gap (p : Nat → Bool → Nat) (g e : Nat → Nat)
    (hbound : ∀ j, Within (e j) (p j false) (p j true))
    (hsmall : ∀ k, ∃ j, k ≤ j ∧ e j < g j) :
    ¬ ∃ k, ∀ j, k ≤ j → Gap (g j) (p j) := by
  rintro ⟨k, hk⟩
  obtain ⟨j, hkj, hj⟩ := hsmall k
  exact no_gap _ _ _ (hbound j) hj (hk j hkj)

namespace Hidden

abbrev State := Int × Bool

def swap (z : State) : State := (z.1, !z.2)

def step (_ : Nat) (z : State) : State := (z.1 + 1, z.2)

def back (z : State) : State := (z.1 - 1, z.2)

def read (z : State) (side : Bool) : Prop := 0 < z.1 ∧ z.2 = side

def prepare (delay : Nat) (seed : Bool) : State := (-(delay : Int), seed)

theorem swap_twice (z : State) : swap (swap z) = z := by
  unfold swap
  rw [Bool.not_not]

theorem reversible (n : Nat) (z : State) :
    back (step n z) = z ∧ step n (back z) = z := by
  rcases z with ⟨t, seed⟩
  change ((t + 1 - 1, seed) : State) = (t, seed) ∧
    ((t - 1 + 1, seed) : State) = (t, seed)
  rw [Int.add_sub_cancel, Int.sub_add_cancel]
  exact ⟨rfl, rfl⟩

theorem equivar (n : Nat) (z : State) : swap (step n z) = step n (swap z) := rfl

theorem read_equivar (z : State) (side : Bool) :
    read (swap z) side ↔ read z (!side) := by
  change (0 < z.1 ∧ (!z.2) = side) ↔ (0 < z.1 ∧ z.2 = (!side))
  constructor
  · rintro ⟨ht, hs⟩
    rw [← hs, Bool.not_not]
    exact ⟨ht, rfl⟩
  · rintro ⟨ht, hs⟩
    rw [hs, Bool.not_not]
    exact ⟨ht, rfl⟩

theorem asymmetric (z : State) : swap z ≠ z := by
  intro h
  have hbit : (!z.2) = z.2 := congrArg Prod.snd h
  cases hval : z.2 <;> rw [hval] at hbit <;> contradiction

theorem observed (delay n : Nat) (seed side : Bool) :
    read (orbit step (prepare delay seed) n) side ↔ (delay < n ∧ seed = side) := by
  have h : orbit step (prepare delay seed) n = (-(delay : Int) + n, seed) := by
    induction n with
    | zero =>
      change (-(delay : Int), seed) = (-(delay : Int) + 0, seed)
      rw [Int.add_zero]
    | succ n ih =>
      rw [orbit, ih]
      change (-(delay : Int) + n + 1, seed) = (-(delay : Int) + ((n + 1 : Nat) : Int), seed)
      rw [Int.add_assoc]
      rfl
  rw [h]
  change (0 < -(delay : Int) + n ∧ seed = side) ↔ (delay < n ∧ seed = side)
  rw [Int.add_comm (-(delay : Int)), Int.add_neg_eq_sub, Int.sub_pos, Int.ofNat_lt]

theorem quiet (delay n : Nat) (seed side : Bool) (hn : n ≤ delay) :
    ¬ read (orbit step (prepare delay seed) n) side := by
  intro h
  exact Nat.not_lt_of_ge hn ((observed delay n seed side).mp h).1

theorem stable_exclusive (delay n : Nat) (seed : Bool) (hn : delay < n) :
    Exclusive (read (orbit step (prepare delay seed) n)) := by
  unfold Exclusive
  rw [observed, observed]
  cases seed
  · exact Or.inl ⟨⟨hn,rfl⟩, fun h => Bool.false_ne_true h.2⟩
  · exact Or.inr ⟨⟨hn,rfl⟩, fun h => Bool.false_ne_true h.2.symm⟩

end Hidden
end PreSymmetry
