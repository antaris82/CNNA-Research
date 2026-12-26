import Phase3_0264.ClockGeometry
import Phase3_0264.ReturnLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.ClosedReturn
open LocalStar.Rootless.ClockCharge LocalStar.Rootless.ClockGeometry
open LocalStar.Rootless.ResponseDynamics

namespace CNNA.ClockInlet

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero

def inlet (g : FFLateralSite) : FFLateralSite :=
    ⟨g.z,g.height,g.side,g.address,g.arity,g.inlet,g.out,Ne.symm g.separate⟩

variable (p : N) (c : Ports) (b : TreeN)

local notation "g" => c.g.second
local notation "h" => inlet g
local notation "W" => ffLateralIn p g
local notation "Y" => ffLateralOut p g o
local notation "U" => UnaryPath.iterate (round p c b)
local notation "I" => slot p c
local notation "J" => emitted p c b
local notation "D" => TailLedger.incoming p c b
local notation "E" => activeEnergy p c
local notation "K" => turn p h

theorem chamber_read (x : V p) (j : TreeN) :
    occupation p h j x = I (U (s j) x) * I (U (s j) x) := by
    rw [TailLedger.slot_read]
    rfl

theorem supply (x : V p) (n : TreeN) :
    D x (s n) = I x * I x + release p h x n := by
    induction n with
    | nil =>
        change 𝟘 + I x * I x = I x * I x + 𝟘
        rw [zero_add,add_zero]
    | cons u n ih =>
        cases u
        change D x (s n) + I (U (s n) x) * I (U (s n) x) =
            I x * I x + release p h x (s n)
        rw [ih,release_step,chamber_read p c b,add_assoc]

theorem exact_chamber (x : V p) (n : TreeN) :
    E (U (s n) x) + J x (s n) = E x + (I x * I x + release p h x n) := by
    rw [TailLedger.balance,supply]

theorem delayed_cost (x : V p) (m d : TreeN) :
    levelSum p h m x + ffO6LadderCount m * (D x (s (m+d)) + -D x (s m)) ≤
        levelSum p h (m+d) x := by
    rw [supply,supply,CRing.add_sub_add_left]
    exact delay_cost p h x m d

theorem live_tail (x : V p) (k : TreeN) :
    ∃ r : TreeN, ∀ c' : Ports, ∀ b' m d : TreeN, TreeN.PathLE r m →
        let f := TailLedger.incoming p c' b' x
        f (s m) ≤ f (s (m+d)) ∧ f (s (m+d)) ≤ f (s m) + ofQ (eps k : QStar) := by
    obtain ⟨r,hr⟩ := ClockCharge.uniform_tail p x k
    refine ⟨r,?_⟩
    intro c' b' m d hm
    dsimp only
    rw [supply,supply,add_assoc]
    have hh := hr (inlet c'.g.second) m d hm
    exact ⟨TreeR.add_le_add_left _ hh.1,TreeR.add_le_add_left _ hh.2⟩

theorem two_payments (x : V p) :
    graphEnergy p h x =
        I (U (s o) x) * I (U (s o) x) + I (U (s i) x) * I (U (s i) x) := by
    rw [pair_from_ledger,second_tick,chamber_read p c b,chamber_read p c b]

theorem installed_balance (x : V p) :
    E (U (s (s i)) x) + J x (s (s i)) = E x + (I x * I x + graphEnergy p h x) := by
    rw [exact_chamber,graph_two_ticks]

theorem dark_spectrum (x : V p) (hx : ∀ n, fresh p c (U (s n) x) = 𝟘) :
    graphEnergy p h x = 𝟘 ∧ (∀ k, levelSum p h k x = 𝟘) ∧ (∀ n, release p h x n = 𝟘) := by
    have hz (j : TreeN) : occupation p h j x = 𝟘 :=
        (chamber_read p c b x j).trans (FullReturn.dark_stock_later p c b x hx (s j)).2
    refine ⟨?_,?_,?_⟩
    · rw [pair_from_ledger,second_tick,hz,hz,zero_add]
    · intro k
      induction k with
      | nil =>
          change levelSum p h o x = 𝟘
          rw [levelSum,clock_zero,r181AlgebraZero_rep,omegaHaarCompletion_pair_zero_right]
      | cons u k ih =>
          cases u
          change levelSum p h (s k) x = 𝟘
          rw [level_step,ih,hz,mul_zero,zero_add]
    · intro n
      induction n with
      | nil => rfl
      | cons u n ih =>
          cases u
          change release p h x (s n) = 𝟘
          rw [release_step,ih,hz,zero_add]

theorem slot_fixed : K Y = Z p := by
    have hne : (g).out ≠ (g).inlet := fun he => (g).separate (congrArg Child.idx he)
    have hz (j : TreeN) : B p Y (ffLateralOut p h j) = 𝟘 :=
        ff_buffer_arms_orthogonal p (g).node (g).arity (g).out (g).inlet hne o j
    rw [turn,r175SimpleAction,r169Frame,hz,hz,neg_zero,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem rotation_supply (x y : V p) (t : F) (ht : midpoint p K t x y) (n : TreeN) :
    D y (s (s (s n))) = D x (s (s (s n))) := by
    have hi : I y = I x := midpoint_protected p K (turn_skew p h) t x y Y ht (slot_fixed p c)
    rw [supply,supply,hi,midpoint_release p h t x y ht]

theorem timing_at_inlet :
    let x := W o
    let y := W i
    midpoint p K 𝟙 x y ∧ D x (s i) = 𝟙 ∧ D y (s i) = 𝟘 ∧
        ∀ n, D y (s (s (s n))) = D x (s (s (s n))) := by
    have hne : (g).out ≠ (g).inlet := fun he => (g).separate (congrArg Child.idx he)
    have hz (j : TreeN) : I (W j) = 𝟘 :=
        ff_buffer_arms_orthogonal p (g).node (g).arity (g).out (g).inlet hne o j
    have hx : release p h (W o) i = 𝟙 := (timing_only p h).2.1
    have hy : release p h (W i) i = 𝟘 := (timing_only p h).2.2.1
    refine ⟨turn_contact p h,?_,?_,rotation_supply p c b _ _ 𝟙 (turn_contact p h)⟩
    · rw [supply,hz,zero_mul,zero_add,hx]
    · rw [supply,hz,zero_mul,zero_add,hy]

end CNNA.ClockInlet
