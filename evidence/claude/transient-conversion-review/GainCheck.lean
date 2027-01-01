import Pulse
import Phase3_0264.LiveDischarge
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.GainCheck
open CNNA.Return CNNA.Return.Port CNNA.Pulse
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
variable (p : N)

/-- A reserve that is silent without a signal adds nothing to the reading when a signal is present,
and the reading never carries more energy than the signal. -/
theorem quietReserve (T : H p → H p) (add : ∀ x y, T (A p x y) = A p (T x) (T y))
    (keep : ∀ x, E p (T x) = E p x) (c : OmegaHaarAnchorIndex) (signal reserve : H p)
    (quiet : P p c (T reserve) = Z p) :
    P p c (T (A p signal reserve)) = P p c (T signal) ∧
    E p (P p c (T (A p signal reserve))) ≤ E p signal := by
  have h : P p c (T (A p signal reserve)) = P p c (T signal) := by
    rw [add,omegaHaarCompletion_reminimize_add,quiet,omegaHaarCompletion_add_zero]
  refine ⟨h,?_⟩
  rw [h,← keep signal]
  exact omegaHaarCompletion_reminimize_energy_le p c (T signal)

def run : Nat → H p → H p
  | 0, x => x
  | n+1, x => Pulse.step p (run n x)

theorem stepAdd (x y : H p) : Pulse.step p (A p x y) = A p (Pulse.step p x) (Pulse.step p y) := by
  unfold Pulse.step Pulse.move Shared.collide
  simp only [ff_outlet_rank_add,ff_lateral_limit_add]
theorem runAdd (n : Nat) (x y : H p) : run p n (A p x y) = A p (run p n x) (run p n y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,stepAdd]; rfl
theorem runEnergy (n : Nat) (x : H p) : E p (run p n x) = E p x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,← omegaHaarCompletion_pair_self,Pulse.iso,omegaHaarCompletion_pair_self,ih]

/-- The transient contact cannot amplify from a silent reserve, at any time and in any region. -/
theorem noGain (n : Nat) (c : OmegaHaarAnchorIndex) (signal reserve : H p)
    (quiet : P p c (run p n reserve) = Z p) :
    P p c (run p n (A p signal reserve)) = P p c (run p n signal) ∧
    E p (P p c (run p n (A p signal reserve))) ≤ E p signal :=
  quietReserve p (run p n) (runAdd p n) (runEnergy p n) c signal reserve quiet

/-- A pulse entering A alone leaves twice the amplitude in B that it leaves in A. -/
theorem crossTalk (x : R) :
    let y := Pulse.step p (Pulse.step p (Pulse.start p (thrice x) 𝟘 𝟘))
    B p (out p a (s o)) y = x ∧ B p (out p b (s o)) y = -(twice x) := by
  dsimp only
  rw [lone]
  exact ⟨(readings p o _ _ _).1,(readings p o _ _ _).2.1⟩

theorem waiting : Pulse.step p (incoming p ext (s (s o))) = incoming p ext (s o) := by
  have d : B p (incoming p ext o) (incoming p ext (s (s o))) = 𝟘 :=
    (Shared.gram p).2 _ _ (by decide)
  have h : B p (Shared.axis p) (incoming p ext (s (s o))) = 𝟘 := by
    unfold Shared.axis
    change B p (A p (A p _ _) (incoming p ext o)) _ = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,cross,cross,d,
      add_zero,add_zero]
  rw [Pulse.step,Shared.collide,ff_outlet_rank_pass p _ _ _ h]
  exact route p ext _ _ (home p ext _) (home p ext _) (ff_lateral_limit_arrows p (g ext) (s o)).2.2.1

theorem onlyOuter (u : R) : S p u (incoming p ext (s o)) = Pulse.start p 𝟘 𝟘 u := by
  have e (q : H p) : S p 𝟘 q = Z p := omegaHaarCompletion_scale_zero p q
  simp only [Pulse.start,mix,e,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem stepScale (u : R) (x : H p) : Pulse.step p (S p u x) = S p u (Pulse.step p x) := by
  unfold Pulse.step Pulse.move Shared.collide
  simp only [ff_outlet_rank_scale,ff_lateral_limit_scale]

/-- If the exterior packet comes one step late, the signals of the two inputs are those without an
exterior, and the exterior leaves its own pair of signals behind them. -/
theorem late (x y u : R) :
    run p 3 (A p (Pulse.start p x y 𝟘) (S p u (incoming p ext (s (s o))))) =
    A p (drain p (s o) (x + -k x y 𝟘) (y + -k x y 𝟘) (𝟘 + -k x y 𝟘))
      (drain p o (𝟘 + -k 𝟘 𝟘 u) (𝟘 + -k 𝟘 𝟘 u) (u + -k 𝟘 𝟘 u)) := by
  rw [runAdd]
  have l : run p 3 (Pulse.start p x y 𝟘) =
      drain p (s o) (x + -k x y 𝟘) (y + -k x y 𝟘) (𝟘 + -k x y 𝟘) := by
    change Pulse.step p (Pulse.step p (Pulse.step p (Pulse.start p x y 𝟘))) = _
    rw [twoSteps,travel]
  have r : run p 3 (S p u (incoming p ext (s (s o)))) =
      drain p o (𝟘 + -k 𝟘 𝟘 u) (𝟘 + -k 𝟘 𝟘 u) (u + -k 𝟘 𝟘 u) := by
    change Pulse.step p (Pulse.step p (Pulse.step p (S p u (incoming p ext (s (s o)))))) = _
    rw [stepScale,waiting,onlyOuter,twoSteps]
  rw [l,r]
end CNNA.GainCheck
