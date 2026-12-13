import Phase3_0202.FoilMultiChannelCycle

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "S" => omegaHaarCompletion_scale

theorem ff_mc_native_iterate_energy (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) (x : H p) (m : TreeN) :
    E p (UnaryPath.iterate (ffMCNativeSweep p v k i j l) m x) = E p x := by
    induction m with
    | nil => rfl
    | cons h m ih =>
        let y := UnaryPath.iterate (ffMCNativeSweep p v k i j l) m x
        change E p (ffMCNativeSweep p v k i j l y) = E p x
        calc
            _ = E p y := by
                rw [← omegaHaarCompletion_pair_self p (ffMCNativeSweep p v k i j l y),
                    ← omegaHaarCompletion_pair_self p y,ff_mc_native_sweep_pair p v k i j l hij hjl hli]
            _ = _ := ih

theorem ff_mc_native_axis_energy_exclusion (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) (x y : H p)
    (hd : E p x = E p y → B p (ffMCNativeAxis p v k i j l) x ≠ B p (ffMCNativeAxis p v k i j l) y)
    (m : TreeN) : UnaryPath.iterate (ffMCNativeSweep p v k i j l) m x ≠ y := by
    intro he
    have h := ff_mc_native_iterate_energy p v k i j l hij hjl hli x m
    rw [he] at h
    exact (ff_mc_native_target_exclusion p v k i j l hij hjl hli x y (hd h.symm) m) he

theorem ff_mc_native_single_exclusion (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) (x : H p)
    (hd : ∀ a, a = i ∨ a = j ∨ a = l → ∀ t : F,
      E p x = E p (S p t (ffMCArm p v k a)) →
        B p (ffMCNativeAxis p v k i j l) x ≠ B p (ffMCNativeAxis p v k i j l) (S p t (ffMCArm p v k a)))
    (m : TreeN) : ¬ ∃ a, (a = i ∨ a = j ∨ a = l) ∧ ∃ t : F,
      UnaryPath.iterate (ffMCNativeSweep p v k i j l) m x = S p t (ffMCArm p v k a) := by
    intro he
    obtain ⟨a,ha,t,ht⟩ := he
    exact (ff_mc_native_axis_energy_exclusion p v k i j l hij hjl hli x _ (hd a ha t) m) ht

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mc_native_iterate_energy
#print axioms LocalStar.Rootless.ff_mc_native_axis_energy_exclusion
#print axioms LocalStar.Rootless.ff_mc_native_single_exclusion
