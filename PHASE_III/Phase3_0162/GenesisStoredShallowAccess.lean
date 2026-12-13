import Phase3_0162.GenesisStoredPhaseRegion
import Phase3_0154.ExteriorSpectators

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_reflection
local notation "U" => p3exRunCuts
local notation "J" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "M" => ffAutoDualMark
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "v" => (fun n => c₁ :: p3ppSpine (ffAutAge true n) [c₀,c₀])
local notation "cut" => (fun (o : N) (a : TreeN × W) => r249Deep o TreeN.zero (Prod.fst a) (Prod.snd a))

theorem ff_stored_spine_count (k : TreeN) (w : W) :
    LocalStar.countL (p3ppSpine k w) = k + LocalStar.countL w := by
    induction k generalizing w with
    | nil => rfl
    | cons c k ih =>
      cases c
      change LocalStar.countL (p3ppSpine k (c₀::w)) = TreeN.succ k + LocalStar.countL w
      rw [ih,TreeN.succ_add]
      change k + TreeN.succ (LocalStar.countL w) = _
      rw [TreeN.add_succ]

theorem ff_stored_left_depth (n : TreeN) : TreeN.PathLE n (LocalStar.countL (v n)) := by
    change TreeN.PathLE n (TreeN.succ (LocalStar.countL (p3ppSpine (ffAutAge true n) [c₀,c₀])))
    rw [ff_stored_spine_count]
    exact TreeN.le_trans (ff_stored_front_ahead n)
      (TreeN.le_trans (TreeN.le_add _ _) (TreeN.le_of_lt (TreeN.lt_succ_self _)))

theorem ff_stored_shallow_word_signed (o : N) (w : W) (cs : List (TreeN × W))
    (hc : ∀ a, a ∈ cs → TreeN.PathLE (LocalStar.countL a.2) (LocalStar.countL w)) :
    ∃ b : Bool, U o (cs.map (cut o)) (e o w) = ffSigned o b (e o w) := by
    apply ff_signed_word
    intro a ha
    obtain ⟨k,hk,hka⟩ := List.mem_map.mp ha
    subst a
    rcases ff_no_ancestor_reflect o TreeN.zero k.1 (TreeN.zero_le _) w k.2
      (r249Amplitude TreeN.zero c₀) (r249_amp_balanced _ _)
      (ff_depth_no_ancestor w k.2 (hc k hk)) with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem ff_stored_shallow_word_cross_zero (z : TreeZ) (n k : TreeN) (cs : List (TreeN × W))
    (hn : TreeN.PathLE k n)
    (hc : ∀ a, a ∈ cs → TreeN.PathLE (LocalStar.countL a.2) k) :
    B (O z) (M z false n) (U (O z) (cs.map (cut (O z))) (M z true n)) = 𝟘 := by
    have hl : M z false n = e (O z) (v n) := by
      unfold ffAutoDualMark ffDualMark
      rw [ite_eq_right (by decide : false ≠ true)]
      rfl
    have ho : B (O z) (M z false n) (M z true n) = 𝟘 := by
      unfold ffAutoDualMark
      exact ff_dual_mark_cross z false true (by decide) _ _
    obtain ⟨b,hb⟩ := ff_stored_shallow_word_signed (O z) (v n) cs
      (fun a ha => TreeN.le_trans (hc a ha) (TreeN.le_trans hn (ff_stored_left_depth n)))
    rw [← hl] at hb
    have hp := (ff_capture_run_pair (O z) (cs.map (cut (O z))) (M z false n) (M z true n)).trans ho
    rw [hb] at hp
    cases b
    · simp only [ffSigned,Bool.false_eq_true,ite_false] at hp; exact hp
    · simp only [ffSigned,ite_true,omegaHaarCompletion_pair_neg_left] at hp
      have he := congrArg (fun r : TreeR QStar => -r) hp
      rw [neg_neg,neg_zero] at he
      exact he

theorem ff_stored_shallow_word_equal_reads (z : TreeZ) (n k : TreeN) (cs : List (TreeN × W))
    (hn : TreeN.PathLE k n)
    (hc : ∀ a, a ∈ cs → TreeN.PathLE (LocalStar.countL a.2) k) :
    B (O z) (M z false n) (U (O z) (cs.map (cut (O z))) (J (O z) (M z false n) (M z true n))) =
    B (O z) (M z false n) (U (O z) (cs.map (cut (O z))) (D (O z) (M z false n) (M z true n))) := by
    unfold omegaHaarCompletion_difference
    rw [ff_run_add,ff_run_add,ffRunNeg,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
      ff_stored_shallow_word_cross_zero z n k cs hn hc,neg_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_stored_spine_count
#print axioms LocalStar.Rootless.ff_stored_left_depth
#print axioms LocalStar.Rootless.ff_stored_shallow_word_signed
#print axioms LocalStar.Rootless.ff_stored_shallow_word_cross_zero
#print axioms LocalStar.Rootless.ff_stored_shallow_word_equal_reads
