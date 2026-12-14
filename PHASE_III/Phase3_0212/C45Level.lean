import Phase3_0212.C45Parking
import Rootless_Global.G266PrimitiveSectorLevels
import TreeAnalysis.DyadicPrecision
-- CL-45 (claim cbff6d08cd9541f3ade81ae76e726d0d): accepted candidate C45Level.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open ListOps CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "W" => R248Word TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "ℓ" => LocalStar.countL

private theorem c45_mem_iff {α : Type} (x : α) (xs : List α) : x ∈ xs ↔ InL x xs := by
  induction xs with
  | nil => exact ⟨List.not_mem_nil,False.elim⟩
  | cons h t ih =>
    rw [List.mem_cons]
    exact ⟨fun h => h.elim Or.inl (fun h => Or.inr (ih.mp h)),
      fun h => h.elim Or.inl (fun h => Or.inr (ih.mpr h))⟩

private theorem c45_nodup_of_native {α : Type} {xs : List α} (h : NodupL xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    exact List.nodup_cons.mpr ⟨fun e => h.1 ((c45_mem_iff _ _).mp e), ih h.2⟩

abbrev C45Level (n : TreeN) := {w : W // ℓ w = n}

theorem c45_count_depth (w : W) : ℓ w = Word.depth w := by
  induction w with
  | nil => rfl
  | cons c w ih => exact congrArg TreeN.succ ih

def c45LevelWords (n : TreeN) : List W := omegaSectorWords (r248Arity TreeN.zero) n

theorem c45_level_mem (n : TreeN) (w : W) : w ∈ c45LevelWords n ↔ ℓ w = n := by
  rw [c45_mem_iff,c45_count_depth]
  constructor
  · exact omegaSectorWords_depth _ n w
  · intro h
    rw [← h]
    exact omegaSectorWords_complete _ w

def c45LevelLanes (n : TreeN) : List (C45Level n) :=
  (c45LevelWords n).pmap (fun w h => ⟨w,h⟩) (fun w h => (c45_level_mem n w).mp h)

theorem c45_level_nodup (n : TreeN) : (c45LevelLanes n).Nodup := by
  unfold c45LevelLanes
  have hn : (c45LevelWords n).Nodup := c45_nodup_of_native (omegaSectorWords_nodup _ n)
  refine hn.pmap _ ?_
  intro x hx y hy h he
  exact h (congrArg Subtype.val he)

theorem c45_level_complete (n : TreeN) (i : C45Level n) : i ∈ c45LevelLanes n := by
  unfold c45LevelLanes
  exact List.mem_pmap.mpr ⟨i.val,(c45_level_mem n i.val).mpr i.property,Subtype.ext rfl⟩

private theorem c45_count_mapL {α β : Type} (f : α → β) (ls : List α) :
    ℓ (mapL f ls) = ℓ ls := by
  induction ls with
  | nil => rfl
  | cons h t ih => exact congrArg TreeN.succ ih

private theorem c45_count_pmap {α β : Type} {P : α → Prop} (f : ∀ a, P a → β) (ls : List α)
    (h : ∀ a ∈ ls, P a) : ℓ (ls.pmap f h) = ℓ ls := by
  induction ls with
  | nil => rfl
  | cons x ls ih => exact congrArg TreeN.succ (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem c45_level_word_count (n : TreeN) : ℓ (c45LevelWords n) = twoPow n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    change ℓ (appL (mapL (fun w => p3daBinaryChild::w) (c45LevelWords n))
      (appL (mapL (fun w => cnnaBinaryOne::w) (c45LevelWords n)) [])) = twoPow n + twoPow n
    rw [appL_nil,LocalStar.countL_appL,c45_count_mapL,c45_count_mapL,ih]

theorem c45_level_count (n : TreeN) : ℓ (c45LevelLanes n) = twoPow n := by
  rw [c45LevelLanes,c45_count_pmap,c45_level_word_count]

def c45LevelTarget (s : W) {n : TreeN} (w : C45Level n) : W := appL w.val s

theorem c45_level_target_depth (s : W) {n : TreeN} (w : C45Level n) :
    ℓ (c45LevelTarget s w) = n + ℓ s := by
  rw [c45LevelTarget,LocalStar.countL_appL,w.property]

theorem c45_level_source_antichain {n : TreeN} {i j : C45Level n} (h : j ≠ i) :
    ffIncomparable j.val i.val :=
  c45_incomp_eqdepth (j.property.trans i.property.symm) (fun e => h (Subtype.ext e))

theorem c45_level_target_antichain (s : W) {n : TreeN} {i j : C45Level n} (h : j ≠ i) :
    ffIncomparable (c45LevelTarget s j) (c45LevelTarget s i) :=
  c45_incomp_eqdepth ((c45_level_target_depth s j).trans (c45_level_target_depth s i).symm)
    (fun e => h (Subtype.ext (WordAlg.appL_right_cancel e)))

def c45LevelMoves (n : TreeN) (s : W) : List (C45Level n × FFHop) :=
  c45MoveList (n + ℓ s) Subtype.val (c45LevelTarget s) (c45LevelLanes n)

def c45LevelCuts (o : N) (n : TreeN) (s : W) : List OmegaHaarAnchorIndex :=
  c45PacketCuts o (n + ℓ s) Subtype.val (c45LevelTarget s) (c45LevelLanes n)

private theorem c45_source_depth_le (n : TreeN) (s : W) (w : C45Level n) :
    TreeN.PathLE (ℓ w.val) (n + ℓ s) := by
  rw [w.property]
  exact TreeN.le_add _ _

private theorem c45_target_depth_le (n : TreeN) (s : W) (w : C45Level n) :
    TreeN.PathLE (ℓ (c45LevelTarget s w)) (n + ℓ s) := by
  rw [c45_level_target_depth]
  exact TreeN.le_refl _


theorem c45_level_safe (o : N) (n : TreeN) (s : W) :
    FFRouteSafe (fun i : C45Level n => i.val) (c45LevelMoves n s) ∧
    ffRouteFinal (fun i : C45Level n => i.val) (c45LevelMoves n s) = c45LevelTarget s :=
  c45_move_safe o (n + ℓ s) Subtype.val (c45LevelTarget s) (c45LevelLanes n)
    (c45_level_nodup n) (c45_level_complete n) (c45_source_depth_le n s) (c45_target_depth_le n s)
    (fun _ _ => c45_level_source_antichain) (fun _ _ => c45_level_target_antichain s)

theorem c45_level_move_count (n : TreeN) (s : W) :
    TreeN.PathLE (ℓ (c45LevelMoves n s)) (twoPow n * c45Cost (n + ℓ s)) := by
  have h := c45_move_count (n + ℓ s) Subtype.val (c45LevelTarget s) (c45LevelLanes n)
    (c45_source_depth_le n s) (c45_target_depth_le n s)
  rw [c45_level_count] at h
  exact h


def c45LevelCost (n : TreeN) (s : W) : TreeN :=
  let D := n + ℓ s
  (ℓ s + TreeN.two) + ((D + TreeN.two) + (D + TreeN.two)) + TreeN.two

private theorem c45_level_source_extension (n : TreeN) (s : W) (w : C45Level n) :
    ℓ (c45Ext (n + ℓ s) w.val false) = ℓ s + TreeN.two := by
  have h := c45_ext_count _ w.val false (c45_source_depth_le n s w)
  have e : (n + ℓ s) + TreeN.two = (ℓ s + TreeN.two) + n := by
    rw [TreeN.add_assoc,TreeN.add_comm n (ℓ s + TreeN.two)]
  rw [w.property,e] at h
  exact TreeN.add_right_cancel h

private theorem c45_level_target_extension (n : TreeN) (s : W) (w : C45Level n) :
    ℓ (c45Ext (n + ℓ s) (c45LevelTarget s w) true) = TreeN.two := by
  have h := c45_ext_count _ (c45LevelTarget s w) true (c45_target_depth_le n s w)
  rw [c45_level_target_depth,TreeN.add_comm (n + ℓ s) TreeN.two] at h
  exact TreeN.add_right_cancel h

theorem c45_level_sharp_window_count (n : TreeN) (s : W) :
    TreeN.PathLE (ℓ (c45LevelMoves n s)) (twoPow n * c45LevelCost n s) := by
  have h := c45_move_count_by_phase (n + ℓ s) Subtype.val (c45LevelTarget s) (c45LevelLanes n)
    (c45_source_depth_le n s) (c45_target_depth_le n s) (ℓ s + TreeN.two) TreeN.two
    (fun i => (c45_level_source_extension n s i).symm ▸ TreeN.le_refl _)
    (fun i => (c45_level_target_extension n s i).symm ▸ TreeN.le_refl _)
  rw [c45_level_count] at h
  exact h


theorem c45_unit_level_cost (n : TreeN) (c : Child (r248Arity TreeN.zero)) :
    c45LevelCost n [c] = n + n +
      (TreeN.succ TreeN.two + TreeN.succ TreeN.two + TreeN.succ TreeN.two + TreeN.two) := by
  change (TreeN.one + TreeN.two) +
      (((n + TreeN.one) + TreeN.two) + ((n + TreeN.one) + TreeN.two)) + TreeN.two = _
  rw [TreeN.add_assoc n,TreeN.add_assoc n]
  rw [show TreeN.one + TreeN.two = TreeN.succ TreeN.two from rfl]
  simp only [TreeN.add_assoc,TreeN.add_comm,TreeN.add_left_comm]

theorem c45_level_cut_count (o : N) (n : TreeN) (s : W) :
    TreeN.PathLE (ℓ (c45LevelCuts o n s))
      ((twoPow n * c45LevelCost n s) * ℓ CNNAExterior.descent + twoPow n * TreeN.two) := by
  have h := ff_compile_exact_count o Subtype.val (c45LevelMoves n s) (c45LevelLanes n)
  rw [c45_level_count] at h
  refine TreeN.le_trans h (TreeN.add_le_add_right _ ?_)
  rw [TreeN.mul_comm (ℓ (c45LevelMoves n s)),TreeN.mul_comm (twoPow n * c45LevelCost n s)]
  exact TreeN.mul_le_mul_left _ (c45_level_sharp_window_count n s)

theorem c45_level_exact (p o : N) (n : TreeN) (s : W) (rows : List (C45Level n × TreeR QStar)) :
    p3exRunCuts p (c45LevelCuts o n s) (ffCombination p rows (fun i => ffModeAt p o i.val)) =
      ffCombination p rows (fun i => ffModeAt p o (c45LevelTarget s i)) :=
  c45_packet_exact p o (n + ℓ s) Subtype.val (c45LevelTarget s) (c45LevelLanes n)
    (c45_level_nodup n) (c45_level_complete n) (c45_source_depth_le n s) (c45_target_depth_le n s)
    (fun _ _ => c45_level_source_antichain) (fun _ _ => c45_level_target_antichain s) rows

end LocalStar.Rootless

