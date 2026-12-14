import Phase3_0212.C45Parking
-- CL-45 (claim cbff6d08cd9541f3ade81ae76e726d0d): accepted candidate C45FinitePacket.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "W" => R248Word TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "ℓ" => LocalStar.countL

def c45Max (x y : TreeN) : TreeN := if TreeN.PathLE x y then y else x

theorem c45_le_max_left (x y : TreeN) : TreeN.PathLE x (c45Max x y) := by
  unfold c45Max
  by_cases h : TreeN.PathLE x y
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact TreeN.le_refl x

theorem c45_le_max_right (x y : TreeN) : TreeN.PathLE y (c45Max x y) := by
  unfold c45Max
  by_cases h : TreeN.PathLE x y
  · rw [ite_eq_left h]; exact TreeN.le_refl y
  · rw [ite_eq_right h]
    rcases TreeN.le_or_lt x y with h' | h'
    · exact (h h').elim
    · exact TreeN.le_of_lt h'

def c45Bound {ι : Type} (src dst : ι → W) : List ι → TreeN
  | [] => TreeN.zero
  | i::is => c45Max (c45Max (ℓ (src i)) (ℓ (dst i))) (c45Bound src dst is)

theorem c45_bound_depth {ι : Type} (src dst : ι → W) (ls : List ι) (i : ι) (hi : i ∈ ls) :
    TreeN.PathLE (ℓ (src i)) (c45Bound src dst ls) ∧
    TreeN.PathLE (ℓ (dst i)) (c45Bound src dst ls) := by
  induction ls with
  | nil => exact (List.not_mem_nil hi).elim
  | cons j ls ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨TreeN.le_trans (c45_le_max_left _ _) (c45_le_max_left _ _),
        TreeN.le_trans (c45_le_max_right _ _) (c45_le_max_left _ _)⟩
    · exact ⟨TreeN.le_trans (ih hi).1 (c45_le_max_right _ _),
        TreeN.le_trans (ih hi).2 (c45_le_max_right _ _)⟩

section
variable {ι : Type} [DecidableEq ι]

def c45AutoCuts (o : N) (src dst : ι → W) (ls : List ι) : List OmegaHaarAnchorIndex :=
  c45PacketCuts o (c45Bound src dst ls) src dst ls

theorem c45_auto_bound (o : N) (src dst : ι → W) (ls : List ι) (all : ∀ i, i ∈ ls) :
    TreeN.PathLE (ℓ (c45AutoCuts o src dst ls))
      ((ℓ ls * c45Cost (c45Bound src dst ls)) * ℓ CNNAExterior.descent + ℓ ls * TreeN.two) :=
  c45_packet_count o _ _ _ _
    (fun i => (c45_bound_depth src dst ls i (all i)).1)
    (fun i => (c45_bound_depth src dst ls i (all i)).2)

theorem c45_auto_exact (p o : N) (src dst : ι → W) (ls : List ι)
    (nd : ls.Nodup) (all : ∀ i, i ∈ ls)
    (sa : ∀ i j, j ≠ i → ffIncomparable (src j) (src i))
    (ta : ∀ i j, j ≠ i → ffIncomparable (dst j) (dst i))
    (rows : List (ι × TreeR QStar)) :
    p3exRunCuts p (c45AutoCuts o src dst ls) (ffCombination p rows (fun i => ffModeAt p o (src i))) =
      ffCombination p rows (fun i => ffModeAt p o (dst i)) :=
  c45_packet_exact p o _ _ _ _ nd all
    (fun i => (c45_bound_depth src dst ls i (all i)).1)
    (fun i => (c45_bound_depth src dst ls i (all i)).2) sa ta rows

end

end LocalStar.Rootless

