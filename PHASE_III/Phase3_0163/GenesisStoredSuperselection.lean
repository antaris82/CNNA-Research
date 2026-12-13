import Phase3_0162.GenesisStoredShallowAccess
import Rootless_Global.G705HaarRegionalAlgebraNet

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "M" => ffAutoDualMark
local notation "v" => (fun n => c₁ :: p3ppSpine (ffAutAge true n) [c₀,c₀])

def ffShallowRegion (o : N) (k : TreeN) : R185Region :=
    fun a => ∃ (d : TreeN) (w : W), a = r249Deep o TreeN.zero d w ∧
      TreeN.PathLE (LocalStar.countL w) k

def ffStoredLine (o : N) (l x : H o) : H o := S o (B o l x) l

theorem ff_shallow_projector_dichotomy (o : N) (w π : W) (d : TreeN)
    (h : TreeN.PathLE (LocalStar.countL π) (LocalStar.countL w)) :
    P o (r249Deep o TreeN.zero d π) (e o w) = e o w ∨
    P o (r249Deep o TreeN.zero d π) (e o w) = Z o := by
  rcases r249_trichotomy o TreeN.zero π w with h₁ | h₂ | h₃
  · obtain ⟨u,hu⟩ := h₁
    rw [hu]
    exact Or.inl (r249_block_below_fixed o TreeN.zero d (TreeN.zero_le _) π u _ (r249_amp_balanced _ c₀))
  · exact (ff_depth_no_ancestor w π h h₂).elim
  · exact Or.inr (r249_block_disjoint_zero o TreeN.zero d π w _ (r249_amp_balanced _ c₀) h₃)

private theorem ff_line_add (o : N) (l x y : H o) :
    ffStoredLine o l (J o x y) = J o (ffStoredLine o l x) (ffStoredLine o l y) := by
  unfold ffStoredLine
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_scale_add_scalar]

private theorem ff_line_scale (o : N) (l : H o) (r : TreeR QStar) (x : H o) :
    ffStoredLine o l (S o r x) = S o r (ffStoredLine o l x) := by
  unfold ffStoredLine
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_scale_mul]

theorem ff_line_commute_sector (o : N) (l : H o) (a : OmegaHaarAnchorIndex)
    (h : P o a l = l ∨ P o a l = Z o) (x : H o) :
    ffStoredLine o l (P o a x) = P o a (ffStoredLine o l x) := by
  unfold ffStoredLine
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_scale]
  rcases h with h | h
  · rw [h]
  · rw [h,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zeroVector]

theorem ff_stored_shallow_algebra_commutes (z : TreeZ) (n k : TreeN)
    (hn : TreeN.PathLE k n) (X : R181ResponseExpr)
    (hx : r185RegionExpr (ffShallowRegion (O z) k) X) (x : H (O z)) :
    ffStoredLine (O z) (M z false n) (r181ResponseEval (O z) X x) =
      r181ResponseEval (O z) X (ffStoredLine (O z) (M z false n) x) := by
  apply r185RegionExpr_commute (O z) _ _ (ff_line_add _ _) (ff_line_scale _ _) _ X hx x
  intro a ha y
  obtain ⟨d,w,he,hd⟩ := ha
  subst a
  apply ff_line_commute_sector
  have hl : M z false n = e (O z) (v n) := by
    unfold ffAutoDualMark ffDualMark
    rw [ite_eq_right (by decide : false ≠ true)]
    rfl
  rw [hl]
  exact ff_shallow_projector_dichotomy _ _ _ _ (TreeN.le_trans hd (TreeN.le_trans hn (ff_stored_left_depth n)))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_shallow_projector_dichotomy
#print axioms LocalStar.Rootless.ff_line_commute_sector
#print axioms LocalStar.Rootless.ff_stored_shallow_algebra_commutes
