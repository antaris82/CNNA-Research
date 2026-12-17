import Phase3_0104.BinaryAtoms
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/ba5a86def4f54914a5204c035254922b/TailBand.lean, body verbatim; integrated as native module Phase3_0212.CR19b74TailBand.

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair

private theorem cl104_app_singleton_ne_nil (w : List TreeN) (c : TreeN) :
        appL w [c] ≠ [] := by
    cases w <;> intro h <;> cases h

theorem cl104_tail_band_subcut (v : N) (b d : TreeN) (c : Child (r248Arity d))
        (hc : TreeN.PathLE (r248Arity b) c.idx) :
        let t := omegaStep o v c.idx
        OmegaHaarAnchorLE ⟨t,o⟩ ⟨v,d⟩ ∧ R251EdgeDisjoint ⟨v,b⟩ ⟨t,o⟩ := by
    let t := omegaStep o v c.idx
    have hstep : omegaDescend o v [c.idx] = t := rfl
    refine ⟨⟨TreeN.zero_le _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[c], rfl⟩⟩, ?_⟩
    apply r251_disjoint_of_no_reach
    · intro hr
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp hr
      have he := omegaDescend_word_injective o v (ArityEmbedding.wordOmega w) [c.idx]
          (hw.trans hstep.symm)
      cases w with
      | nil => cases he
      | cons j w =>
          have hj : j.idx = c.idx := (List.cons.inj he).1
          exact TreeN.not_lt_of_le hc (hj ▸ j.lt)
    · intro hr
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp hr
      have he : omegaDescend o v (appL (ArityEmbedding.wordOmega w) [c.idx]) =
          omegaDescend o v [] := by
          rw [omegaDescend_appL_words, hstep]
          exact hw
      have h := omegaDescend_word_injective o v _ [] he
      exact cl104_app_singleton_ne_nil _ _ h

private theorem cl104_depth_zero_nil (w : List TreeN) (h : Word.depth w = o) : w = [] := by
    cases w with
    | nil => rfl
    | cons j w => exact (TreeN.succ_ne_zero (Word.depth w) h).elim

private theorem cl104_equal_height_selected_eq (v w : N) (b : TreeN)
        (hh : omegaHeight o v = omegaHeight o w)
        (hr : OmegaSelectedWordReach o v (r248Arity b) w) : v = w := by
    obtain ⟨xs, hx⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp hr
    let ys := ArityEmbedding.wordOmega xs
    change omegaDescend o v ys = w at hx
    have hh' : omegaHeight o v + TreeZ.ofN (Word.depth ys) = omegaHeight o v := by
        have h := congrArg (omegaHeight o) hx
        rw [omegaHeight_descend, ← hh] at h
        exact h
    have hz : TreeZ.ofN (Word.depth ys) = (𝟘 : TreeZ) := by
        apply CRing.add_left_cancel (a := omegaHeight o v)
        rw [CSR.add_zero]
        exact hh'
    have hd := TreeZ.ofN_injective (hz.trans TreeZ.ofN_zero.symm)
    have hy : ys = [] := cl104_depth_zero_nil ys hd
    rw [hy] at hx
    exact hx

theorem cl104_equal_height_tail_disjoint (a d : OmegaHaarAnchorIndex)
        (hh : omegaHeight o a.root = omegaHeight o d.root) (hn : a.root ≠ d.root) :
        R251EdgeDisjoint a d := by
    apply r251_disjoint_of_no_reach
    · exact fun h => hn (cl104_equal_height_selected_eq a.root d.root a.b hh h)
    · exact fun h => hn (cl104_equal_height_selected_eq d.root a.root d.b hh.symm h).symm

def cl104TailBandProbe (p v : N) (j : TreeN) (w : R248Word o) :
        OmegaHaarNamedEnergyCompletion p :=
    let t := omegaStep o v j
    omegaHaarCompletion_rebase t p (p3daBinaryMode t w)

theorem cl104_tail_band_probe_actions (p v : N) (b d : TreeN) (c : Child (r248Arity d))
        (hc : TreeN.PathLE (r248Arity b) c.idx) (w : R248Word o) :
        let x := cl104TailBandProbe p v c.idx w
        P p ⟨v,d⟩ x = x ∧ P p ⟨v,b⟩ x = Z p := by
    let t := omegaStep o v c.idx
    let x := cl104TailBandProbe p v c.idx w
    have hx : P p ⟨t,o⟩ x = x := by
        unfold x cl104TailBandProbe
        rw [← omegaHaarCompletion_reminimize_rebase, p3da_binary_mode_fixed]
    obtain ⟨hi, hd⟩ := cl104_tail_band_subcut v b d c hc
    change P p ⟨v,d⟩ x = x ∧ P p ⟨v,b⟩ x = Z p
    constructor
    · calc
        P p ⟨v,d⟩ x = P p ⟨v,d⟩ (P p ⟨t,o⟩ x) := congrArg (P p ⟨v,d⟩) hx.symm
        _ = P p ⟨t,o⟩ x := omegaHaarCompletion_reminimize_nested_up p _ _ hi x
        _ = x := hx
    · rw [← hx, omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd]

theorem cl104_tail_band_probe_gram (p v : N) (j : TreeN) (w : R248Word o) :
        B p (cl104TailBandProbe p v j w) (cl104TailBandProbe p v j w) = 𝟙 := by
    unfold cl104TailBandProbe
    rw [r252_rebase_pair, p3da_binary_mode_unit]

theorem cl104_tail_band_probe_orthogonal (p v : N) (j : TreeN)
        (w z : R248Word o) (hn : w ≠ z) :
        B p (cl104TailBandProbe p v j w) (cl104TailBandProbe p v j z) = 𝟘 := by
    unfold cl104TailBandProbe
    rw [r252_rebase_pair, p3da_binary_mode_orth _ _ _ hn]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_tail_band_subcut
#print axioms LocalStar.Rootless.cl104_equal_height_tail_disjoint
#print axioms LocalStar.Rootless.cl104_tail_band_probe_actions
#print axioms LocalStar.Rootless.cl104_tail_band_probe_gram
#print axioms LocalStar.Rootless.cl104_tail_band_probe_orthogonal
