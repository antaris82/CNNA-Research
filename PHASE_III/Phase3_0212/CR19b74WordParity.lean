import Phase3_0212.CL104Outlet
import Phase3_0152.PrimitiveWordEval
import Phase3_0133.DarkWords
import Phase3_0024.UnitSign
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/ba5a86def4f54914a5204c035254922b/WordParity.lean, body verbatim; integrated as native module Phase3_0212.CR19b74WordParity.

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_reflection
local notation "P" => omegaHaarCompletion_reminimize
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "F" => TreeR QStar

def cl104WordEven : List OmegaHaarAnchorIndex → Bool
    | [] => true
    | _ :: w => !(cl104WordEven w)

private theorem cl104_neg_invol (p : N) (x : H p) : G p (G p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right, neg_neg]

theorem cl104_word_common_negative (p : N) (w : List OmegaHaarAnchorIndex) (x : H p)
        (hx : ∀ a, InL a w → R p a x = G p x) :
        p3psWord p w x = (if cl104WordEven w then x else G p x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
        have ha := hx a (Or.inl rfl)
        have hw : ∀ b, InL b w → R p b x = G p x := fun b hb => hx b (Or.inr hb)
        have hback : ∀ b, InL b w → R p b (G p x) = G p (G p x) := by
            intro b hb
            calc
                R p b (G p x) = R p b (R p b x) := congrArg (R p b) (hw b hb).symm
                _ = x := omegaHaarCompletion_reflection_involution p b x
                _ = G p (G p x) := (cl104_neg_invol p x).symm
        change p3psWord p w (R p a x) = _
        rw [ha]
        rw [ih (G p x) hback]
        cases hp : cl104WordEven w with
        | false => rw [ite_eq_right Bool.false_ne_true, cl104_neg_invol, cl104WordEven, hp, Bool.not_false, ite_eq_left rfl]
        | true => rw [ite_eq_left rfl, cl104WordEven, hp, Bool.not_true, ite_eq_right Bool.false_ne_true]

theorem cl104_rank_reflection_requires_even_word (p : N) (a : OmegaHaarAnchorIndex)
        (v : H p) (hfixed : P p a v = v) (k : F) (w : List OmegaHaarAnchorIndex)
        (hw : ∀ x, p3psWord p w x = ffOutletRankReflection p k v x) :
        cl104WordEven w = true := by
    let x := p3dotWordDarkEdge p (a :: w) p
    have hnegative : ∀ b, InL b w → R p b x = G p x := fun b hb =>
        p3dot_high_label_common_negative p (a :: w) b (Or.inr hb) p
    have hzero : P p a x = Z p := p3dr_omitted_edge_unit p a _
        (p3dot_high_label_omits (a :: w) a (Or.inl rfl) p)
    have hb : B p v x = 𝟘 := by
        calc
            B p v x = B p (P p a v) x := by rw [hfixed]
            _ = B p v (P p a x) := omegaHaarCompletion_reminimize_selfAdjoint p a v x
            _ = 𝟘 := by rw [hzero, omegaHaarCompletion_pair_zero_right]
    have hu : B p x x = 𝟙 := r163EdgeUnit_pair_self p _
    have h : p3psWord p w x = x := (hw x).trans (ff_outlet_rank_pass p k v x hb)
    rw [cl104_word_common_negative p w x hnegative] at h
    cases he : cl104WordEven w with
    | true => rfl
    | false =>
        exfalso
        rw [he, ite_eq_right Bool.false_ne_true] at h
        have hn := congrArg (B p x) h
        rw [omegaHaarCompletion_pair_neg_right, hu] at hn
        have ht := p3x_real_neg_one_lt_one (K := QStar)
        rw [hn] at ht
        exact TreeR.lt_irrefl _ ht

theorem cl104_buffer_mode_cut_fixed (p v : N) (b : TreeN) (i : P3jrIndex b) :
        P p ⟨v,b⟩ (ffBufferMode p v b i) = ffBufferMode p v b i := by
    unfold ffBufferMode p3jbBlock
    rw [← omegaHaarCompletion_reminimize_rebase, r249_eval_fixed]

theorem cl104_cell_reflection_requires_even_word (p v : N) (b : TreeN)
        (c d : Child (r248Arity b)) (i j : TreeN) (α β : F)
        (w : List OmegaHaarAnchorIndex)
        (hw : ∀ x, p3psWord p w x = ffFoilCellReflect p v b c d i j α β x) :
        cl104WordEven w = true := by
    apply cl104_rank_reflection_requires_even_word p ⟨v,b⟩
        (ffFoilCellMixNormal p v b c d i j α β) _ omegaRealTwo w hw
    unfold ffFoilCellMixNormal
    simp only [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
        cl104_buffer_mode_cut_fixed]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_word_common_negative
#print axioms LocalStar.Rootless.cl104_rank_reflection_requires_even_word
#print axioms LocalStar.Rootless.cl104_buffer_mode_cut_fixed
#print axioms LocalStar.Rootless.cl104_cell_reflection_requires_even_word
