import Phase3_0152.PrimitiveWordSupport

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "W" => p3psWord

private theorem drp_rec_eval_difference (p : N) (e : R181ResponseExpr) (x y : H p) :
    r181ResponseEval p e (D p x y) =
      D p (r181ResponseEval p e x) (r181ResponseEval p e y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_comm p z (r181ResponseEval p e (D p x y)),
        r181ResponseStar_pair,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p z (r181ResponseEval p e x),
        omegaHaarCompletion_pair_comm p z (r181ResponseEval p e y),
        r181ResponseStar_pair,r181ResponseStar_pair]

theorem ff_drp_word_reflection_tests (p : N) (a : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) :
    ∃ tests : List (H p),
      TreeN.PathLE (LocalStar.countL tests) (TreeN.two * LocalStar.countL w) ∧
        ∀ x, p3psSilent p tests x → R p a (W p w x) = W p w (R p a x) := by
    obtain ⟨tests, hn, h⟩ := p3ps_word_from_cuts p a w
    refine ⟨tests, hn, fun x hx => ?_⟩
    unfold omegaHaarCompletion_reflection
    rw [h x hx]
    simp only [p3ps_word_existing, drp_rec_eval_difference, r181ResponseEval_scale]

def ffDRPSquareBudget : List OmegaHaarAnchorIndex → TreeN
    | [] => TreeN.zero
    | _ :: w => TreeN.two * LocalStar.countL w + ffDRPSquareBudget w

theorem ff_drp_primitive_square_tests (p : N) (w : List OmegaHaarAnchorIndex) :
    ∃ tests : List (H p),
      TreeN.PathLE (LocalStar.countL tests) (ffDRPSquareBudget w) ∧
        ∀ x, p3psSilent p tests x → W p w (W p w x) = x := by
    induction w with
    | nil =>
        exact ⟨[], TreeN.le_refl _, fun _ _ => rfl⟩
    | cons a w ih =>
        obtain ⟨s, hs, hc⟩ := ff_drp_word_reflection_tests p a w
        obtain ⟨t, ht, hsq⟩ := ih
        refine ⟨s.map (R p a) ++ t, ?_, ?_⟩
        · rw [p3ps_count_append,p3ps_count_map,ffDRPSquareBudget]
          exact TreeN.le_trans (TreeN.add_le_add_right _ hs) (TreeN.add_le_add_left _ ht)
        · intro x hx
          have ha : p3psSilent p s (R p a x) :=
            p3ps_silent_pull_reflection p a s x
              (fun v hv => hx v (List.mem_append_left _ hv))
          have hb : p3psSilent p t x := fun v hv => hx v (List.mem_append_right _ hv)
          change W p w (R p a (W p w (R p a x))) = x
          rw [hc _ ha,omegaHaarCompletion_reflection_involution,hsq _ hb]

def ffDRPPrimitiveEven (p : N) (w : List OmegaHaarAnchorIndex) (x : H p) : TreeN → H p
    | [] => x
    | _ :: n => W p w (W p w (ffDRPPrimitiveEven p w x n))

theorem ff_drp_primitive_even_tests (p : N) (w : List OmegaHaarAnchorIndex) :
    ∃ tests : List (H p),
      TreeN.PathLE (LocalStar.countL tests) (ffDRPSquareBudget w) ∧
        ∀ x, p3psSilent p tests x → ∀ n, ffDRPPrimitiveEven p w x n = x := by
    obtain ⟨t, ht, hs⟩ := ff_drp_primitive_square_tests p w
    refine ⟨t, ht, ?_⟩
    intro x hx n
    induction n with
    | nil => rfl
    | cons drpUnit n ih =>
        cases drpUnit
        rw [ffDRPPrimitiveEven,ih,hs _ hx]

theorem ff_drp_primitive_even_dark (p : N) (w : List OmegaHaarAnchorIndex)
    (q : OmegaHaarAnchorIndex) :
    ∃ tests : List (H p),
      TreeN.PathLE (LocalStar.countL tests) (ffDRPSquareBudget w) ∧
        ∀ x, p3psSilent p tests x → P p q x = omegaHaarCompletion_zero p →
          ∀ n, P p q (ffDRPPrimitiveEven p w x n) = omegaHaarCompletion_zero p := by
    obtain ⟨t, ht, h⟩ := ff_drp_primitive_even_tests p w
    exact ⟨t, ht, fun x hx hd n => (congrArg (P p q) (h x hx n)).trans hd⟩

theorem ff_drp_primitive_defect_tests (p : N) (w : List OmegaHaarAnchorIndex) :
    ∃ tests : List (H p),
      TreeN.PathLE (LocalStar.countL tests) (ffDRPSquareBudget w) ∧
        ∀ x z, p3psSilent p tests z → B p z (D p (W p w (W p w x)) x) = 𝟘 := by
    obtain ⟨t, ht, hs⟩ := ff_drp_primitive_square_tests p w
    have hw (u v : H p) : B p (W p w u) (W p w v) = B p u v := by
        simp only [p3ps_word_existing]
        exact p3dk_primitive_word_pair p _ _ _
    refine ⟨t, ht, ?_⟩
    intro x z hz
    have he : B p z (W p w (W p w x)) = B p z x := calc
        _ = B p (W p w (W p w z)) (W p w (W p w x)) :=
            congrArg (fun y => B p y (W p w (W p w x))) (hs z hz).symm
        _ = _ := (hw (W p w z) (W p w x)).trans (hw z x)
    rw [omegaHaarCompletion_pair_difference_right,he,add_neg_cancel]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_word_reflection_tests
#print axioms LocalStar.Rootless.ff_drp_primitive_square_tests
#print axioms LocalStar.Rootless.ff_drp_primitive_even_tests
#print axioms LocalStar.Rootless.ff_drp_primitive_even_dark
#print axioms LocalStar.Rootless.ff_drp_primitive_defect_tests
