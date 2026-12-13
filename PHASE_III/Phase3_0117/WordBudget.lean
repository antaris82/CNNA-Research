import Phase3_0116.PrimitiveWordGroup
import Phase3_0105.Memory
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy

def p3contSwapBudget : TreeN → TreeN
  | [] => TreeN.zero
  | _ :: n => p3contSwapBudget n + n

theorem p3cont_swap_budget_twice (n : TreeN) :
    p3contSwapBudget (UnitChild.only :: n) + p3contSwapBudget (UnitChild.only :: n) =
      n * (UnitChild.only :: n) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    let k : TreeN := UnitChild.only :: n
    let b := p3contSwapBudget k
    change (b + k) + (b + k) = k * TreeN.succ k
    have hb : b + b = n * k := ih
    calc
      _ = b + (k + (b + k)) := TreeN.add_assoc b k (b + k)
      _ = b + (b + (k + k)) := congrArg (fun t : TreeN => b + t) (TreeN.add_left_comm k b k)
      _ = (b + b) + (k + k) := (TreeN.add_assoc b b (k + k)).symm
      _ = (n * k) + (k + k) := congrArg (fun t : TreeN => t + (k + k)) hb
      _ = (k + k) + (n * k) := TreeN.add_comm _ _
      _ = k + (k + n * k) := TreeN.add_assoc _ _ _
      _ = k + k * k := rfl
      _ = k * TreeN.succ k := (TreeN.mul_succ k k).symm

inductive P3ContSwapTrace : TreeN → List OmegaHaarAnchorIndex → List OmegaHaarAnchorIndex → Prop
  | nil (w) : P3ContSwapTrace TreeN.zero w w
  | step (p s a b) {n v} : P3ContSwapTrace n (appL p (b :: a :: s)) v →
      P3ContSwapTrace (UnitChild.only :: n) (appL p (a :: b :: s)) v

theorem p3cont_trace_prepend (a : OmegaHaarAnchorIndex) {n w v}
    (h : P3ContSwapTrace n w v) : P3ContSwapTrace n (a :: w) (a :: v) := by
  induction h with
  | nil w => exact .nil _
  | step p s b c _ ih => exact .step (a :: p) s b c ih

theorem p3cont_trace_append {n w v} (h : P3ContSwapTrace n w v) (t : List OmegaHaarAnchorIndex) :
    P3ContSwapTrace n (appL w t) (appL v t) := by
  induction h with
  | nil w => exact .nil _
  | step p s a b _ ih =>
    rw [appL_assoc] at ih ⊢
    exact .step p (appL s t) a b ih

theorem p3cont_trace_trans {n m w v t} (h : P3ContSwapTrace n w v)
    (k : P3ContSwapTrace m v t) : P3ContSwapTrace (n+m) w t := by
  induction h with
  | nil w => exact k
  | @step p s a b n v _ ih =>
    change P3ContSwapTrace (UnitChild.only :: (n + m)) (appL p (a :: b :: s)) t
    exact .step p s a b (ih k)

theorem p3cont_trace_slide (a : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex) :
    P3ContSwapTrace (Word.depth w) (a :: w) (appL w [a]) := by
  induction w with
  | nil => exact .nil _
  | cons b w ih => exact .step [] w a b (p3cont_trace_prepend b ih)

theorem p3cont_reverse_length (w : List OmegaHaarAnchorIndex) :
    Word.depth (p3dnReverseWord w) = Word.depth w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Word.depth (appL (p3dnReverseWord w) [a]) = UnitChild.only :: Word.depth w
    have hh (s : List OmegaHaarAnchorIndex) : Word.depth (appL s [a]) = UnitChild.only :: Word.depth s := by
      induction s with
      | nil => rfl
      | cons b s ihs =>
        change UnitChild.only :: Word.depth (appL s [a]) = UnitChild.only :: (UnitChild.only :: Word.depth s)
        rw [ihs]
    rw [hh, ih]

theorem p3cont_trace_reverse (w : List OmegaHaarAnchorIndex) :
    P3ContSwapTrace (p3contSwapBudget (Word.depth w)) w (p3dnReverseWord w) := by
  induction w with
  | nil => exact .nil _
  | cons a w ih =>
    have hs := p3cont_trace_slide a (p3dnReverseWord w)
    rw [p3cont_reverse_length] at hs
    exact p3cont_trace_trans (p3cont_trace_prepend a ih) hs

section

variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "W" => fun w => r181ResponseEval g (p3dkPrimitiveWordExpr w)
local notation "B" => omegaHaarCompletion_pair g
local notation "R" => omegaHaarCompletion_reflection g

theorem p3cont_swap_pair_read (p s : List OmegaHaarAnchorIndex) (a b : OmegaHaarAnchorIndex)
    (x y : H) :
    B y (W (appL p (a :: b :: s)) x) + - B y (W (appL p (b :: a :: s)) x) =
    B (W (p3dnReverseWord p) y)
      (omegaHaarCompletion_difference g (R a (R b (W s x))) (R b (R a (W s x)))) := by
  have hp (z : H) : B y (W p z) = B (W (p3dnReverseWord p) y) z :=
    (omegaHaarCompletion_pair_comm g y (W p z)).trans
      ((p3dn_word_pair_inverse g p z y).trans
        (omegaHaarCompletion_pair_comm g z (W (p3dnReverseWord p) y)))
  dsimp only at hp ⊢
  rw [p3dn_word_append g p (a :: b :: s) x, p3dn_word_append g p (b :: a :: s) x]
  rw [hp (W (a :: b :: s) x), hp (W (b :: a :: s) x),
    omegaHaarCompletion_pair_difference_right]
  change B (W (p3dnReverseWord p) y)
      (r181ResponseEval g (r186ReflectionExpr a) (r181ResponseEval g (r186ReflectionExpr b) (W s x))) +
    -B (W (p3dnReverseWord p) y)
      (r181ResponseEval g (r186ReflectionExpr b) (r181ResponseEval g (r186ReflectionExpr a) (W s x))) = _
  simp only [r186ReflectionExpr_eval]

theorem p3cont_reflection_pair_plane (a b : OmegaHaarAnchorIndex) :
    ∃ u v : H, ∀ x y : H, B y u = 𝟘 → B y v = 𝟘 →
      B y (omegaHaarCompletion_difference g (R a (R b x)) (R b (R a x))) = 𝟘 := by
  let C := omegaHaarCompletion_commutator g
  let Z := omegaHaarCompletion_zero g
  have hC : ∃ u v : H, ∀ x y : H, B y u = 𝟘 → B y v = 𝟘 → B y (C a b x) = 𝟘 := by
    have hc (d e : OmegaHaarAnchorIndex) (h : R251Cross d e) :
        ∃ u v : H, ∀ x y : H, B y u = 𝟘 → B y v = 𝟘 → B y (C d e x) = 𝟘 := by
      obtain ⟨D⟩ := r252_cross_rank_at g d e h
      refine ⟨D.U, r252V D, ?_⟩
      intro x y hu hv
      obtain ⟨s,t,he⟩ := (r252_C_image D (C d e x)).mp ⟨x,rfl⟩
      rw [he]
      change B y (omegaHaarCompletion_add g (omegaHaarCompletion_scale g s D.U)
        (omegaHaarCompletion_scale g t (r252V D))) = 𝟘
      rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,hu,hv,mul_zero,mul_zero,add_zero]
    have hswap (x y : H) : B y (C a b x) = -B y (C b a x) := by
      unfold C omegaHaarCompletion_commutator
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
      exact (CRing.neg_sub' _ _).symm
    rcases r251_sector_cases a b with hab | hba | hd | hh | hh
    · exact ⟨Z,Z,fun x y _ _ => by
        rw [show C a b x = Z from omegaHaarCompletion_commutator_nested_zero g a b hab x,
          omegaHaarCompletion_pair_zero_right]⟩
    · exact ⟨Z,Z,fun x y _ _ => by
        rw [hswap,show C b a x = Z from omegaHaarCompletion_commutator_nested_zero g b a hba x,
          omegaHaarCompletion_pair_zero_right,neg_zero]⟩
    · exact ⟨Z,Z,fun x y _ _ => by
        rw [show C a b x = Z from omegaHaarCompletion_commutator_disjoint_zero g a b x hd,
          omegaHaarCompletion_pair_zero_right]⟩
    · exact hc a b hh
    · obtain ⟨u,v,hh'⟩ := hc b a hh
      exact ⟨u,v,fun x y hu hv => by rw [hswap,hh' x y hu hv,neg_zero]⟩
  obtain ⟨u,v,h⟩ := hC
  refine ⟨u,v,?_⟩
  intro x y hu hv
  change B y (omegaHaarCompletion_difference g (omegaHaarCompletion_responseStep g a b x)
    (omegaHaarCompletion_responseStep g b a x)) = 𝟘
  rw [omegaHaarCompletion_responseStep_antisym,omegaHaarCompletion_pair_scale_right,
    h x y hu hv,mul_zero]

theorem p3cont_word_trace_support {n w v} (h : P3ContSwapTrace n w v) :
    ∃ dirs : List H, Word.depth dirs = n + n ∧
      ∀ x y : H, (∀ z ∈ dirs, B y z = 𝟘) → B y (W w x) = B y (W v x) := by
  induction h with
  | nil w => exact ⟨[],rfl,fun _ _ _ => rfl⟩
  | @step p s a b n v h ih =>
    obtain ⟨u,t,ht⟩ := p3cont_reflection_pair_plane g a b
    obtain ⟨dirs,hd,hdirs⟩ := ih
    refine ⟨W p u :: W p t :: dirs, ?_, ?_⟩
    · change UnitChild.only :: (UnitChild.only :: Word.depth dirs) = UnitChild.only :: (n + TreeN.succ n)
      rw [hd,TreeN.add_succ]; rfl
    · intro x y hy
      have ha : B y (W p u) = 𝟘 := hy _ List.mem_cons_self
      have hb : B y (W p t) = 𝟘 := hy _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only at ha hb
      rw [omegaHaarCompletion_pair_comm g y, p3dn_word_pair_inverse,
        omegaHaarCompletion_pair_comm g _ (W (p3dnReverseWord p) y)] at ha hb
      have hz := ht (W s x) (W (p3dnReverseWord p) y) ha hb
      have e := (p3cont_swap_pair_read g p s a b x y).trans hz
      have he := (sub_eq_zero_iff _ _).mp e
      exact he.trans (hdirs x y (fun z hz' => hy z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'))))

theorem p3cont_word_reverse_support (w : List OmegaHaarAnchorIndex) :
    ∃ dirs : List H, Word.depth dirs = p3contSwapBudget (Word.depth w) + p3contSwapBudget (Word.depth w) ∧
      ∀ x y : H, (∀ z ∈ dirs, B y z = 𝟘) →
        B y (W w x) = B y (W (p3dnReverseWord w) x) := by
  obtain ⟨dirs,hd,h⟩ := p3cont_word_trace_support g (p3cont_trace_reverse w)
  exact ⟨dirs,hd,h⟩

theorem p3cont_primitive_memory_bridge (w : List OmegaHaarAnchorIndex)
    (a : OmegaHaarAnchorIndex) (X : H) (n : TreeN) :
    let Q := omegaHaarCompletion_residual g a
    let P := omegaHaarCompletion_reminimize g a
    Q (cnnaMemory_iter g (W w) n X) =
    omegaHaarCompletion_add g (cnnaMemory_iter g (fun Y => Q (W w Y)) n (Q X))
      (cnnaMemory_forcing g (fun Y => Q (W w Y))
        (fun k => Q (W w (P (cnnaMemory_iter g (W w) k X)))) n) :=
  cnnaMemory_exact_eliminate g a (W w) (r181ResponseEval_add g (p3dkPrimitiveWordExpr w)) X n

end

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cont_swap_budget_twice
#print axioms LocalStar.Rootless.p3cont_trace_prepend
#print axioms LocalStar.Rootless.p3cont_trace_append
#print axioms LocalStar.Rootless.p3cont_trace_trans
#print axioms LocalStar.Rootless.p3cont_trace_slide
#print axioms LocalStar.Rootless.p3cont_reverse_length
#print axioms LocalStar.Rootless.p3cont_trace_reverse
#print axioms LocalStar.Rootless.p3cont_swap_pair_read
#print axioms LocalStar.Rootless.p3cont_reflection_pair_plane
#print axioms LocalStar.Rootless.p3cont_word_trace_support
#print axioms LocalStar.Rootless.p3cont_word_reverse_support
#print axioms LocalStar.Rootless.p3cont_primitive_memory_bridge

#print axioms LocalStar.Rootless.p3contSwapBudget
#print axioms LocalStar.Rootless.P3ContSwapTrace
