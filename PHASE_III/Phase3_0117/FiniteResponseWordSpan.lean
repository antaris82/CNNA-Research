import Phase3_0105.Trace
import Phase3_0117.WordBudget
import TreeAnalysis.DyadicPrecision
-- CL-21 (claim c69a8dc15bd54e3da90bb5e79a8e7ad5): accepted candidate FiniteResponseWordSpan.lean, body verbatim.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "I" => OmegaHaarAnchorIndex
local notation "Z" => omegaHaarCompletion_zero g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "C" => omegaHaarCompletion_commutator g
local notation "A" => omegaHaarCompletion_add g
local notation "N" => omegaHaarCompletion_neg g
local notation "S" => omegaHaarCompletion_scale g

inductive CL21Span (L : List H) : H → Prop
  | zero : CL21Span L Z
  | generator {x} : x ∈ L → CL21Span L x
  | add {x y} : CL21Span L x → CL21Span L y → CL21Span L (A x y)
  | neg {x} : CL21Span L x → CL21Span L (N x)
  | scale (r : TreeR QStar) {x} : CL21Span L x → CL21Span L (S r x)

inductive CL21Orbit (L : List I) : H → Prop
  | zero : CL21Orbit L Z
  | comm (a b : I) (x : H) : a ∈ L → b ∈ L → CL21Orbit L (C a b x)
  | project (a : I) {x} : a ∈ L → CL21Orbit L x → CL21Orbit L (P a x)
  | add {x y} : CL21Orbit L x → CL21Orbit L y → CL21Orbit L (A x y)
  | neg {x} : CL21Orbit L x → CL21Orbit L (N x)
  | scale (r : TreeR QStar) {x} : CL21Orbit L x → CL21Orbit L (S r x)

def cl21Ordered (seeds : List H) : List I → List H
  | [] => seeds
  | a :: L =>
    let W := cl21Ordered seeds L
    W ++ W.map (P a)

def cl21Eval : List I → H → H
  | [], x => x
  | a :: L, x => P a (cl21Eval L x)

private theorem cl21_span_contains {L : List H} {T : H → Prop}
    (hz : T Z) (hg : ∀ x ∈ L, T x) (ha : ∀ x y, T x → T y → T (A x y))
    (hn : ∀ x, T x → T (N x)) (hs : ∀ r x, T x → T (S r x))
    {x : H} (hx : CL21Span g L x) : T x := by
  induction hx with
  | zero => exact hz
  | generator hm => exact hg _ hm
  | add _ _ h₁ h₂ => exact ha _ _ h₁ h₂
  | neg _ h => exact hn _ h
  | scale r _ h => exact hs r _ h

private theorem cl21_span_mono {L M : List H} (h : ∀ x ∈ L, CL21Span g M x)
    {x} (hx : CL21Span g L x) : CL21Span g M x :=
  cl21_span_contains g .zero h (fun _ _ => .add) (fun _ => .neg) (fun r _ => .scale r) hx

private theorem cl21_span_sublist {L M : List H} (h : ∀ x ∈ L, x ∈ M)
    {x} (hx : CL21Span g L x) : CL21Span g M x :=
  cl21_span_mono g (fun x hx => .generator (h x hx)) hx

private theorem cl21_project_span (a : I) {L M : List H}
    (h : ∀ x ∈ L, CL21Span g M (P a x)) {x : H}
    (hx : CL21Span g L x) : CL21Span g M (P a x) := by
  apply cl21_span_contains g (T := fun y => CL21Span g M (P a y)) _ h _ _ _ hx
  · rw [omegaHaarCompletion_reminimize_zero]
    exact .zero
  · intro x y hx hy
    rw [omegaHaarCompletion_reminimize_add]
    exact .add hx hy
  · intro x hx
    rw [omegaHaarCompletion_reminimize_neg]
    exact .neg hx
  · intro r x hx
    rw [omegaHaarCompletion_reminimize_scale]
    exact .scale r hx

private theorem cl21_span_into_tail (a : I) (L : List I) (seeds : List H) {x : H}
    (h : CL21Span g (cl21Ordered g seeds L) x) :
    CL21Span g (cl21Ordered g seeds (a :: L)) x :=
  cl21_span_sublist g (fun _ hy => List.mem_append_left _ hy) h

private theorem cl21_span_into_head (a : I) (L : List I) (seeds : List H) {x : H}
    (h : CL21Span g (cl21Ordered g seeds L) x) :
    CL21Span g (cl21Ordered g seeds (a :: L)) (P a x) :=
  cl21_project_span g a (fun _ hy => .generator
    (List.mem_append_right _ (List.mem_map_of_mem hy))) h

private theorem cl21_seed_mem (L : List I) (seeds : List H) {x : H} (h : x ∈ seeds) :
    x ∈ cl21Ordered g seeds L := by
  induction L with
  | nil => exact h
  | cons a L ih => exact List.mem_append_left _ ih

private theorem cl21_swap (a b : I) (x : H) :
    P a (P b x) = A (C a b x) (P b (P a x)) := by
  unfold omegaHaarCompletion_commutator omegaHaarCompletion_difference
  rw [omegaHaarCompletion_add_assoc, omegaHaarCompletion_add_comm g
    (N (P b (P a x))) (P b (P a x)),
    omegaHaarCompletion_add_neg_cancel, omegaHaarCompletion_add_zero]

theorem cl21_ordered_invariant (L : List I) (seeds : List H)
    (hC : ∀ a ∈ L, ∀ b ∈ L, ∀ x, CL21Span g seeds (C a b x)) :
    ∀ a ∈ L, ∀ x, CL21Span g (cl21Ordered g seeds L) x →
      CL21Span g (cl21Ordered g seeds L) (P a x) := by
  induction L with
  | nil =>
    intro a ha
    exact False.elim (List.not_mem_nil ha)
  | cons a L ih =>
    have ht := ih (fun b hb c hc x => hC b (List.mem_cons_of_mem _ hb)
      c (List.mem_cons_of_mem _ hc) x)
    intro b hb x hx
    apply cl21_project_span g b ?_ hx
    intro y hy
    have hu := List.mem_append.mp hy
    rcases List.mem_cons.mp hb with e | hb
    · subst b
      rcases hu with hy | hy
      · exact cl21_span_into_head g a L seeds (.generator hy)
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        rw [omegaHaarCompletion_reminimize_idem]
        exact .generator (List.mem_append_right _ (List.mem_map_of_mem hz))
    · rcases hu with hy | hy
      · exact cl21_span_into_tail g a L seeds (ht b hb y (.generator hy))
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        rw [cl21_swap]
        have hc := hC b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) z
        exact .add
          (cl21_span_sublist g (fun _ hy => cl21_seed_mem g (a :: L) seeds hy) hc)
          (cl21_span_into_head g a L seeds (ht b hb z (.generator hz)))

theorem cl21_ordered_mem (L : List I) (seeds : List H) (x : H) :
    x ∈ cl21Ordered g seeds L ↔
      ∃ (w : List I) (s : H), w.Sublist L ∧ s ∈ seeds ∧ cl21Eval g w s = x := by
  induction L generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨[], x, .slnil, h, rfl⟩
    · rintro ⟨w, s, hw, hs, rfl⟩
      cases hw
      exact hs
  | cons a L ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨w,s,hw,hs,he⟩ := (ih x).1 h
        exact ⟨w,s,.cons a hw,hs,he⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        obtain ⟨w,s,hw,hs,he⟩ := (ih y).1 hy
        exact ⟨a :: w,s,.cons_cons a hw,hs,congrArg (P a) he⟩
    · rintro ⟨w,s,hw,hs,rfl⟩
      cases hw with
      | cons _ ht =>
        exact List.mem_append_left _ ((ih _).2 ⟨_,s,ht,hs,rfl⟩)
      | cons_cons _ ht =>
        exact List.mem_append_right _ (List.mem_map_of_mem ((ih _).2 ⟨_,s,ht,hs,rfl⟩))

theorem cl21_ordered_square_free {L : List I} (hL : L.Nodup)
    {seeds : List H} {x : H} (hx : x ∈ cl21Ordered g seeds L) :
    ∃ (w : List I) (s : H),
      w.Sublist L ∧ w.Nodup ∧ s ∈ seeds ∧ cl21Eval g w s = x := by
  obtain ⟨w,s,hw,hs,he⟩ := (cl21_ordered_mem g L seeds x).1 hx
  exact ⟨w,s,hw,hw.nodup hL,hs,he⟩

private theorem cl21_word_orbit (L : List I) {w : List I}
    (hw : ∀ a ∈ w, a ∈ L) {x : H} (hx : CL21Orbit g L x) :
    CL21Orbit g L (cl21Eval g w x) := by
  induction w with
  | nil => exact hx
  | cons a w ih =>
    exact .project a (hw a (List.mem_cons_self ..))
      (ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)))

theorem cl21_orbit_iff_ordered (L : List I) (seeds : List H)
    (hC : ∀ a ∈ L, ∀ b ∈ L, ∀ x, CL21Span g seeds (C a b x))
    (hS : ∀ s ∈ seeds, CL21Orbit g L s) (x : H) :
    CL21Orbit g L x ↔ CL21Span g (cl21Ordered g seeds L) x := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | comm a b z ha hb =>
      exact cl21_span_sublist g (fun _ hy => cl21_seed_mem g L seeds hy) (hC a ha b hb z)
    | project a ha _ ih => exact cl21_ordered_invariant g L seeds hC a ha _ ih
    | add _ _ h₁ h₂ => exact .add h₁ h₂
    | neg _ h => exact .neg h
    | scale r _ h => exact .scale r h
  · intro hx
    apply cl21_span_contains g (T := CL21Orbit g L) .zero ?_ (fun _ _ => .add)
      (fun _ => .neg) (fun r _ => .scale r) hx
    intro y hy
    obtain ⟨w,s,hw,hs,rfl⟩ := (cl21_ordered_mem g L seeds y).1 hy
    exact cl21_word_orbit g L (fun _ ha => hw.subset ha) (hS s hs)

def cl21Perp (L : List I) (x : H) : Prop :=
  ∀ y : H, CL21Orbit g L y → omegaHaarCompletion_pair g y x = 𝟘

theorem cl21_perp_invariant {L : List I} {a : I} (ha : a ∈ L)
    {x : H} (hx : cl21Perp g L x) : cl21Perp g L (P a x) := by
  intro y hy
  rw [← omegaHaarCompletion_reminimize_selfAdjoint]
  exact hx _ (.project a ha hy)

theorem cl21_perp_commute {L : List I} {a b : I} (ha : a ∈ L) (hb : b ∈ L)
    {x : H} (hx : cl21Perp g L x) : P a (P b x) = P b (P a x) := by
  apply (omegaHaarCompletion_difference_zero_iff g _ _).1
  change C a b x = Z
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_zero_right,
    omegaHaarCompletion_pair_comm g y (C a b x),
    omegaHaarCompletion_commutator_skew,
    omegaHaarCompletion_pair_comm g x (C a b y),hx _ (.comm a b y ha hb),neg_zero]

private theorem cl21_flip (a b : I) (x : H) :
    C a b x = N (C b a x) := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right, neg_sub']

private theorem cl21_plane_span {a b : I} (D : R252RankData g a b) (r s : TreeR QStar) :
    CL21Span g [D.U, r252V D] (r252Plane D r s) := by
  exact .add (.scale r (.generator (List.mem_cons_self ..)))
    (.scale s (.generator (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

private theorem cl21_plane_orbit (L : List I) {a b : I} (ha : a ∈ L) (hb : b ∈ L)
    (D : R252RankData g a b) : CL21Orbit g L D.U ∧ CL21Orbit g L (r252V D) := by
  have he (r s : TreeR QStar) : CL21Orbit g L (r252Plane D r s) := by
    obtain ⟨x,hx⟩ := (r252_C_image D _).2 ⟨r,s,rfl⟩
    rw [← hx]
    exact .comm a b x ha hb
  have h₁ := he 𝟙 𝟘
  have h₂ := he 𝟘 𝟙
  change CL21Orbit g L (A (S 𝟙 D.U) (S 𝟘 (r252V D))) at h₁
  change CL21Orbit g L (A (S 𝟘 D.U) (S 𝟙 (r252V D))) at h₂
  rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero] at h₁
  rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add] at h₂
  exact ⟨h₁,h₂⟩

private theorem cl21_pair_seeds (L : List I) {a b : I} (ha : a ∈ L) (hb : b ∈ L) :
    ∃ u v : H, CL21Orbit g L u ∧ CL21Orbit g L v ∧
      ∀ x, CL21Span g [u,v] (C a b x) ∧ CL21Span g [u,v] (C b a x) := by
  rcases cnnaTrace_commutator_support g a b with h | ⟨D,h⟩ | ⟨D,h⟩
  · refine ⟨Z,Z,.zero,.zero,fun x => ?_⟩
    rw [cl21_flip g b a x, h]
    exact ⟨.zero, .neg .zero⟩
  · obtain ⟨hU,hV⟩ := cl21_plane_orbit g L ha hb D
    refine ⟨D.U,r252V D,hU,hV,fun x => ?_⟩
    obtain ⟨r,s,he⟩ := h x
    have hs : CL21Span g [D.U,r252V D] (C a b x) := by
      rw [he]
      exact cl21_plane_span g D r s
    refine ⟨hs,?_⟩
    rw [cl21_flip g b a x]
    exact .neg hs
  · obtain ⟨hU,hV⟩ := cl21_plane_orbit g L hb ha D
    refine ⟨D.U,r252V D,hU,hV,fun x => ?_⟩
    obtain ⟨r,s,he⟩ := h x
    have hs : CL21Span g [D.U,r252V D] (C b a x) := by
      rw [he]
      exact cl21_plane_span g D r s
    refine ⟨?_,hs⟩
    rw [cl21_flip g a b x]
    exact .neg hs

private theorem cl21_depth_append {X : Type} (L M : List X) :
    Word.depth (L ++ M) = Word.depth L + Word.depth M := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change TreeN.succ (Word.depth (L ++ M)) = TreeN.succ (Word.depth L + Word.depth M)
    rw [ih]

private theorem cl21_depth_map {X Y : Type} (f : X → Y) (L : List X) :
    Word.depth (L.map f) = Word.depth L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change TreeN.succ (Word.depth (L.map f)) = TreeN.succ (Word.depth L)
    rw [ih]

private theorem cl21_pair_row (L : List I) {a : I} (ha : a ∈ L) (B : List I)
    (hb : ∀ b ∈ B, b ∈ L) :
    ∃ W : List H, Word.depth W = Word.depth B + Word.depth B ∧
      (∀ w ∈ W, CL21Orbit g L w) ∧
      ∀ b ∈ B, ∀ x, CL21Span g W (C a b x) ∧ CL21Span g W (C b a x) := by
  induction B with
  | nil => exact ⟨[],rfl,fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons b B ih =>
    obtain ⟨W,hw,ho,hc⟩ := ih (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    obtain ⟨u,v,hu,hv,hr⟩ := cl21_pair_seeds g L ha (hb b (List.mem_cons_self ..))
    refine ⟨u :: v :: W, ?_, ?_, ?_⟩
    · change TreeN.succ (TreeN.succ (Word.depth W)) =
        TreeN.succ (Word.depth B) + TreeN.succ (Word.depth B)
      rw [hw,TreeN.succ_add,TreeN.add_succ]
    · intro w hw'
      rcases List.mem_cons.mp hw' with rfl | hm
      · exact hu
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hv
      · exact ho _ hm
    · intro c hm x
      rcases List.mem_cons.mp hm with rfl | hm
      · have hp : ∀ z ∈ [u,v], z ∈ u :: v :: W :=
          fun _ hz => List.mem_append_left W hz
        exact ⟨cl21_span_sublist g hp (hr x).1, cl21_span_sublist g hp (hr x).2⟩
      · exact ⟨cl21_span_sublist g (fun _ hz => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) (hc c hm x).1,
          cl21_span_sublist g (fun _ hz => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) (hc c hm x).2⟩

private theorem cl21_zero_self (a : I) (x : H) : C a a x = Z := by
  unfold omegaHaarCompletion_commutator
  exact (omegaHaarCompletion_difference_zero_iff g _ _).2 rfl

private theorem cl21_all_seeds (L B : List I) (hB : ∀ a ∈ B, a ∈ L) :
    ∃ W : List H, Word.depth W = p3contSwapBudget (Word.depth B) +
        p3contSwapBudget (Word.depth B) ∧
      (∀ w ∈ W, CL21Orbit g L w) ∧
      ∀ a ∈ B, ∀ b ∈ B, ∀ x, CL21Span g W (C a b x) := by
  induction B with
  | nil => exact ⟨[],rfl,fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a B ih =>
    have hsub : ∀ b ∈ B, b ∈ L := fun b hb => hB b (List.mem_cons_of_mem _ hb)
    obtain ⟨W,hW,ho,hC⟩ := ih hsub
    obtain ⟨V,hV,hv,hR⟩ := cl21_pair_row g L (hB a (List.mem_cons_self ..)) B hsub
    refine ⟨W ++ V, ?_, ?_, ?_⟩
    · rw [cl21_depth_append,hW,hV]
      change _ = (p3contSwapBudget (Word.depth B) + Word.depth B) +
        (p3contSwapBudget (Word.depth B) + Word.depth B)
      exact CSR.add_add_add_comm _ _ _ _
    · intro w hw
      rcases List.mem_append.mp hw with hh | hh
      · exact ho w hh
      · exact hv w hh
    · intro b hb c hc x
      rcases List.mem_cons.mp hb with eb | hbt
      · rcases List.mem_cons.mp hc with ec | hct
        · rw [eb,ec,cl21_zero_self]
          exact .zero
        · rw [eb]
          exact cl21_span_sublist g (fun _ h => List.mem_append_right _ h) (hR c hct x).1
      · rcases List.mem_cons.mp hc with ec | hct
        · rw [ec]
          exact cl21_span_sublist g (fun _ h => List.mem_append_right _ h) (hR b hbt x).2
        · exact cl21_span_sublist g (fun _ h => List.mem_append_left _ h) (hC b hbt c hct x)

theorem cl21_native_seed_list (L : List I) :
    ∃ seeds : List H,
      Word.depth seeds = p3contSwapBudget (Word.depth L) + p3contSwapBudget (Word.depth L) ∧
      (∀ s ∈ seeds, CL21Orbit g L s) ∧
      ∀ a ∈ L, ∀ b ∈ L, ∀ x, CL21Span g seeds (C a b x) :=
  cl21_all_seeds g L L (fun _ h => h)

theorem cl21_ordered_depth (L : List I) (seeds : List H) :
    Word.depth (cl21Ordered g seeds L) = _root_.twoPow (Word.depth L) * Word.depth seeds := by
  induction L with
  | nil => exact (TreeN.one_mul _).symm
  | cons a L ih =>
    change Word.depth (cl21Ordered g seeds L ++ (cl21Ordered g seeds L).map (P a)) =
      (_root_.twoPow (Word.depth L) + _root_.twoPow (Word.depth L)) * Word.depth seeds
    rw [cl21_depth_append,cl21_depth_map,ih,TreeN.right_distrib]

theorem cl21_actual_finite_span (L : List I) :
    ∃ seeds : List H,
      Word.depth seeds = p3contSwapBudget (Word.depth L) + p3contSwapBudget (Word.depth L) ∧
      Word.depth (cl21Ordered g seeds L) =
        _root_.twoPow (Word.depth L) *
          (p3contSwapBudget (Word.depth L) + p3contSwapBudget (Word.depth L)) ∧
      (∀ x, CL21Orbit g L x ↔ CL21Span g (cl21Ordered g seeds L) x) := by
  obtain ⟨seeds,hs,ho,hC⟩ := cl21_native_seed_list g L
  exact ⟨seeds,hs,(cl21_ordered_depth g L seeds).trans (congrArg (fun n =>
    _root_.twoPow (Word.depth L) * n) hs),cl21_orbit_iff_ordered g L seeds hC ho⟩

theorem cl21_actual_finite_span_succ (a : I) (L : List I) :
    ∃ seeds : List H,
      Word.depth (cl21Ordered g seeds (a :: L)) =
        _root_.twoPow (Word.depth (a :: L)) * (Word.depth L * Word.depth (a :: L)) ∧
      (∀ x, CL21Orbit g (a :: L) x ↔ CL21Span g (cl21Ordered g seeds (a :: L)) x) := by
  obtain ⟨seeds,_,hs,he⟩ := cl21_actual_finite_span g (a :: L)
  refine ⟨seeds,?_ ,he⟩
  refine hs.trans (congrArg (fun n => _root_.twoPow (Word.depth (a :: L)) * n) ?_)
  exact p3cont_swap_budget_twice (Word.depth L)

end LocalStar.Rootless
