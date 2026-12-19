import NativePhaseTransferDraft
import SwitchBlockDraft

open CSR CRing TField TOField TreeR LocalStar.Rootless
namespace CNNA.FiniteEcho

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "I" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar
variable (p : OmegaNode o)
local notation "V" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "N" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "W" => p3psWord p
local notation "R" => omegaHaarCompletion_reflection p
local notation "Sp" => CL21Span p

def eliminate (f e y : V) := D (S (B f e) y) (S (B f y) e)

theorem eliminate_pair (f e y z : V) :
    B z (eliminate p f e y) = B f e * B z y + -(B f y * B z e) := by
    rw [eliminate,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]

private theorem linear_span (L M : List V) (f e : V)
    (h : ∀ y ∈ L, Sp M (eliminate p f e y)) {y : V} (hy : Sp L y) :
    Sp M (eliminate p f e y) := by
    induction hy with
    | zero =>
        have hz : eliminate p f e Z = Z := by
            apply omegaHaarCompletion_pair_ext p
            intro z
            rw [eliminate_pair,omegaHaarCompletion_pair_zero_right,
                omegaHaarCompletion_pair_zero_right,mul_zero,zero_mul,neg_zero,add_zero]
        rw [hz]
        exact .zero
    | generator hm => exact h _ hm
    | @add x y _ _ hx hy =>
        have ha : eliminate p f e (A x y) = A (eliminate p f e x) (eliminate p f e y) := by
            apply omegaHaarCompletion_pair_ext p
            intro z
            rw [eliminate_pair,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
                eliminate_pair,eliminate_pair,left_distrib,right_distrib,neg_add,add_add_add_comm]
        rw [ha]
        exact .add hx hy
    | @neg x _ hx =>
        have hn : eliminate p f e (N x) = N (eliminate p f e x) := by
            apply omegaHaarCompletion_pair_ext p
            intro z
            rw [eliminate_pair,omegaHaarCompletion_pair_neg_right,
                omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
                eliminate_pair,mul_neg,neg_mul,neg_add]
        rw [hn]
        exact .neg hx
    | @scale t x _ hx =>
        have hs : eliminate p f e (S t x) = S t (eliminate p f e x) := by
            apply omegaHaarCompletion_pair_ext p
            intro z
            rw [eliminate_pair,omegaHaarCompletion_pair_scale_right,
                omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
                eliminate_pair,mul_left_comm (B f e) t,mul_assoc t,left_distrib,mul_neg]
        rw [hs]
        exact .scale _ hx

private theorem dropped (l r : List V) (f e : V) {y : V} (hy : Sp (l ++ e :: r) y)
    (hz : B f y = 𝟘) :
    Sp ((l ++ r).map (eliminate p f e)) (S (B f e) y) := by
    have hu : eliminate p f e y = S (B f e) y := by
        rw [eliminate,hz,omegaHaarCompletion_scale_zero]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
            neg_zero,add_zero]
    rw [← hu]
    refine linear_span p _ _ f e ?_ hy
    intro w hw
    rcases List.mem_append.mp hw with hm | hm
    · exact .generator (List.mem_map_of_mem (List.mem_append_left _ hm))
    rcases List.mem_cons.mp hm with he | hm
    · subst w
      rw [eliminate,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl]
      exact .zero
    · exact .generator (List.mem_map_of_mem (List.mem_append_right _ hm))

private theorem depth_drop (l r : List V) (f e : V) :
    Word.depth (l ++ e :: r) = s (Word.depth ((l ++ r).map (eliminate p f e))) := by
    have hh (z : List V) : Word.depth (z.map (eliminate p f e)) = Word.depth z := by
        induction z with
        | nil => rfl
        | cons a t ih => exact congrArg TreeN.succ ih
    rw [hh]
    induction l with
    | nil => rfl
    | cons a t ih => exact congrArg TreeN.succ ih

private theorem on_span (L : List V) (f : V) (h : ∀ y ∈ L, B f y = 𝟘)
    {x : V} (hx : Sp L x) : B f x = 𝟘 := by
    induction hx with
    | zero => exact omegaHaarCompletion_pair_zero_right _ _
    | generator hm => exact h _ hm
    | add _ _ h₁ h₂ => rw [omegaHaarCompletion_pair_add_right,h₁,h₂,add_zero]
    | neg _ ih => rw [omegaHaarCompletion_pair_neg_right,ih,neg_zero]
    | scale _ _ ih => rw [omegaHaarCompletion_pair_scale_right,ih,mul_zero]

def window (T : V → V) (test : V → Prop) : TreeN → V → Prop
    | [], _ => True
    | _ :: n, x => test x ∧ window T test n (T x)

private theorem combine (T : V → V) (t u v : V → Prop) (h : ∀ x, t x → u x → v x)
    (n : TreeN) (x : V) (ht : window p T t n x) (hu : window p T u n x) :
    window p T v n x := by
    induction n generalizing x with
    | nil => exact True.intro
    | cons a n ih => exact ⟨h x ht.1 hu.1, ih _ ht.2 hu.2⟩

theorem rank_step (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (n : TreeN) (L : List V) (hn : Word.depth L = n)
    (f x : V) (c : F) (hc : c ≠ 𝟘)
    (cols : window p T (fun y => Sp L (S c y)) (s n) x)
    (silence : window p T (fun y => B f y = 𝟘) n (T x)) :
    B f x = 𝟘 := by
    induction n generalizing L f x c with
    | nil =>
        cases L with
        | nil =>
            have hh := on_span p [] f (fun _ hm => False.elim (List.not_mem_nil hm)) cols.1
            rw [omegaHaarCompletion_pair_scale_right] at hh
            exact TreeR.eq_zero_of_mul_eq_zero_of_ne hc hh
        | cons e l => exact False.elim (TreeN.succ_ne_zero (Word.depth l) hn)
    | cons j n ih =>
        cases j
        apply TreeR.eq_of_not_not_eq
        intro bad
        apply bad
        have hgen : ∀ e ∈ L, B f e = 𝟘 := by
            intro e he
            apply TreeR.eq_of_not_not_eq
            intro hp
            obtain ⟨l,r,hr⟩ := List.append_of_mem he
            subst L
            let M := (l ++ r).map (eliminate p f e)
            have hm : Word.depth M = n :=
                TreeN.succ_injective ((depth_drop p l r f e).symm.trans hn)
            have hcols : window p T (fun y => Sp M (S (B f e * c) y)) (s n) (T x) := by
                refine combine p T (fun y => Sp (l ++ e :: r) (S c y)) (fun y => B f y = 𝟘)
                    _ ?_ _ _ cols.2 silence
                intro y hy hz
                rw [← omegaHaarCompletion_scale_mul]
                exact dropped p l r f e hy (by rw [omegaHaarCompletion_pair_scale_right,hz,mul_zero])
            have hs : window p T (fun y => B (T f) y = 𝟘) n (T (T x)) := by
                have lift (m : TreeN) (y : V) (h : window p T (fun z => B f z = 𝟘) m y) :
                    window p T (fun z => B (T f) z = 𝟘) m (T y) := by
                    induction m generalizing y with
                    | nil => exact True.intro
                    | cons a m hj => exact ⟨(iso f y).trans h.1,hj _ h.2⟩
                have takeHead (m : TreeN) (y : V) (h : window p T (fun z => B f z = 𝟘) (s m) y) :
                    window p T (fun z => B f z = 𝟘) m y := by
                    induction m generalizing y with
                    | nil => exact True.intro
                    | cons a m hj => exact ⟨h.1,hj _ h.2⟩
                exact lift n (T x) (takeHead n (T x) silence)
            exact bad ((iso f x).symm.trans
                (ih M hm (T f) (T x) _ (TreeR.mul_ne_zero' hp hc) hcols hs))
        have hh := on_span p L f hgen cols.1
        rw [omegaHaarCompletion_pair_scale_right] at hh
        exact TreeR.eq_zero_of_mul_eq_zero_of_ne hc hh

theorem from_window (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (L : List V) (inv : ∀ y, Sp L y → Sp L (T y))
    (f x : V) (hx : Sp L x)
    (hs : window p T (fun y => B f y = 𝟘) (Word.depth L) (T x)) :
    B f x = 𝟘 := by
    have hu : (𝟙 : F) ≠ 𝟘 := fun he => TreeR.lt_irrefl _ (he ▸ (TreeR.zero_lt_one (K := QStar)))
    refine rank_step p T iso _ L rfl f x 𝟙 hu ?_ hs
    suffices h : ∀ n : TreeN, ∀ z, Sp L z → window p T (fun y => Sp L (S 𝟙 y)) n z from h _ x hx
    intro n
    induction n with
    | nil => exact fun _ _ => True.intro
    | cons j n ih =>
        intro z hz
        exact ⟨by change Sp L (S 𝟙 z); rw [omegaHaarCompletion_scale_one]; exact hz,ih _ (inv _ hz)⟩

theorem word_pair (L : List I) (x y : V) : B (W L x) (W L y) = B x y := by
    induction L generalizing x y with
    | nil => rfl
    | cons a L ih =>
        change B (W L (R a x)) (W L (R a y)) = _
        rw [ih,omegaHaarCompletion_reflection_pair]

theorem four_steps (k : TreeN) (i j : Child (r248Arity k)) (h : i ≠ j)
    (L : List I) (hL : ∀ a ∈ L, a ∈ ffSwitchAlphabet p k i j)
    (f x : V) (hx : Sp (ffSwitchBlockBasis p k i j) x)
    (h₁ : B f (W L x) = 𝟘) (h₂ : B f (W L (W L x)) = 𝟘)
    (h₃ : B f (W L (W L (W L x))) = 𝟘) (h₄ : B f (W L (W L (W L (W L x)))) = 𝟘) :
    B f x = 𝟘 :=
    from_window p _ (word_pair p L) _ (fun _ => ff_switch_block_words_closed p k i j h L hL)
        f x hx ⟨h₁,h₂,h₃,h₄,True.intro⟩

def capacity (cuts : List I) : TreeN :=
    _root_.twoPow (Word.depth cuts) *
        s (p3contSwapBudget (Word.depth cuts) + p3contSwapBudget (Word.depth cuts))

private theorem enlarge (seeds : List V) (x : V) {y : V} (hy : Sp seeds y) : Sp (x :: seeds) y := by
    induction hy with
    | zero => exact .zero
    | generator hm => exact .generator (List.mem_cons_of_mem _ hm)
    | add _ _ h₁ h₂ => exact .add h₁ h₂
    | neg _ ih => exact .neg ih
    | scale _ _ ih => exact .scale _ ih

theorem orbit_span (cuts : List I) (x : V) :
    ∃ L : List V, Word.depth L = capacity cuts ∧ Sp L x ∧
        ∀ w : List I, (∀ a ∈ w, a ∈ cuts) → ∀ y, Sp L y → Sp L (W w y) := by
    obtain ⟨seeds,hs,_,hc⟩ := cl21_native_seed_list p cuts
    let L := cl21Ordered p (x :: seeds) cuts
    have hp := cl21_ordered_invariant p cuts (x :: seeds)
        (fun a ha b hb z => enlarge p seeds x (hc a ha b hb z))
    refine ⟨L,?_,?_,?_⟩
    · unfold L
      rw [cl21_ordered_depth]
      change _root_.twoPow (Word.depth cuts) * s (Word.depth seeds) = _
      rw [hs]
      rfl
    · apply CL21Span.generator
      apply (cl21_ordered_mem p cuts (x :: seeds) x).mpr
      exact ⟨[],x,List.nil_sublist _,List.mem_cons_self ..,rfl⟩
    · intro w
      induction w with
      | nil => exact fun _ _ hy => hy
      | cons a w ih =>
          intro hw y hy
          apply ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) (R a y)
          unfold omegaHaarCompletion_reflection omegaHaarCompletion_difference
          exact .add (.scale _ (hp a (hw a (List.mem_cons_self ..)) y hy)) (.neg hy)

theorem any_word (cuts w : List I) (hw : ∀ a ∈ w, a ∈ cuts) (f x : V)
    (hs : window p (W w) (fun y => B f y = 𝟘) (capacity cuts) (W w x)) :
    B f x = 𝟘 := by
    obtain ⟨L,he,hx,hi⟩ := orbit_span p cuts x
    rw [← he] at hs
    exact from_window p _ (word_pair p w) L (hi w hw) f x hx hs

theorem hold_from_start (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (L : List V) (inv : ∀ y, Sp L y → Sp L (T y))
    (f x : V) (hx : Sp L x) (m : TreeN)
    (hs : window p T (fun y => B f y = 𝟘) (Word.depth L) (UnaryPath.iterate T m x)) :
    B f x = 𝟘 := by
    induction m generalizing x with
    | nil =>
        cases L with
        | nil => exact on_span p [] f (fun _ hm => False.elim (List.not_mem_nil hm)) hx
        | cons a l => exact hs.1
    | cons j m ih =>
        cases j
        have walk (n : TreeN) (y : V) (hy : Sp L y) :
            Sp L (UnaryPath.iterate T n y) := by
            induction n with
            | nil => exact hy
            | cons a n h => exact inv _ h
        have cut (n : TreeN) (y : V) :
            window p T (fun z => B f z = 𝟘) (s n) y →
            window p T (fun z => B f z = 𝟘) n y := by
            induction n generalizing y with
            | nil => exact fun _ => True.intro
            | cons a n h => exact fun ht => ⟨ht.1,h _ ht.2⟩
        have he := from_window p T iso L inv f _ (walk m x hx) hs
        have hh := cut (Word.depth L) (UnaryPath.iterate T m x) ⟨he,hs⟩
        exact ih x hx hh

theorem late_silence (cuts w : List I) (hw : ∀ a ∈ w, a ∈ cuts)
    (f x : V) (m : TreeN)
    (hs : window p (W w) (fun y => B f y = 𝟘) (capacity cuts) (UnaryPath.iterate (W w) m x)) :
    B f x = 𝟘 := by
    obtain ⟨L,he,hx,hi⟩ := orbit_span p cuts x
    rw [← he] at hs
    exact hold_from_start p _ (word_pair p w) L (hi w hw) f x hx m hs

theorem word_difference (w : List I) (x y : V) : W w (D x y) = D (W w x) (W w y) := by
    induction w generalizing x y with
    | nil => rfl
    | cons a l ih =>
        have hd : R a (D x y) = D (R a x) (R a y) := by
            apply omegaHaarCompletion_pair_ext p
            intro z
            rw [← omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_pair_difference_right,
                omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_reflection_selfAdjoint,
                omegaHaarCompletion_reflection_selfAdjoint]
        change W l (R a (D x y)) = D (W l (R a x)) (W l (R a y))
        rw [hd,ih]

theorem late_plateau (cuts w : List I) (hw : ∀ a ∈ w, a ∈ cuts)
    (f x : V) (m : TreeN)
    (hs : window p (W w) (fun y => B f (W w y) = B f y) (capacity cuts)
        (UnaryPath.iterate (W w) m x)) :
    B f (W w x) = B f x := by
    have hh (n : TreeN) (y : V)
        (h : window p (W w) (fun z => B f (W w z) = B f z) n y) :
        window p (W w) (fun z => B f z = 𝟘) n (D (W w y) y) := by
        induction n generalizing y with
        | nil => exact True.intro
        | cons a n ih =>
            refine ⟨?_,?_⟩
            · change B f (D (W w y) y) = 𝟘
              rw [omegaHaarCompletion_pair_difference_right,h.1,add_neg_cancel]
            · rw [word_difference]
              exact ih _ h.2
    have hd : UnaryPath.iterate (W w) m (D (W w x) x) =
        D (W w (UnaryPath.iterate (W w) m x)) (UnaryPath.iterate (W w) m x) := by
        clear hs
        induction m with
        | nil => rfl
        | cons a m ih =>
            exact (congrArg (W w) ih).trans (word_difference p w _ _)
    have ht := late_silence p cuts w hw f (D (W w x) x) m (by rw [hd]; exact hh _ _ hs)
    rw [omegaHaarCompletion_pair_difference_right] at ht
    exact eq_of_add_neg_eq_zero ht

theorem autonomous_silence (cuts : List I) (T : V → V)
    (iso : ∀ f x, B (T f) (T x) = B f x)
    (localWord : ∀ x, ∃ w : List I, (∀ a ∈ w, a ∈ cuts) ∧ T x = W w x)
    (f x : V) (m : TreeN)
    (hs : window p T (fun y => B f y = 𝟘) (capacity cuts) (UnaryPath.iterate T m x)) :
    B f x = 𝟘 := by
    obtain ⟨L,he,hx,hi⟩ := orbit_span p cuts x
    rw [← he] at hs
    refine hold_from_start p T iso L ?_ f x hx m hs
    intro y hy
    obtain ⟨w,hw,eq⟩ := localWord y
    rw [eq]
    exact hi w hw y hy

theorem isometry_add (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x) (x y : V) :
    T (A x y) = A (T x) (T y) := by
    let d := D (T (A x y)) (A (T x) (T y))
    have vanish (u : V) : B (T u) d = 𝟘 := by
        unfold d
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            iso,iso,iso,omegaHaarCompletion_pair_add_right,add_neg_cancel]
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    change B (D (T (A x y)) (A (T x) (T y))) d = 𝟘
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_add_left,
        vanish,vanish,vanish,add_zero,neg_zero,add_zero]

private theorem shared_sum (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (w : List I) (x y : V) (hs : T (A x y) = W w (A x y)) :
    T x = W w x ↔ T y = W w y := by
    rw [isometry_add p T iso,isometry_add p _ (word_pair p w)] at hs
    constructor
    · intro he
      rw [he] at hs
      apply omegaHaarCompletion_pair_ext p
      intro z
      have h := congrArg (B z) hs
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at h
      exact add_left_cancel h
    · intro he
      rw [he] at hs
      apply omegaHaarCompletion_pair_ext p
      intro z
      have h := congrArg (B z) hs
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at h
      exact add_right_cancel h

theorem two_words (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (u v : List I) (pick : ∀ z, T z = W u z ∨ T z = W v z) (x y : V) :
    (T x = W u x ∧ T y = W u y) ∨ (T x = W v x ∧ T y = W v y) := by
    rcases pick x with hx | hx <;> rcases pick y with hy | hy
    · exact Or.inl ⟨hx,hy⟩
    · rcases pick (A x y) with h | h
      · exact Or.inl ⟨hx,(shared_sum p T iso u x y h).mp hx⟩
      · exact Or.inr ⟨(shared_sum p T iso v x y h).mpr hy,hy⟩
    · rcases pick (A x y) with h | h
      · exact Or.inl ⟨(shared_sum p T iso u x y h).mpr hy,hy⟩
      · exact Or.inr ⟨hx,(shared_sum p T iso v x y h).mp hx⟩
    · exact Or.inr ⟨hx,hy⟩

theorem one_witness_decides (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (u v : List I) (pick : ∀ z, T z = W u z ∨ T z = W v z)
    (x : V) (h : T x ≠ W u x) : T = W v := by
    funext y
    rcases two_words p T iso u v pick x y with h₁ | h₂
    · exact False.elim (h h₁.1)
    · exact h₂.2

theorem distinct_contacts (k : TreeN) (i j : Child (r248Arity k)) (h : i ≠ j) :
    let a := ffMCSibCut p k i
    let b := ffMCSibCut p k j
    let u := omegaHaarCompletion_reminimize p a (ffTransferV p k i j)
    R a u ≠ R b u := by
    let a := ffMCSibCut p k i
    let b := ffMCSibCut p k j
    let u := omegaHaarCompletion_reminimize p a (ffTransferV p k i j)
    let e := ffMCSibV p k i
    have hu : B e u = ffSwitchContrastLambda k := by
        have hq : omegaHaarCompletion_reminimize p (r249Base p k) u =
            S (ffSwitchContrastLambda k) e := (ff_switch_one_cut_cross p k i j h).1
        have he : omegaHaarCompletion_reminimize p (r249Base p k) e = e := r249_eval_fixed p k [] i
        have hv : B e e = 𝟙 := r249_eval_unit p k [] i
        have ht := omegaHaarCompletion_reminimize_selfAdjoint p (r249Base p k) e u
        rw [he,hq,omegaHaarCompletion_pair_scale_right,hv,mul_one] at ht
        exact ht
    have ha : omegaHaarCompletion_reminimize p a u = u :=
        omegaHaarCompletion_reminimize_idem p _ _
    have hb : omegaHaarCompletion_reminimize p b u = Z :=
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (ff_ew_sibling_actual_disjoint p k j i h.symm)
    change R a u ≠ R b u
    intro he
    have hv := congrArg (B e) he
    rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_pair_reflection_right,
        ha,hb,omegaHaarCompletion_pair_zero_right,mul_zero,hu,omegaRealTwo_mul_eq_add] at hv
    have heq := add_right_cancel hv
    have hl := (ff_transfer_positive p k i j h).1
    have ht := TreeR.add_lt_add_right (ffSwitchContrastLambda k) hl
    rw [zero_add,heq] at ht
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hl ht)

theorem sibling_rigidity (k : TreeN) (i j : Child (r248Arity k)) (h : i ≠ j)
    (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (pick : ∀ z, T z = R (ffMCSibCut p k i) z ∨ T z = R (ffMCSibCut p k j) z) :
    T = R (ffMCSibCut p k i) ∨ T = R (ffMCSibCut p k j) := by
    let a := ffMCSibCut p k i
    let b := ffMCSibCut p k j
    let u := omegaHaarCompletion_reminimize p a (ffTransferV p k i j)
    have hu : R a u ≠ R b u := distinct_contacts p k i j h
    rcases pick u with ha | hb
    · exact Or.inl (one_witness_decides p T iso [b] [a] (fun z => (pick z).symm) u
          (fun he => hu (ha.symm.trans he)))
    · exact Or.inr (one_witness_decides p T iso [a] [b] pick u
          (fun he => hu (he.symm.trans hb)))

end CNNA.FiniteEcho
