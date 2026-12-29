import Rootless_Ends.H0CommonPast

/-! Claude, check lemma for Review 4 (evidence, not an integration candidate).
Any set with a labelled child map, exactly one parent, connected and without a
directed cycle is a relabelled copy of Omega. -/
namespace LocalStar.Rootless.WarumReview
open TreeZ

def swapLabel (a b c : TreeN) : TreeN := if c = a then b else if c = b then a else c

theorem swap_left (a b : TreeN) : swapLabel a b a = b := ite_eq_left rfl

theorem swap_back (a b c : TreeN) : swapLabel b a (swapLabel a b c) = c := by
  unfold swapLabel
  by_cases h : c = a
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases k : c = b
    · subst k
      rw [ite_eq_left rfl]
      by_cases e : a = c
      · exact absurd e.symm h
      · rw [ite_eq_right e, ite_eq_left rfl]
    · rw [ite_eq_right k, ite_eq_right k, ite_eq_right h]

/-- Repeated application, counted by a unary number. -/
def iter {A : Type} (f : A → A) : TreeN → A → A
  | [], a => a
  | _ :: n, a => iter f n (f a)

theorem iter_succ {A : Type} (f : A → A) (c : UnitChild) (n : TreeN) (a : A) :
    iter f (c :: n) a = f (iter f n a) := by
  induction n generalizing a with
  | nil => rfl
  | cons d n ih => exact ih (f a)

/-- The four defining properties: child and (parent, label) are inverse,
two points share an ancestor, no point is its own proper ancestor. -/
structure LabelledRootlessTree (V : Type) where
  ch : V → TreeN → V
  par : V → V
  lab : V → TreeN
  ch_par : ∀ v, ch (par v) (lab v) = v
  par_ch : ∀ v c, par (ch v c) = v
  lab_ch : ∀ v c, lab (ch v c) = c
  shared : ∀ v w, ∃ m n, iter par m v = iter par n w
  noCycle : ∀ c n v, iter par (c :: n) v ≠ v

variable {V : Type} (T : LabelledRootlessTree V) (x0 : V)

def spineMap (z : TreeZ) : V :=
  iter (fun v => T.ch v TreeN.zero) z.pos (iter T.par z.neg x0)

theorem spineMap_mk (m n : TreeN) (d : UnitChild) :
    spineMap T x0 (mkZ m (d :: n)) = T.par (spineMap T x0 (mkZ m n)) := by
  induction m generalizing n d with
  | nil => exact iter_succ T.par d n x0
  | cons c m ih =>
    cases n with
    | nil =>
      have h : T.par (spineMap T x0 (mkZ (c :: m) [])) =
          iter (fun v => T.ch v TreeN.zero) m x0 := by
        show T.par (iter (fun v => T.ch v TreeN.zero) (c :: m) x0) = _
        rw [iter_succ]; exact T.par_ch _ _
      rw [h]; cases m <;> rfl
    | cons e n => exact ih n e

theorem spineMap_parent (z : TreeZ) :
    spineMap T x0 (z + -oneZ) = T.par (spineMap T x0 z) := by
  have h : z + -oneZ = mkZ z.pos (UnitChild.only :: z.neg) := by
    have h1 : z + -oneZ = mkZ z.pos z.neg + mkZ TreeN.zero TreeN.one := by
      rw [mkZ_self]; exact congrArg (z + ·) (neg_mk _ _)
    have h2 : z.neg + TreeN.one = UnitChild.only :: z.neg := by
      rw [UnaryPath.cons_eq_extend]
      show z.neg + TreeN.succ TreeN.zero = TreeN.succ z.neg
      rw [TreeN.add_succ, TreeN.add_zero]
    rw [h1, add_mk, TreeN.add_zero, h2]
  rw [h, spineMap_mk, mkZ_self]

def spineLabel (z : TreeZ) : TreeN := T.lab (spineMap T x0 (z + oneZ))

def sideMap (z : TreeZ) (c : TreeN) : Word TreeN → V
  | [] => T.ch (spineMap T x0 z) (swapLabel TreeN.zero (spineLabel T x0 z) c)
  | d :: w => T.ch (sideMap z c w) d

def toTree : OmegaNode TreeN.zero → V
  | .spine z => spineMap T x0 z
  | .side z c _ w => sideMap T x0 z c w

def childLabel : OmegaNode TreeN.zero → TreeN → TreeN
  | .spine z, c => swapLabel TreeN.zero (spineLabel T x0 z) c
  | .side _ _ _ _, c => c

def childLabelInv : OmegaNode TreeN.zero → TreeN → TreeN
  | .spine z, c => swapLabel (spineLabel T x0 z) TreeN.zero c
  | .side _ _ _ _, c => c

theorem childLabel_inv (v : OmegaNode TreeN.zero) (c : TreeN) :
    childLabelInv T x0 v (childLabel T x0 v c) = c ∧
      childLabel T x0 v (childLabelInv T x0 v c) = c := by
  cases v with
  | spine z => exact ⟨swap_back _ _ c, swap_back _ _ c⟩
  | side z d h w => exact ⟨rfl, rfl⟩

theorem toTree_parent (v : OmegaNode TreeN.zero) :
    toTree T x0 (omegaParent TreeN.zero v) = T.par (toTree T x0 v) := by
  cases v with
  | spine z => exact spineMap_parent T x0 z
  | side z c h w => cases w with
    | nil => exact (T.par_ch _ _).symm
    | cons d w => exact (T.par_ch _ _).symm

/-- The map respects children up to a permutation of the labels at each node. -/
theorem toTree_step (v : OmegaNode TreeN.zero) (c : TreeN) :
    toTree T x0 (omegaStep TreeN.zero v c) = T.ch (toTree T x0 v) (childLabel T x0 v c) := by
  cases v with
  | side z d h w => rfl
  | spine z =>
    by_cases h : c = TreeN.zero
    · subst h
      have hp := omegaParent_step TreeN.zero (OmegaNode.spine z) TreeN.zero
      have hs : omegaStep TreeN.zero (OmegaNode.spine z) TreeN.zero = .spine (z + oneZ) := by
        simp only [omegaStep, dite_eq_left]
      rw [hs] at hp ⊢
      have hq := toTree_parent T x0 (.spine (z + oneZ))
      rw [hp] at hq
      show _ = T.ch _ (swapLabel TreeN.zero (spineLabel T x0 z) TreeN.zero)
      rw [swap_left, hq]
      exact (T.ch_par _).symm
    · have hs : omegaStep TreeN.zero (OmegaNode.spine z) c = .side z c h [] := dite_eq_right h
      rw [hs]; rfl

theorem toTree_iter (n : TreeN) (v : OmegaNode TreeN.zero) :
    toTree T x0 (iter (omegaParent TreeN.zero) n v) = iter T.par n (toTree T x0 v) := by
  induction n generalizing v with
  | nil => rfl
  | cons c n ih => exact (ih _).trans (congrArg (iter T.par n) (toTree_parent T x0 v))

theorem iter_inj (m n : TreeN) (v : V) (h : iter T.par m v = iter T.par n v) : m = n := by
  induction m generalizing n v with
  | nil => cases n with
    | nil => rfl
    | cons d n => exact absurd h.symm (T.noCycle d n v)
  | cons c m ih => cases n with
    | nil => exact absurd h (T.noCycle c m v)
    | cons d n => cases c; cases d; exact congrArg _ (ih n (T.par v) h)

theorem toTree_sibling (u v : OmegaNode TreeN.zero)
    (hp : omegaParent TreeN.zero u = omegaParent TreeN.zero v)
    (h : toTree T x0 u = toTree T x0 v) : u = v := by
  have hu := toTree_step T x0 (omegaParent TreeN.zero u) (omegaIncoming TreeN.zero u)
  have hv := toTree_step T x0 (omegaParent TreeN.zero u) (omegaIncoming TreeN.zero v)
  rw [omegaStep_parent] at hu
  rw [hp, omegaStep_parent, ← hp] at hv
  have hl := congrArg T.lab (hu.symm.trans (h.trans hv))
  rw [T.lab_ch, T.lab_ch] at hl
  have hc := congrArg (childLabelInv T x0 (omegaParent TreeN.zero u)) hl
  rw [(childLabel_inv T x0 _ _).1, (childLabel_inv T x0 _ _).1] at hc
  rw [← omegaStep_parent TreeN.zero u, ← omegaStep_parent TreeN.zero v, hp, hc]

theorem descend_iter (a : OmegaNode TreeN.zero) (w : Word TreeN) :
    ∃ n, iter (omegaParent TreeN.zero) n (omegaDescend TreeN.zero a w) = a := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons c w ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨UnitChild.only :: n, ?_⟩
    show iter _ n (omegaParent TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero a w) c)) = a
    rw [omegaParent_step]; exact hn

theorem toTree_injective (u v : OmegaNode TreeN.zero)
    (h : toTree T x0 u = toTree T x0 v) : u = v := by
  obtain ⟨a, ⟨p, hp⟩, ⟨q, hq⟩⟩ := omega_shared_past u v
  obtain ⟨m, hm⟩ := descend_iter a p
  obtain ⟨n, hn⟩ := descend_iter a q
  rw [hp] at hm
  rw [hq] at hn
  have e : m = n := by
    apply iter_inj T m n (toTree T x0 u)
    rw [← toTree_iter, hm, h, ← toTree_iter, hn]
  subst e
  have key : ∀ (k : TreeN) (u v : OmegaNode TreeN.zero), toTree T x0 u = toTree T x0 v →
      iter (omegaParent TreeN.zero) k u = iter (omegaParent TreeN.zero) k v → u = v := by
    intro k
    induction k with
    | nil => intro u v _ e; exact e
    | cons c k ih =>
      intro u v h e
      refine toTree_sibling T x0 u v (ih _ _ ?_ e) h
      rw [toTree_parent, toTree_parent, h]
  exact key m u v h (hm.trans hn.symm)

theorem toTree_surjective (v : V) : ∃ u, toTree T x0 u = v := by
  have base : toTree T x0 (.spine zeroZ) = x0 := rfl
  obtain ⟨m, n, h⟩ := T.shared v x0
  have key : ∀ (k : TreeN) (v : V), (∃ u, toTree T x0 u = iter T.par k v) →
      ∃ u, toTree T x0 u = v := by
    intro k
    induction k with
    | nil => intro v e; exact e
    | cons c k ih =>
      intro v e
      obtain ⟨u, hu⟩ := ih (T.par v) e
      refine ⟨omegaStep TreeN.zero u (childLabelInv T x0 u (T.lab v)), ?_⟩
      rw [toTree_step, (childLabel_inv T x0 u _).2, hu, T.ch_par]
  refine key m v ⟨iter (omegaParent TreeN.zero) n (.spine zeroZ), ?_⟩
  rw [toTree_iter, base, h]

/-- **Omega is determined by its four properties.** For every such tree and every
chosen base point there is a bijection from Omega preserving parents. -/
theorem omega_unique_up_to_relabelling (T : LabelledRootlessTree V) (x0 : V) :
    ∃ f : OmegaNode TreeN.zero → V,
      f (.spine zeroZ) = x0 ∧
      (∀ u v, f u = f v → u = v) ∧ (∀ v, ∃ u, f u = v) ∧
      (∀ u, f (omegaParent TreeN.zero u) = T.par (f u)) :=
  ⟨toTree T x0, rfl, toTree_injective T x0, toTree_surjective T x0, toTree_parent T x0⟩

theorem iter_descend (c : UnitChild) (n : TreeN) (v : OmegaNode TreeN.zero) :
    ∃ d w, omegaDescend TreeN.zero (iter (omegaParent TreeN.zero) (c :: n) v) (d :: w) = v := by
  induction n generalizing v c with
  | nil => exact ⟨omegaIncoming TreeN.zero v, [], omegaStep_parent TreeN.zero v⟩
  | cons e n ih =>
    obtain ⟨d, w, h⟩ := ih e (omegaParent TreeN.zero v)
    refine ⟨omegaIncoming TreeN.zero v, d :: w, ?_⟩
    show omegaStep TreeN.zero (omegaDescend TreeN.zero
      (iter (omegaParent TreeN.zero) (e :: n) (omegaParent TreeN.zero v)) (d :: w)) _ = v
    rw [h]; exact omegaStep_parent TreeN.zero v

/-- Omega itself has the four properties, so the hypothesis is not empty. -/
def omegaTree : LabelledRootlessTree (OmegaNode TreeN.zero) where
  ch := omegaStep TreeN.zero
  par := omegaParent TreeN.zero
  lab := omegaIncoming TreeN.zero
  ch_par := omegaStep_parent TreeN.zero
  par_ch := omegaParent_step TreeN.zero
  lab_ch := omegaIncoming_step TreeN.zero
  shared := fun v w => by
    obtain ⟨a, ⟨p, hp⟩, ⟨q, hq⟩⟩ := omega_shared_past v w
    obtain ⟨m, hm⟩ := descend_iter a p
    obtain ⟨n, hn⟩ := descend_iter a q
    rw [hp] at hm
    rw [hq] at hn
    exact ⟨m, n, hm.trans hn.symm⟩
  noCycle := fun c n v e => by
    obtain ⟨d, w, h⟩ := iter_descend c n v
    rw [e] at h
    cases omega_no_forward_cycle TreeN.zero v (d :: w) h

end LocalStar.Rootless.WarumReview
#check @LocalStar.Rootless.WarumReview.omega_unique_up_to_relabelling
#print axioms LocalStar.Rootless.WarumReview.omega_unique_up_to_relabelling
#print axioms LocalStar.Rootless.WarumReview.toTree_step
#print axioms LocalStar.Rootless.WarumReview.childLabel_inv
#print axioms LocalStar.Rootless.WarumReview.omegaTree
