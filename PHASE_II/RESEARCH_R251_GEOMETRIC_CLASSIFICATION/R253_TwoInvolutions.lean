import TreeAnalysis.FoundationsClosure
import PrimitiveTree.FiniteChild
import TreeNumbers.PathIntegers

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless


/-! # R251C – Diedergruppen-Normalformen für zwei Sektorreflexionen

Teil A: zwei beliebige Involutionen `L`, `R` auf einem Träger `V`, `T = L∘R`, `S = R∘L = T⁻¹`.
Normalformen `T^j L^ε` mit `j : TreeZ`, `ε : Bool`; Produkt
`(j,ε)(k,δ) = (j + (−1)^ε k, ε ⊕ δ)`.
* Existenz: jedes Wort in `L`,`R` ist eine Normalform (`r251C_eval_nf`), jede Normalform ist ein Wort
  (`r251C_eval_wordOf`); Multiplikationsgesetz `r251C_nf_mul`.
* Trennung: ist `L` eine Rotation, so `T² = I` (`r251C_reflection_rotation_square`).
* Eindeutigkeit ohne Periode: `r251C_nf_injective` (unendliche Diedergruppe).
* Periode `Q+1`: Restklassenreduktion `r251CRed`, Kernbeschreibung und exakte Normalformen.
Teil B: Anwendung auf `L = Refl_a`, `R = Refl_d` auf dem globalen benannten Haar-Träger.
-/

/-! ## Die abstrakte Normalformgruppe `TreeZ × Bool` -/

def r251CXor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

def r251CSgn : Bool → TreeZ → TreeZ
  | false, k => k
  | true, k => -k

def r251CDMul (x y : TreeZ × Bool) : TreeZ × Bool :=
  (x.1 + r251CSgn x.2 y.1, r251CXor x.2 y.2)

def r251CDOne : TreeZ × Bool := (𝟘, false)

def r251CDInv (x : TreeZ × Bool) : TreeZ × Bool := (r251CSgn (!x.2) x.1, x.2)

theorem r251C_dmul_assoc (x y z : TreeZ × Bool) :
    r251CDMul (r251CDMul x y) z = r251CDMul x (r251CDMul y z) := by
  obtain ⟨j,e⟩ := x
  obtain ⟨k,f⟩ := y
  obtain ⟨l,g⟩ := z
  cases e <;> cases f <;> cases g <;>
    simp only [r251CDMul, r251CSgn, r251CXor, Bool.not_true, Bool.not_false, neg_add, neg_neg, add_assoc]

theorem r251C_dmul_one_left (x : TreeZ × Bool) : r251CDMul r251CDOne x = x := by
  obtain ⟨j,e⟩ := x
  cases e <;> simp only [r251CDMul, r251CDOne, r251CSgn, r251CXor, zero_add]

theorem r251C_dmul_one_right (x : TreeZ × Bool) : r251CDMul x r251CDOne = x := by
  obtain ⟨j,e⟩ := x
  cases e <;> simp only [r251CDMul, r251CDOne, r251CSgn, r251CXor, add_zero, neg_zero, Bool.not_false]

theorem r251C_dmul_inv_left (x : TreeZ × Bool) : r251CDMul (r251CDInv x) x = r251CDOne := by
  obtain ⟨j,e⟩ := x
  cases e <;> simp only [r251CDMul, r251CDInv, r251CDOne, r251CSgn, r251CXor, Bool.not_true, Bool.not_false,
    neg_add_cancel, add_neg_cancel]

theorem r251C_dmul_inv_right (x : TreeZ × Bool) : r251CDMul x (r251CDInv x) = r251CDOne := by
  obtain ⟨j,e⟩ := x
  cases e <;> simp only [r251CDMul, r251CDInv, r251CDOne, r251CSgn, r251CXor, Bool.not_true, Bool.not_false,
    add_neg_cancel]

/-! ## Operatoren zu zwei Involutionen -/

section R251CGeneric

variable {V : Type}

def r251CT (L R : V → V) (X : V) : V := L (R X)

def r251CS (L R : V → V) (X : V) : V := R (L X)

def r251CRotPair (L R : V → V) (m n : TreeN) (X : V) : V :=
  UnaryPath.iterate (r251CT L R) m (UnaryPath.iterate (r251CS L R) n X)

def r251CRot (L R : V → V) (z : TreeZ) (X : V) : V := r251CRotPair L R z.pos z.neg X

def r251CRefl (L : V → V) : Bool → V → V
  | false, X => X
  | true, X => L X

def r251CNF (L R : V → V) (x : TreeZ × Bool) (X : V) : V := r251CRot L R x.1 (r251CRefl L x.2 X)

def r251CGen (L R : V → V) : Bool → V → V
  | true, X => L X
  | false, X => R X

def r251CEval (L R : V → V) : List Bool → V → V
  | [], X => X
  | g :: w, X => r251CGen L R g (r251CEval L R w X)

def r251CGenNF : Bool → TreeZ × Bool
  | true => (𝟘, true)
  | false => (-𝟙, true)

def r251CNFOf : List Bool → TreeZ × Bool
  | [] => r251CDOne
  | g :: w => r251CDMul (r251CGenNF g) (r251CNFOf w)

def r251CWordPow (w : List Bool) : TreeN → List Bool
  | [] => []
  | _ :: n => w ++ r251CWordPow w n

def r251CReflWord : Bool → List Bool
  | false => []
  | true => [true]

def r251CWordOf (x : TreeZ × Bool) : List Bool :=
  r251CWordPow [true,false] x.1.pos ++ (r251CWordPow [false,true] x.1.neg ++ r251CReflWord x.2)

theorem r251C_iterate_congr (f g : V → V) (h : ∀ X, f X = g X) (n : TreeN) (X : V) :
    UnaryPath.iterate f n X = UnaryPath.iterate g n X := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    show f (UnaryPath.iterate f n X) = g (UnaryPath.iterate g n X)
    rw [ih, h]

theorem r251C_iterate_comm (f g : V → V) (h : ∀ X, f (g X) = g (f X)) (n : TreeN) (X : V) :
    UnaryPath.iterate f n (g X) = g (UnaryPath.iterate f n X) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    show f (UnaryPath.iterate f n (g X)) = g (f (UnaryPath.iterate f n X))
    rw [ih, h]

theorem r251C_iterate_add (f : V → V) (m n : TreeN) (X : V) :
    UnaryPath.iterate f (m+n) X = UnaryPath.iterate f m (UnaryPath.iterate f n X) := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    show f (UnaryPath.iterate f (m+n) X) = f (UnaryPath.iterate f m (UnaryPath.iterate f n X))
    rw [ih]

variable (L R : V → V) (hL : ∀ X, L (L X) = X) (hR : ∀ X, R (R X) = X)

include hL hR in
theorem r251C_TS (X : V) : r251CT L R (r251CS L R X) = X := by
  show L (R (R (L X))) = X
  rw [hR, hL]

include hL hR in
theorem r251C_ST (X : V) : r251CS L R (r251CT L R X) = X := by
  show R (L (L (R X))) = X
  rw [hL, hR]

include hL hR in
theorem r251C_T_S_comm (X : V) : r251CT L R (r251CS L R X) = r251CS L R (r251CT L R X) := by
  rw [r251C_TS L R hL hR, r251C_ST L R hL hR]

include hL hR in
theorem r251C_iter_T_S (m : TreeN) (X : V) :
    UnaryPath.iterate (r251CT L R) m (UnaryPath.iterate (r251CS L R) m X) = X := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    show r251CT L R (UnaryPath.iterate (r251CT L R) m (r251CS L R (UnaryPath.iterate (r251CS L R) m X))) = X
    rw [r251C_iterate_comm _ _ (r251C_T_S_comm L R hL hR), ih, r251C_TS L R hL hR]

include hL hR in
theorem r251C_iter_S_T (m : TreeN) (X : V) :
    UnaryPath.iterate (r251CS L R) m (UnaryPath.iterate (r251CT L R) m X) = X := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    show r251CS L R (UnaryPath.iterate (r251CS L R) m (r251CT L R (UnaryPath.iterate (r251CT L R) m X))) = X
    rw [r251C_iterate_comm _ _ (fun Y => (r251C_T_S_comm L R hL hR Y).symm), ih, r251C_ST L R hL hR]

include hL hR in
theorem r251C_iterT_iterS_comm (m n : TreeN) (X : V) :
    UnaryPath.iterate (r251CS L R) n (UnaryPath.iterate (r251CT L R) m X) =
      UnaryPath.iterate (r251CT L R) m (UnaryPath.iterate (r251CS L R) n X) :=
  r251C_iterate_comm _ _ (fun Y => (r251C_iterate_comm _ _ (r251C_T_S_comm L R hL hR) m Y).symm) n X

include hL hR in
theorem r251C_rotPair_cancel (m n : TreeN) (X : V) :
    r251CRotPair L R (TreeN.succ m) (TreeN.succ n) X = r251CRotPair L R m n X := by
  show r251CT L R (UnaryPath.iterate (r251CT L R) m (r251CS L R (UnaryPath.iterate (r251CS L R) n X))) =
    UnaryPath.iterate (r251CT L R) m (UnaryPath.iterate (r251CS L R) n X)
  rw [← r251C_iterate_comm (r251CT L R) (r251CT L R) (fun _ => rfl), r251C_TS L R hL hR]

include hL hR in
theorem r251C_rotPair_norm (m n : TreeN) (X : V) :
    r251CRotPair L R (TreeN.normPair m n).1 (TreeN.normPair m n).2 X = r251CRotPair L R m n X := by
  induction m generalizing n with
  | nil => rfl
  | cons c m ih =>
    cases n with
    | nil => rfl
    | cons d n =>
      cases c
      cases d
      exact (ih n).trans (r251C_rotPair_cancel L R hL hR m n X).symm

include hL hR in
theorem r251C_rot_mk (m n : TreeN) (X : V) : r251CRot L R (TreeZ.mkZ m n) X = r251CRotPair L R m n X :=
  r251C_rotPair_norm L R hL hR m n X

include hL hR in
theorem r251C_rotPair_comp (a b c d : TreeN) (X : V) :
    r251CRotPair L R a b (r251CRotPair L R c d X) = r251CRotPair L R (a+c) (b+d) X := by
  unfold r251CRotPair
  rw [r251C_iterT_iterS_comm L R hL hR, ← r251C_iterate_add, ← r251C_iterate_add]

include hL hR in
theorem r251C_rot_add (x y : TreeZ) (X : V) : r251CRot L R (x + y) X = r251CRot L R x (r251CRot L R y X) := by
  induction x using TreeZ.ind_mk with | h a b => ?_
  induction y using TreeZ.ind_mk with | h c d => ?_
  rw [TreeZ.add_mk, r251C_rot_mk L R hL hR, r251C_rot_mk L R hL hR, r251C_rot_mk L R hL hR,
    r251C_rotPair_comp L R hL hR]

theorem r251C_rot_zero (X : V) : r251CRot L R 𝟘 X = X := rfl

include hL hR in
theorem r251C_rot_neg_cancel (z : TreeZ) (X : V) : r251CRot L R (-z) (r251CRot L R z X) = X := by
  rw [← r251C_rot_add L R hL hR, neg_add_cancel]
  rfl

include hL hR in
theorem r251C_rot_cancel_neg (z : TreeZ) (X : V) : r251CRot L R z (r251CRot L R (-z) X) = X := by
  rw [← r251C_rot_add L R hL hR, add_neg_cancel]
  rfl

include hL in
theorem r251C_L_T (X : V) : L (r251CT L R X) = r251CS L R (L X) := by
  show L (L (R X)) = R (L (L X))
  rw [hL, hL]

theorem r251C_L_S (X : V) : L (r251CS L R X) = r251CT L R (L X) := rfl

include hL in
theorem r251C_L_iterT (m : TreeN) (X : V) :
    L (UnaryPath.iterate (r251CT L R) m X) = UnaryPath.iterate (r251CS L R) m (L X) := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    show L (r251CT L R (UnaryPath.iterate (r251CT L R) m X)) = r251CS L R (UnaryPath.iterate (r251CS L R) m (L X))
    rw [r251C_L_T L R hL, ih]

theorem r251C_L_iterS (n : TreeN) (X : V) :
    L (UnaryPath.iterate (r251CS L R) n X) = UnaryPath.iterate (r251CT L R) n (L X) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    show L (r251CS L R (UnaryPath.iterate (r251CS L R) n X)) = r251CT L R (UnaryPath.iterate (r251CT L R) n (L X))
    rw [r251C_L_S L R, ih]

include hL hR in
theorem r251C_L_rot (z : TreeZ) (X : V) : L (r251CRot L R z X) = r251CRot L R (-z) (L X) := by
  show L (UnaryPath.iterate (r251CT L R) z.pos (UnaryPath.iterate (r251CS L R) z.neg X)) =
    UnaryPath.iterate (r251CT L R) z.neg (UnaryPath.iterate (r251CS L R) z.pos (L X))
  rw [r251C_L_iterT L R hL, r251C_L_iterS L R, r251C_iterT_iterS_comm L R hL hR]

include hL hR in
theorem r251C_rot_T (z : TreeZ) (X : V) : r251CRot L R z (r251CT L R X) = r251CT L R (r251CRot L R z X) := by
  unfold r251CRot r251CRotPair
  rw [r251C_iterate_comm (r251CS L R) (r251CT L R) (fun Y => (r251C_T_S_comm L R hL hR Y).symm),
    r251C_iterate_comm (r251CT L R) (r251CT L R) (fun _ => rfl)]

theorem r251C_refl_invol (hL' : ∀ X, L (L X) = X) (e : Bool) (X : V) : r251CRefl L e (r251CRefl L e X) = X := by
  cases e
  · rfl
  · exact hL' X

include hL hR in
/-- Multiplikationsgesetz der Normalformen. -/
theorem r251C_nf_mul (x y : TreeZ × Bool) (X : V) :
    r251CNF L R (r251CDMul x y) X = r251CNF L R x (r251CNF L R y X) := by
  obtain ⟨j,e⟩ := x
  obtain ⟨k,f⟩ := y
  cases e <;> cases f
  · exact r251C_rot_add L R hL hR j k X
  · exact r251C_rot_add L R hL hR j k (L X)
  · show r251CRot L R (j + -k) (L X) = r251CRot L R j (L (r251CRot L R k X))
    rw [r251C_L_rot L R hL hR, r251C_rot_add L R hL hR]
  · show r251CRot L R (j + -k) X = r251CRot L R j (L (r251CRot L R k (L X)))
    rw [r251C_L_rot L R hL hR, hL, r251C_rot_add L R hL hR]

theorem r251C_nf_one (X : V) : r251CNF L R r251CDOne X = X := rfl

include hL in
theorem r251C_gen_nf (g : Bool) (X : V) : r251CGen L R g X = r251CNF L R (r251CGenNF g) X := by
  cases g
  · show R X = R (L (L X))
    rw [hL]
  · rfl

include hL hR in
/-- Existenz: jedes Wort in den beiden Reflexionen ist eine Normalform. -/
theorem r251C_eval_nf (w : List Bool) (X : V) : r251CEval L R w X = r251CNF L R (r251CNFOf w) X := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    show r251CGen L R g (r251CEval L R w X) = r251CNF L R (r251CDMul (r251CGenNF g) (r251CNFOf w)) X
    rw [ih, r251C_gen_nf L R hL, r251C_nf_mul L R hL hR]

theorem r251C_eval_append (w v : List Bool) (X : V) :
    r251CEval L R (w ++ v) X = r251CEval L R w (r251CEval L R v X) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    show r251CGen L R g (r251CEval L R (w ++ v) X) = r251CGen L R g (r251CEval L R w (r251CEval L R v X))
    rw [ih]

theorem r251C_eval_pow (w : List Bool) (n : TreeN) (X : V) :
    r251CEval L R (r251CWordPow w n) X = UnaryPath.iterate (r251CEval L R w) n X := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    show r251CEval L R (w ++ r251CWordPow w n) X = r251CEval L R w (UnaryPath.iterate (r251CEval L R w) n X)
    rw [r251C_eval_append, ih]

/-- Jede Normalform ist ein Wort in den beiden Reflexionen. -/
theorem r251C_eval_wordOf (x : TreeZ × Bool) (X : V) : r251CEval L R (r251CWordOf x) X = r251CNF L R x X := by
  obtain ⟨z,e⟩ := x
  unfold r251CWordOf
  rw [r251C_eval_append, r251C_eval_append, r251C_eval_pow, r251C_eval_pow]
  show UnaryPath.iterate (r251CEval L R [true,false]) z.pos
      (UnaryPath.iterate (r251CEval L R [false,true]) z.neg (r251CEval L R (r251CReflWord e) X)) =
    UnaryPath.iterate (r251CT L R) z.pos (UnaryPath.iterate (r251CS L R) z.neg (r251CRefl L e X))
  have hr : r251CEval L R (r251CReflWord e) X = r251CRefl L e X := by
    cases e <;> rfl
  rw [hr, r251C_iterate_congr (r251CEval L R [false,true]) (r251CS L R) (fun _ => rfl),
    r251C_iterate_congr (r251CEval L R [true,false]) (r251CT L R) (fun _ => rfl)]

include hL hR in
/-- Inverse im Wortmonoid: das gespiegelte Wort. -/
theorem r251C_eval_reverse (w : List Bool) (X : V) : r251CEval L R w.reverse (r251CEval L R w X) = X := by
  induction w generalizing X with
  | nil => rfl
  | cons g w ih =>
    rw [List.reverse_cons, r251C_eval_append]
    show r251CEval L R w.reverse (r251CGen L R g (r251CGen L R g (r251CEval L R w X))) = X
    have hg : r251CGen L R g (r251CGen L R g (r251CEval L R w X)) = r251CEval L R w X := by
      cases g
      · exact hR _
      · exact hL _
    rw [hg, ih]

/-! ## Trennung von Rotationen und Reflexionen -/

include hL hR in
theorem r251C_reflection_rotation_square (z : TreeZ) (h : ∀ X, L X = r251CRot L R z X) (X : V) :
    r251CT L R (r251CT L R X) = X := by
  have hc : ∀ Y, r251CS L R (L Y) = r251CT L R (L Y) := by
    intro Y
    rw [← r251C_L_T L R hL, h, h, r251C_rot_T L R hL hR]
  have hs : r251CS L R X = r251CT L R X := by
    have := hc (L X)
    rw [hL] at this
    exact this
  rw [← hs, r251C_TS L R hL hR]

include hL hR in
theorem r251C_rot_trivial_cases (z : TreeZ) (h : ∀ X, r251CRot L R z X = X) :
    z = 𝟘 ∨ ∃ n : TreeN, ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ n) X = X := by
  obtain ⟨pos,neg,hn⟩ := z
  cases pos with
  | cons c n =>
    cases neg with
    | cons d m => cases hn with | inl h' => cases h' | inr h' => cases h'
    | nil =>
      cases c
      exact Or.inr ⟨n,fun X => h X⟩
  | nil =>
    cases neg with
    | nil => exact Or.inl (TreeZ.ext rfl rfl)
    | cons d m =>
      cases d
      apply Or.inr
      refine ⟨m,fun X => ?_⟩
      have hx : UnaryPath.iterate (r251CS L R) (TreeN.succ m) X = X := h X
      calc UnaryPath.iterate (r251CT L R) (TreeN.succ m) X
          = UnaryPath.iterate (r251CT L R) (TreeN.succ m) (UnaryPath.iterate (r251CS L R) (TreeN.succ m) X) := by
            rw [hx]
        _ = X := r251C_iter_T_S L R hL hR _ X

theorem r251C_treeZ_eq_of_sub (j k : TreeZ) (h : j + -k = 𝟘) : j = k := by
  calc j = j + (-k + k) := by rw [neg_add_cancel, add_zero]
    _ = (j + -k) + k := by rw [add_assoc]
    _ = k := by rw [h, zero_add]

include hL hR in
theorem r251C_rot_eq_shift (j k : TreeZ) (h : ∀ X, r251CRot L R j X = r251CRot L R k X) (X : V) :
    r251CRot L R (j + -k) X = X := by
  rw [r251C_rot_add L R hL hR, h, r251C_rot_cancel_neg L R hL hR]

include hL hR in
theorem r251C_nf_parity (x y : TreeZ × Bool) (h : ∀ X, r251CNF L R x X = r251CNF L R y X)
    (hne : x.2 ≠ y.2) (X : V) : r251CT L R (r251CT L R X) = X := by
  obtain ⟨j,e⟩ := x
  obtain ⟨k,f⟩ := y
  cases e <;> cases f
  · exact (hne rfl).elim
  · apply r251C_reflection_rotation_square L R hL hR (-k + j)
    intro Y
    have hy : r251CRot L R j Y = r251CRot L R k (L Y) := h Y
    rw [r251C_rot_add L R hL hR, hy, r251C_rot_neg_cancel L R hL hR]
  · apply r251C_reflection_rotation_square L R hL hR (-j + k)
    intro Y
    have hy : r251CRot L R j (L Y) = r251CRot L R k Y := h Y
    rw [r251C_rot_add L R hL hR, ← hy, r251C_rot_neg_cancel L R hL hR]
  · exact (hne rfl).elim

include hL in
theorem r251C_nf_same_parity (j k : TreeZ) (e : Bool) (h : ∀ X, r251CNF L R (j,e) X = r251CNF L R (k,e) X)
    (X : V) : r251CRot L R j X = r251CRot L R k X := by
  have := h (r251CRefl L e X)
  unfold r251CNF at this
  rw [r251C_refl_invol L hL] at this
  exact this

include hL hR in
/-- Eindeutigkeit der Normalformen ohne positive Periode: unendliche Diedergruppe. -/
theorem r251C_nf_injective (hA : ∀ n : TreeN, ¬ ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ n) X = X)
    (x y : TreeZ × Bool) (h : ∀ X, r251CNF L R x X = r251CNF L R y X) : x = y := by
  obtain ⟨j,e⟩ := x
  obtain ⟨k,f⟩ := y
  cases Bool.decEq e f with
  | isFalse hne => exact (hA TreeN.one (r251C_nf_parity L R hL hR (j,e) (k,f) h hne)).elim
  | isTrue he =>
    subst he
    have hr := r251C_nf_same_parity L R hL j k e h
    cases r251C_rot_trivial_cases L R hL hR (j + -k) (r251C_rot_eq_shift L R hL hR j k hr) with
    | inl h0 => rw [r251C_treeZ_eq_of_sub j k h0]
    | inr hp =>
      obtain ⟨n,hn⟩ := hp
      exact (hA n hn).elim

end R251CGeneric

/-! ## Endliche Periode `Q+1`: Restklassenreduktion und exakte Normalformen -/

def r251CStep (Q i : TreeN) : TreeN := if i = Q then TreeN.zero else TreeN.succ i

def r251CRedN (Q : TreeN) : TreeN → TreeN
  | [] => []
  | _ :: n => r251CStep Q (r251CRedN Q n)

def r251CNegN (Q : TreeN) : TreeN → TreeN
  | [] => []
  | _ :: n => Q + r251CNegN Q n

/-- Reduktion eines Rotationsexponenten auf den Repräsentanten in `[0,Q]`. -/
def r251CRed (Q : TreeN) (z : TreeZ) : TreeN := r251CRedN Q (z.pos + r251CNegN Q z.neg)

theorem r251C_step_lt (Q i : TreeN) (h : TreeN.PathLT i (TreeN.succ Q)) :
    TreeN.PathLT (r251CStep Q i) (TreeN.succ Q) := by
  unfold r251CStep
  cases TreeN.decEq i Q with
  | isTrue hi =>
    rw [ite_eq_left hi]
    exact TreeN.zero_lt_succ Q
  | isFalse hi =>
    rw [ite_eq_right hi]
    cases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h) with
    | inl he => exact (hi he).elim
    | inr hl => exact TreeN.PathLT.succ_lt _ _ hl

theorem r251C_redN_lt (Q n : TreeN) : TreeN.PathLT (r251CRedN Q n) (TreeN.succ Q) := by
  induction n with
  | nil => exact TreeN.zero_lt_succ Q
  | cons c n ih => exact r251C_step_lt Q _ ih

theorem r251C_red_lt (Q : TreeN) (z : TreeZ) : TreeN.PathLT (r251CRed Q z) (TreeN.succ Q) :=
  r251C_redN_lt Q _

theorem r251C_step_of_lt (Q i : TreeN) (h : TreeN.PathLT i Q) : r251CStep Q i = TreeN.succ i := by
  unfold r251CStep
  rw [ite_eq_right (TreeN.ne_of_lt h)]

theorem r251C_redN_of_lt (Q n : TreeN) (h : TreeN.PathLT n (TreeN.succ Q)) : r251CRedN Q n = n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    have hn : TreeN.PathLT n Q := TreeN.lt_of_succ_le (TreeN.le_of_lt_succ h)
    show r251CStep Q (r251CRedN Q n) = TreeN.succ n
    rw [ih (TreeN.lt_trans hn (TreeN.lt_succ_self Q)), r251C_step_of_lt Q n hn]

/-- Auf den Repräsentanten ist die Reduktion die Identität. -/
theorem r251C_red_ofN_lt (Q i : TreeN) (h : TreeN.PathLT i (TreeN.succ Q)) : r251CRed Q (TreeZ.ofN i) = i := by
  have hp : (TreeZ.ofN i).pos = i := by cases i <;> rfl
  have hn : (TreeZ.ofN i).neg = TreeN.zero := by cases i <;> rfl
  unfold r251CRed
  rw [hp, hn]
  show r251CRedN Q (i + TreeN.zero) = i
  rw [TreeN.add_zero, r251C_redN_of_lt Q i h]

def r251CFinMul (Q : TreeN) (x y : Child (TreeN.succ Q) × Bool) : Child (TreeN.succ Q) × Bool :=
  (⟨r251CRed Q (TreeZ.ofN x.1.idx + r251CSgn x.2 (TreeZ.ofN y.1.idx)),r251C_red_lt Q _⟩, r251CXor x.2 y.2)

def r251CFinOne (Q : TreeN) : Child (TreeN.succ Q) × Bool := (⟨TreeN.zero,TreeN.zero_lt_succ Q⟩, false)

def r251CFinInv (Q : TreeN) (x : Child (TreeN.succ Q) × Bool) : Child (TreeN.succ Q) × Bool :=
  (⟨r251CRed Q (r251CSgn (!x.2) (TreeZ.ofN x.1.idx)),r251C_red_lt Q _⟩, x.2)

section R251CPeriodic

variable {V : Type} (L R : V → V) (hL : ∀ X, L (L X) = X) (hR : ∀ X, R (R X) = X)

def r251CFinNF (Q : TreeN) (x : Child (TreeN.succ Q) × Bool) (X : V) : V :=
  r251CNF L R (TreeZ.ofN x.1.idx, x.2) X

theorem r251C_rot_ofN (r : TreeN) (X : V) : r251CRot L R (TreeZ.ofN r) X = UnaryPath.iterate (r251CT L R) r X := by
  cases r <;> rfl

theorem r251C_step_iter (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (i : TreeN) (X : V) :
    UnaryPath.iterate (r251CT L R) (r251CStep Q i) X = r251CT L R (UnaryPath.iterate (r251CT L R) i X) := by
  unfold r251CStep
  cases TreeN.decEq i Q with
  | isTrue hi =>
    subst hi
    rw [ite_eq_left rfl]
    exact (hP X).symm
  | isFalse hi =>
    rw [ite_eq_right hi]
    rfl

theorem r251C_redN_iter (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (n : TreeN) (X : V) :
    UnaryPath.iterate (r251CT L R) (r251CRedN Q n) X = UnaryPath.iterate (r251CT L R) n X := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    show UnaryPath.iterate (r251CT L R) (r251CStep Q (r251CRedN Q n)) X =
      r251CT L R (UnaryPath.iterate (r251CT L R) n X)
    rw [r251C_step_iter L R Q hP, ih]

include hL hR in
theorem r251C_S_eq_pow (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X) (X : V) :
    r251CS L R X = UnaryPath.iterate (r251CT L R) Q X :=
  calc r251CS L R X = r251CS L R (UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X) := by rw [hP]
    _ = UnaryPath.iterate (r251CT L R) Q X := r251C_ST L R hL hR _

include hL hR in
theorem r251C_negN_iter (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (n : TreeN) (X : V) :
    UnaryPath.iterate (r251CS L R) n X = UnaryPath.iterate (r251CT L R) (r251CNegN Q n) X := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    show r251CS L R (UnaryPath.iterate (r251CS L R) n X) =
      UnaryPath.iterate (r251CT L R) (Q + r251CNegN Q n) X
    rw [ih, r251C_S_eq_pow L R hL hR Q hP, r251C_iterate_add]

include hL hR in
/-- Unter `T^{Q+1} = I` ist jede Rotation die reduzierte Potenz. -/
theorem r251C_rot_red (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (z : TreeZ) (X : V) : r251CRot L R z X = UnaryPath.iterate (r251CT L R) (r251CRed Q z) X := by
  show UnaryPath.iterate (r251CT L R) z.pos (UnaryPath.iterate (r251CS L R) z.neg X) =
    UnaryPath.iterate (r251CT L R) (r251CRedN Q (z.pos + r251CNegN Q z.neg)) X
  rw [r251C_redN_iter L R Q hP, r251C_iterate_add, r251C_negN_iter L R hL hR Q hP]

include hL hR in
theorem r251C_nf_red (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (z : TreeZ) (e : Bool) (X : V) : r251CNF L R (TreeZ.ofN (r251CRed Q z), e) X = r251CNF L R (z,e) X := by
  show r251CRot L R (TreeZ.ofN (r251CRed Q z)) (r251CRefl L e X) = r251CRot L R z (r251CRefl L e X)
  rw [r251C_rot_ofN, r251C_rot_red L R hL hR Q hP]

include hL hR in
theorem r251C_pow_lt_no_collision (Q : TreeN)
    (hN : ∀ n, TreeN.PathLT n Q → ¬ ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ n) X = X)
    (i k : TreeN) (hl : TreeN.PathLT i k) (hk : TreeN.PathLT k (TreeN.succ Q))
    (h : ∀ X, UnaryPath.iterate (r251CT L R) i X = UnaryPath.iterate (r251CT L R) k X) : False := by
  obtain ⟨d,hd⟩ := TreeN.exists_of_lt hl
  have hper : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ d) X = X := by
    intro X
    calc UnaryPath.iterate (r251CT L R) (TreeN.succ d) X
        = UnaryPath.iterate (r251CS L R) i (UnaryPath.iterate (r251CT L R) i
            (UnaryPath.iterate (r251CT L R) (TreeN.succ d) X)) := (r251C_iter_S_T L R hL hR i _).symm
      _ = UnaryPath.iterate (r251CS L R) i (UnaryPath.iterate (r251CT L R) k X) := by
            rw [hd, r251C_iterate_add]
      _ = UnaryPath.iterate (r251CS L R) i (UnaryPath.iterate (r251CT L R) i X) := by rw [h X]
      _ = X := r251C_iter_S_T L R hL hR i X
  have h1 : TreeN.PathLE (TreeN.succ d) k := by
    rw [hd, CSR.add_comm]
    exact TreeN.le_add _ _
  exact hN d (TreeN.lt_of_succ_le (TreeN.le_of_lt_succ (TreeN.lt_of_le_of_lt h1 hk))) hper

include hL hR in
/-- Exakte Periode: verschiedene Exponenten in `[0,Q]` liefern verschiedene Rotationen. -/
theorem r251C_pow_injective (Q : TreeN)
    (hN : ∀ n, TreeN.PathLT n Q → ¬ ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ n) X = X)
    (i k : TreeN) (hi : TreeN.PathLT i (TreeN.succ Q)) (hk : TreeN.PathLT k (TreeN.succ Q))
    (h : ∀ X, UnaryPath.iterate (r251CT L R) i X = UnaryPath.iterate (r251CT L R) k X) : i = k := by
  rcases TreeN.lt_or_eq_or_gt i k with hl|he|hg
  · exact (r251C_pow_lt_no_collision L R hL hR Q hN i k hl hk h).elim
  · exact he
  · exact (r251C_pow_lt_no_collision L R hL hR Q hN k i hg hi (fun X => (h X).symm)).elim

include hL hR in
/-- Kern der Normalformdarstellung bei exakter Periode `Q+1` mit `Q ≥ 2`. -/
theorem r251C_periodic_kernel (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (hN : ∀ n, TreeN.PathLT n Q → ¬ ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ n) X = X)
    (h2 : TreeN.PathLT TreeN.one Q) (x y : TreeZ × Bool) :
    (∀ X, r251CNF L R x X = r251CNF L R y X) ↔ x.2 = y.2 ∧ r251CRed Q x.1 = r251CRed Q y.1 := by
  obtain ⟨j,e⟩ := x
  obtain ⟨k,f⟩ := y
  constructor
  · intro h
    cases Bool.decEq e f with
    | isFalse hne => exact (hN TreeN.one h2 (r251C_nf_parity L R hL hR (j,e) (k,f) h hne)).elim
    | isTrue he =>
      subst he
      refine ⟨rfl,?_⟩
      apply r251C_pow_injective L R hL hR Q hN _ _ (r251C_red_lt Q j) (r251C_red_lt Q k)
      intro X
      rw [← r251C_rot_red L R hL hR Q hP, ← r251C_rot_red L R hL hR Q hP]
      exact r251C_nf_same_parity L R hL j k e h X
  · rintro ⟨he,hr⟩ X
    change e = f at he
    subst he
    rw [← r251C_nf_red L R hL hR Q hP j e, ← r251C_nf_red L R hL hR Q hP k e]
    change r251CNF L R (TreeZ.ofN (r251CRed Q j), e) X = r251CNF L R (TreeZ.ofN (r251CRed Q k), e) X
    rw [hr]

include hL hR in
/-- Multiplikationstafel der endlichen Normalformen. -/
theorem r251C_fin_mul (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (x y : Child (TreeN.succ Q) × Bool) (X : V) :
    r251CFinNF L R Q (r251CFinMul Q x y) X = r251CFinNF L R Q x (r251CFinNF L R Q y X) := by
  unfold r251CFinNF r251CFinMul
  rw [r251C_nf_red L R hL hR Q hP, ← r251C_nf_mul L R hL hR]
  rfl

theorem r251C_fin_one (Q : TreeN) (X : V) : r251CFinNF L R Q (r251CFinOne Q) X = X := rfl

include hL hR in
theorem r251C_fin_inv (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (x : Child (TreeN.succ Q) × Bool) (X : V) :
    r251CFinNF L R Q (r251CFinInv Q x) (r251CFinNF L R Q x X) = X := by
  unfold r251CFinNF r251CFinInv
  rw [r251C_nf_red L R hL hR Q hP, ← r251C_nf_mul L R hL hR]
  show r251CNF L R (r251CDMul (r251CDInv (TreeZ.ofN x.1.idx, x.2)) (TreeZ.ofN x.1.idx, x.2)) X = X
  rw [r251C_dmul_inv_left]
  rfl

include hL hR in
/-- Eindeutigkeit der endlichen Normalformen bei exakter Periode `Q+1`, `Q ≥ 2`. -/
theorem r251C_fin_injective (Q : TreeN)
    (hN : ∀ n, TreeN.PathLT n Q → ¬ ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ n) X = X)
    (h2 : TreeN.PathLT TreeN.one Q) (x y : Child (TreeN.succ Q) × Bool)
    (h : ∀ X, r251CFinNF L R Q x X = r251CFinNF L R Q y X) : x = y := by
  obtain ⟨i,e⟩ := x
  obtain ⟨k,f⟩ := y
  cases Bool.decEq e f with
  | isFalse hne =>
    exact (hN TreeN.one h2 (r251C_nf_parity L R hL hR (TreeZ.ofN i.idx,e) (TreeZ.ofN k.idx,f) h hne)).elim
  | isTrue he =>
    subst he
    have hik : i.idx = k.idx := by
      apply r251C_pow_injective L R hL hR Q hN _ _ i.lt k.lt
      intro X
      rw [← r251C_rot_ofN L R, ← r251C_rot_ofN L R]
      exact r251C_nf_same_parity L R hL _ _ e h X
    rw [Child.ext hik]

include hL hR in
/-- Jedes Wort ist eine endliche Normalform (Periode `Q+1`). -/
theorem r251C_fin_generated (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (w : List Bool) : ∃ x : Child (TreeN.succ Q) × Bool, ∀ X, r251CEval L R w X = r251CFinNF L R Q x X :=
  ⟨(⟨r251CRed Q (r251CNFOf w).1,r251C_red_lt Q _⟩,(r251CNFOf w).2),fun X => by
    unfold r251CFinNF
    rw [r251C_nf_red L R hL hR Q hP, r251C_eval_nf L R hL hR]⟩

theorem r251C_fin_word (Q : TreeN) (x : Child (TreeN.succ Q) × Bool) (X : V) :
    r251CEval L R (r251CWordOf (TreeZ.ofN x.1.idx, x.2)) X = r251CFinNF L R Q x X :=
  r251C_eval_wordOf L R _ X

end R251CPeriodic

end LocalStar.Rootless
