module

public import LocalStar.GlobalWordAction

@[expose] public section

/-!
# Task 25 — P2/P3. Backward word operations and the forward/backward relations

Carrier: the existing finitely supported potentials `Energy.FinPot b` on `Word (Child b)`, the
existing operator carrier `GEnd b`, the existing forward shifts `shiftWord u` and the existing
prefix test `stripPre`.  Nothing else is introduced: no infinite sum, no adjoint, no norm.

Words store the newest generator at the head; the forward shift is the push-forward along
`w ↦ appL u w`.  The **backward word operation** is the pull-back along the same map:

`(R_u f)(y) = f(appL u y)`.

It is finitely supported because its support witness is the explicitly computed list of
`u`-stripped support addresses (`stripList`).

* `backWord u : GEnd b`, `backGen c = backWord [c]`;
* point action: `R_u δ_{appL u w} = δ_w` (`backWord_point_appL`), `R_u δ_x = 0` if `x` does not
  begin with `u` (`backWord_point_none`); generator forms `backGen_point_self`,
  `backGen_point_ne`, `backGen_point_root`;
* composition: `R_[] = Id` (`backWord_nil`), **`R_{appL u v} = R_v ∘ R_u`** (`backWord_appL`, the
  order is reversed with respect to the forward law `S_{appL u v} = S_u ∘ S_v`);
* forward/backward relations: `R_u ∘ S_u = Id` (`back_shift`), `R_c ∘ S_d = 0` for `c ≠ d`
  (`back_shift_gen_ne`), and the complete polycyclic composition law for arbitrary words
  (`back_shift_ext`, `back_shift_ret`, `back_shift_incomp`);
* prefix projections `Π_u = S_u ∘ R_u` (`prefProj`): idempotent, action on point potentials,
  support restriction, fixing exactly the potentials supported on `u`-prefixed addresses,
  orthogonality for incomparable words (in particular distinct children), compatibility with the
  shifts;
* entrywise transpose: `R_u(x, w) = S_u(w, x)` (`backWord_ent_transpose`), a purely finite matrix
  statement, not a Hilbert-space adjoint.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace GlobalOp

open Energy FTree GEnd

variable {b : TreeN}

/-! ## The stripped support list -/

/-- Prepend an optional element. -/
def optCons {α : Type} : Option α → List α → List α
  | some y, l => y :: l
  | none, l => l

/-- The addresses `y` with `appL u y` in the list (explicit structural recursion). -/
def stripList (u : Word (Child b)) : List (Word (Child b)) → List (Word (Child b))
  | [] => []
  | x :: l => optCons (stripPre u x) (stripList u l)

theorem inL_stripList (u y : Word (Child b)) : (l : List (Word (Child b))) →
    InL (appL u y) l → InL y (stripList u l)
  | [], h => h.elim
  | x :: l, h => by
    show InL y (optCons (stripPre u x) (stripList u l))
    cases h with
    | inl e =>
      rw [← e, stripPre_appL]
      exact Or.inl rfl
    | inr h =>
      have ih := inL_stripList u y l h
      cases stripPre u x with
      | none => exact ih
      | some z => exact Or.inr ih

/-! ## The backward word operations -/

/-- Pull-back of a potential along `y ↦ appL u y`, with the stripped support witness. -/
def backPot (u : Word (Child b)) (f : FinPot b) : FinPot b where
  fn := fun y => f.fn (appL u y)
  supp := stripList u f.supp
  vanish := fun y hy => f.vanish _ (fun h => hy (inL_stripList u y f.supp h))

/-- **The global backward word operation** `R_u` on `F₀(b)`. -/
def backWord (u : Word (Child b)) : GEnd b where
  app := backPot u
  congr := fun _ _ h _ => h _
  map_add := fun _ _ _ => rfl
  map_smul := fun _ _ _ => rfl

/-- **The backward generator** `R_c = R_[c]`. -/
def backGen (c : Child b) : GEnd b := backWord [c]

theorem backWord_fn (u : Word (Child b)) (f : FinPot b) (y : Word (Child b)) :
    ((backWord u).app f).fn y = f.fn (appL u y) := rfl

theorem backGen_fn (c : Child b) (f : FinPot b) (y : Word (Child b)) :
    ((backGen c).app f).fn y = f.fn (c :: y) := rfl

/-- `R_u δ_{appL u w} = δ_w`. -/
theorem backWord_point_appL (u w : Word (Child b)) :
    FinPot.Eqv ((backWord u).app (pointPot (appL u w))) (pointPot w) := fun y => by
  show pt (appL u w) (appL u y) = pt w y
  match decEq y w with
  | isTrue h => rw [h, pt_self, pt_self]
  | isFalse h => rw [pt_ne h, pt_ne (fun h' => h (WordAlg.appL_left_cancel h'))]

/-- `R_u δ_x = 0` when `x` does not begin with `u`. -/
theorem backWord_point_none {u x : Word (Child b)} (h : stripPre u x = none) :
    FinPot.Eqv ((backWord u).app (pointPot x)) FinPot.zero := fun y => by
  show pt x (appL u y) = 𝟘
  exact pt_ne (fun e => by rw [← e, stripPre_appL] at h; exact nomatch h)

/-- Generator form: `R_c δ_{c :: w} = δ_w`. -/
theorem backGen_point_self (c : Child b) (w : Word (Child b)) :
    FinPot.Eqv ((backGen c).app (pointPot (c :: w))) (pointPot w) :=
  backWord_point_appL [c] w

/-- Generator form: `R_c δ_{d :: w} = 0` for `c ≠ d`. -/
theorem backGen_point_ne {c d : Child b} (h : c ≠ d) (w : Word (Child b)) :
    FinPot.Eqv ((backGen c).app (pointPot (d :: w))) FinPot.zero :=
  backWord_point_none (by
    show (if c = d then stripPre [] w else none) = none
    rw [ite_eq_right h])

/-- Generator form: `R_c δ_[] = 0`. -/
theorem backGen_point_root (c : Child b) :
    FinPot.Eqv ((backGen c).app (pointPot [])) FinPot.zero :=
  backWord_point_none rfl

/-! ## Composition of backward operations -/

/-- `R_[] = Id`. -/
theorem backWord_nil : Eqv (backWord ([] : Word (Child b))) id := fun _ _ => rfl

/-- **`R_{appL u v} = R_v ∘ R_u`** (reversed order relative to `S_{appL u v} = S_u ∘ S_v`). -/
theorem backWord_appL (u v : Word (Child b)) :
    Eqv (backWord (appL u v)) (comp (backWord v) (backWord u)) := fun f y => by
  show f.fn (appL (appL u v) y) = f.fn (appL u (appL v y))
  rw [appL_assoc]

theorem backWord_cons (c : Child b) (u : Word (Child b)) :
    Eqv (backWord (c :: u)) (comp (backWord u) (backGen c)) := backWord_appL [c] u

/-! ## Forward/backward relations -/

/-- **`R_u ∘ S_u = Id`** for every word `u`. -/
theorem back_shift (u : Word (Child b)) : Eqv (comp (backWord u) (shiftWord u)) id := fun f y =>
  shiftFn_appL u f.fn y

/-- Generator form `R_c ∘ S_c = Id`. -/
theorem back_shift_gen_self (c : Child b) : Eqv (comp (backGen c) (shiftGen c)) id := back_shift [c]

/-- **`R_c ∘ S_d = 0`** for distinct generators. -/
theorem back_shift_gen_ne {c d : Child b} (h : c ≠ d) : Eqv (comp (backGen c) (shiftGen d)) zero :=
  fun f y => by
    show shiftFn [d] f.fn (c :: y) = 𝟘
    exact shiftFn_none f.fn (by
      show (if d = c then stripPre [] y else none) = none
      rw [ite_eq_right (fun e => h e.symm)])

/-- Polycyclic law, first case: `R_v ∘ S_{appL v x'} = S_{x'}`. -/
theorem back_shift_ext (v x' : Word (Child b)) :
    Eqv (comp (backWord v) (shiftWord (appL v x'))) (shiftWord x') := fun f y => by
  show shiftFn (appL v x') f.fn (appL v y) = shiftFn x' f.fn y
  unfold shiftFn
  rw [stripPre_appL_bind, stripPre_appL]
  rfl

/-- Polycyclic law, second case: `R_{appL x v'} ∘ S_x = R_{v'}`. -/
theorem back_shift_ret (x v' : Word (Child b)) :
    Eqv (comp (backWord (appL x v')) (shiftWord x)) (backWord v') := fun f y => by
  show shiftFn x f.fn (appL (appL x v') y) = f.fn (appL v' y)
  rw [appL_assoc, shiftFn_appL]

/-- Polycyclic law, third case: for prefix-incomparable words, `R_v ∘ S_x = 0`. -/
theorem back_shift_incomp {v x : Word (Child b)} (h : ∀ y z : Word (Child b), appL v y ≠ appL x z) :
    Eqv (comp (backWord v) (shiftWord x)) zero := fun f y => by
  show shiftFn x f.fn (appL v y) = 𝟘
  cases e : stripPre x (appL v y) with
  | none => exact shiftFn_none f.fn e
  | some z => exact absurd (eq_of_stripPre x _ z e) (h y z)

/-- Distinct generators give prefix-incomparable one-letter words. -/
theorem gen_incomp {c d : Child b} (h : c ≠ d) :
    ∀ y z : Word (Child b), appL [c] y ≠ appL [d] z := fun _ _ e => by
  injection e with h1 _
  exact h h1

/-! ## Prefix projections `Π_u = S_u ∘ R_u` -/

/-- The prefix projection `Π_u = S_u ∘ R_u`. -/
def prefProj (u : Word (Child b)) : GEnd b := comp (shiftWord u) (backWord u)

theorem prefProj_appL (u y : Word (Child b)) (f : FinPot b) :
    ((prefProj u).app f).fn (appL u y) = f.fn (appL u y) :=
  shiftFn_appL u _ y

theorem prefProj_none {u x : Word (Child b)} (h : stripPre u x = none) (f : FinPot b) :
    ((prefProj u).app f).fn x = 𝟘 :=
  shiftFn_none _ h

/-- **Support restriction**: a nonzero value of `Π_u f` sits at a `u`-prefixed address. -/
theorem prefProj_supported (u x : Word (Child b)) (f : FinPot b)
    (h : ((prefProj u).app f).fn x ≠ 𝟘) : ∃ y, x = appL u y := by
  cases e : stripPre u x with
  | none => exact absurd (prefProj_none e f) h
  | some y => exact ⟨y, eq_of_stripPre u x y e⟩

/-- `Π_u` fixes exactly the potentials supported on `u`-prefixed addresses. -/
theorem prefProj_fix (u : Word (Child b)) (f : FinPot b) :
    FinPot.Eqv ((prefProj u).app f) f ↔ ∀ x, stripPre u x = none → f.fn x = 𝟘 := by
  refine ⟨fun h x hx => (h x).symm.trans (prefProj_none hx f), fun h x => ?_⟩
  cases e : stripPre u x with
  | none => rw [prefProj_none e f, h x e]
  | some y => rw [eq_of_stripPre u x y e]; exact prefProj_appL u y f

/-- **Idempotence** `Π_u ∘ Π_u = Π_u`. -/
theorem prefProj_idem (u : Word (Child b)) : Eqv (comp (prefProj u) (prefProj u)) (prefProj u) :=
  fun f x => comp_congr (Eqv.refl (shiftWord u)) (comp_congr (back_shift u) (Eqv.refl (backWord u))) f x

/-- `Π_u δ_{appL u w} = δ_{appL u w}`. -/
theorem prefProj_point_appL (u w : Word (Child b)) :
    FinPot.Eqv ((prefProj u).app (pointPot (appL u w))) (pointPot (appL u w)) :=
  FinPot.Eqv.trans ((shiftWord u).congr _ _ (backWord_point_appL u w)) (shiftWord_point u w)

/-- `Π_u δ_x = 0` when `x` does not begin with `u`. -/
theorem prefProj_point_none {u x : Word (Child b)} (h : stripPre u x = none) :
    FinPot.Eqv ((prefProj u).app (pointPot x)) FinPot.zero := fun y =>
  ((shiftWord u).congr _ _ (backWord_point_none h) y).trans ((shiftWord u).map_zero y)

/-- **Orthogonality** for prefix-incomparable words: `Π_u ∘ Π_v = 0`. -/
theorem prefProj_orth {u v : Word (Child b)} (h : ∀ y z : Word (Child b), appL u y ≠ appL v z) :
    Eqv (comp (prefProj u) (prefProj v)) zero := fun f x =>
  ((comp_congr (Eqv.refl (shiftWord u)) (comp_congr (back_shift_incomp h) (Eqv.refl (backWord v)))) f x).trans
    ((shiftWord u).map_zero x)

/-- **Orthogonality for distinct children**: `Π_c ∘ Π_d = 0` for `c ≠ d`. -/
theorem prefProj_gen_orth {c d : Child b} (h : c ≠ d) :
    Eqv (comp (prefProj [c]) (prefProj [d])) zero := prefProj_orth (gen_incomp h)

/-- Compatibility with the forward shift: `Π_u ∘ S_u = S_u`. -/
theorem prefProj_shift (u : Word (Child b)) : Eqv (comp (prefProj u) (shiftWord u)) (shiftWord u) :=
  fun f x => comp_congr (Eqv.refl (shiftWord u)) (back_shift u) f x

/-- Compatibility with the backward operation: `R_u ∘ Π_u = R_u`. -/
theorem back_prefProj (u : Word (Child b)) : Eqv (comp (backWord u) (prefProj u)) (backWord u) :=
  fun f x => comp_congr (back_shift u) (Eqv.refl (backWord u)) f x

/-- `Π_d ∘ S_c = 0` for distinct children. -/
theorem prefProj_shift_ne {c d : Child b} (h : c ≠ d) :
    Eqv (comp (prefProj [d]) (shiftGen c)) zero := fun f x =>
  ((comp_congr (Eqv.refl (shiftWord [d])) (back_shift_gen_ne (fun e => h e.symm))) f x).trans
    ((shiftWord [d]).map_zero x)

/-- **Entrywise transpose**: `R_u(x, w) = S_u(w, x)` (a finite matrix identity on point
potentials; no inner product, norm or completion is used). -/
theorem backWord_ent_transpose (u x w : Word (Child b)) :
    ent (backWord u) x w = ent (shiftWord u) w x := by
  show pt w (appL u x) = ((shiftWord u).app (pointPot x)).fn w
  rw [shiftWord_point u x w]
  exact pt_comm _ _

end GlobalOp

end LocalStar
end
