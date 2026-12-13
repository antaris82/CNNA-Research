module

public import LocalStar.WiredBase

@[expose] public section

/-!
# The finite wired depth-`n` network on the addressed `b`-ary word tree

**Carrier.**  Vertices are the Foundation words `Word (Child b)` (most recent step at the head;
the children of `w` are the words `c :: w`).  The wired depth-`n` network has

* *interior* vertices: the words `w` with `depth w < n` (each keeps its own address);
* one abstract *counterelectrode* `Node.counter`, to which **all** depth-`n` words are shorted;
* exactly the primitive parent–child unit edges `Word.edgeTo w c` with `depth w < n` (`WEdge`).

`Node b n` is the quotient vertex type; `wire n : Word (Child b) → Node b n` is the terminal
identification (a depth-`n` word is sent to `Node.counter`; distinct words are *not* identified as
addresses — `Node.vert` is injective in the word, and `wire` only identifies the shorted level).

**Experiment.**  Every edge has conductance `1 : QStar`.  The current from `w` to a neighbour `u`
is `U w - U u`.  `netOut U w` is the total current leaving the vertex `w` along its incident
network edges: the `b` outward edges and, for nonroot `w = e :: p`, the incoming edge from `p`.
A **unit (or `J`-) current experiment** (`IsExperiment n J U`) is a potential `U` that is grounded
(`U = 0`) on the shorted level (the counterelectrode), and satisfies Kirchhoff's current law at
every interior vertex, with current `J` injected at the root (and hence extracted at the
counterelectrode).  `NodeExperiment` is the same experiment stated for potentials on the quotient
vertex type `Node b n`; `nodeExp_iff` shows the two formulations agree.

**Results.**  For `b ≥ 1` (`PathLT zero b`):

* `wiredPot_exp` — an explicit solution of the unit experiment exists;
* `exp_root`/`exp_unique` — every `J`-experiment has root potential `J * R_n`, and two
  `J`-experiments agree on every word of depth `≤ n` (grounded uniqueness);
* `wiredR b n := wiredPot b n root` — the measured two-terminal resistance (root potential at unit
  current with the counterelectrode grounded); `wiredR_measured` — it is the root potential of
  *every* unit experiment;
* `branch_exp` — **recursive branch reduction**: the branch below a root child `c` of a depth-
  `(n+1)` experiment is (via the address map `w ↦ w ++ [c]`) a depth-`n` experiment carrying
  current `U root - U [c]`; `branch_current` — in the unit experiment this current is `1/b`;
* `wiredR_succ` — `R_{n+1} = (1 + R_n)/b`, *derived* from branch reduction and the root Kirchhoff
  law of the actual network; `wiredR_zero` — `R_0 = 0`; `wiredR_pos` — `R_n > 0` for `n ≥ 1`;
* `no_experiment_arity_zero` — for `b = 0` and `n ≥ 1` no current experiment with `J ≠ 0` exists
  (so the hypothesis `b ≥ 1` is necessary).
-/

open CSR CRing TField TOField FinSum
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar.Wired

/-! ## The quotient vertex type and the edge set -/

/-- Vertices of the wired depth-`n` network: interior addressed words and one counterelectrode. -/
inductive Node (b n : TreeN) : Type where
  | vert (w : Word (Child b)) (h : PathLT (depth w) n)
  | counter

/-- The terminal identification: interior words stay themselves, all other words are sent to the
counterelectrode (only the depth-`n` words belong to the network). -/
def wire {b : TreeN} (n : TreeN) (w : Word (Child b)) : Node b n :=
  match TreeN.decLT (depth w) n with
  | isTrue h => Node.vert w h
  | isFalse _ => Node.counter

variable {b : TreeN}

theorem wire_of_lt {n : TreeN} {w : Word (Child b)} (h : PathLT (depth w) n) :
    wire n w = Node.vert w h := by
  unfold wire
  split
  · rfl
  · contradiction

theorem wire_of_le {n : TreeN} {w : Word (Child b)} (h : PathLE n (depth w)) :
    wire n w = Node.counter := by
  unfold wire
  split
  · next h' _ => exact absurd h' (TreeN.not_lt_of_le h)
  · rfl

/-- Every depth-`n` word is shorted to the counterelectrode. -/
theorem wire_level {n : TreeN} {w : Word (Child b)} (h : depth w = n) : wire n w = Node.counter :=
  wire_of_le (by rw [h]; exact TreeN.le_refl n)

/-- Interior vertices keep their addresses: `Node.vert` is injective in the word. -/
theorem vert_injective {n : TreeN} {w w' : Word (Child b)} {h : PathLT (depth w) n}
    {h' : PathLT (depth w') n} (e : Node.vert w h = Node.vert w' h') : w = w' := by
  injection e

theorem vert_ne_counter {n : TreeN} {w : Word (Child b)} {h : PathLT (depth w) n} :
    Node.vert w h ≠ Node.counter := fun e => nomatch e

/-- The root is an interior vertex exactly when `n ≥ 1`; then root and counterelectrode are distinct
terminals. -/
theorem wire_root_ne_counter {n : TreeN} (hn : PathLT TreeN.zero n) :
    wire (b := b) n Word.root ≠ Node.counter := by
  rw [wire_of_lt (w := Word.root) hn]
  exact vert_ne_counter

/-- At depth `0` the root itself is shorted to the counterelectrode (one terminal only). -/
theorem wire_root_zero : wire (b := b) TreeN.zero Word.root = Node.counter := wire_level rfl

/-- The edges of the wired depth-`n` network: one for each parent word of depth `< n` and child
symbol. -/
structure WEdge (b n : TreeN) where
  parent : Word (Child b)
  sym : Child b
  lt : PathLT (depth parent) n

/-- Tail (parent end) of a network edge. -/
def WEdge.tail {n : TreeN} (e : WEdge b n) : Node b n := Node.vert e.parent e.lt

/-- Head (child end) of a network edge: a depth-`n` child lands on the counterelectrode. -/
def WEdge.head {n : TreeN} (e : WEdge b n) : Node b n := wire n (e.sym :: e.parent)

/-- The ambient primitive edge carried by a network edge. -/
def WEdge.ambient {n : TreeN} (e : WEdge b n) : Word.Edge (Child b) :=
  Word.edgeTo e.parent e.sym

/-- The network edges are exactly the primitive parent–child edges whose parent has depth `< n`. -/
theorem wedge_ambient_iff {n : TreeN} (E : Word.Edge (Child b)) :
    (∃ e : WEdge b n, e.ambient = E) ↔ PathLT (depth E.parent) n := by
  constructor
  · intro ⟨e, he⟩
    rw [← he]
    exact e.lt
  · intro h
    refine ⟨⟨E.parent, E.sym, h⟩, ?_⟩
    exact Word.Edge.ext rfl rfl

/-- Distinct network edges carry distinct ambient edges. -/
theorem wedge_ambient_injective {n : TreeN} {e f : WEdge b n} (h : e.ambient = f.ambient) :
    e = f := by
  cases e with
  | mk p s l =>
    cases f with
    | mk p' s' l' =>
      have h1 : p = p' := congrArg Word.Edge.parent h
      have h2 : s = s' := congrArg Word.Edge.sym h
      cases h1
      cases h2
      rfl

/-- A network edge ends at the counterelectrode exactly when its child has depth `n`. -/
theorem wedge_head_counter {n : TreeN} (e : WEdge b n) (h : succ (depth e.parent) = n) :
    e.head = Node.counter := wire_level h

/-- A network edge whose child has depth `< n` ends at that child's own interior vertex. -/
theorem wedge_head_vert {n : TreeN} (e : WEdge b n) (h : PathLT (succ (depth e.parent)) n) :
    e.head = Node.vert (e.sym :: e.parent) h := wire_of_lt (w := e.sym :: e.parent) h

/-! ## Currents and the Kirchhoff experiment -/

/-- Current leaving `w` along its `b` outward unit edges. -/
def down (U : Word (Child b) → QStar) (w : Word (Child b)) : QStar :=
  sumC b (fun c => U w + -U (c :: w))

/-- Current leaving a nonroot `w = e :: p` along its incoming unit edge (zero at the root). -/
def up (U : Word (Child b) → QStar) : Word (Child b) → QStar
  | [] => 𝟘
  | e :: p => U (e :: p) + -U p

/-- Net current leaving `w` along all incident unit edges. -/
def netOut (U : Word (Child b) → QStar) (w : Word (Child b)) : QStar := down U w + up U w

/-- Indicator of the root. -/
def rootInd : Word (Child b) → QStar
  | [] => 𝟙
  | _ :: _ => 𝟘

/-- The `J`-current experiment on the wired depth-`n` network, for potentials on addressed words:
grounded on the shorted level, Kirchhoff's law at every interior vertex with injection `J` at the
root. -/
structure IsExperiment (n : TreeN) (J : QStar) (U : Word (Child b) → QStar) : Prop where
  ground : ∀ w : Word (Child b), depth w = n → U w = 𝟘
  kirch : ∀ w : Word (Child b), PathLT (depth w) n → netOut U w = J * rootInd w

/-- Pull back a node potential to the addressed words through the terminal identification. -/
def pull {n : TreeN} (V : Node b n → QStar) : Word (Child b) → QStar := fun w => V (wire n w)

/-- The same experiment for potentials on the quotient vertex type `Node b n`. -/
structure NodeExperiment (n : TreeN) (J : QStar) (V : Node b n → QStar) : Prop where
  ground : V Node.counter = 𝟘
  kirch : ∀ w : Word (Child b), PathLT (depth w) n → netOut (pull V) w = J * rootInd w

/-- Push a word potential to the quotient (the counterelectrode gets the ground value `0`). -/
def push {n : TreeN} (U : Word (Child b) → QStar) : Node b n → QStar
  | Node.vert w _ => U w
  | Node.counter => 𝟘

theorem netOut_congr {U V : Word (Child b) → QStar} {w : Word (Child b)}
    (h0 : U w = V w) (h1 : ∀ c, U (c :: w) = V (c :: w)) (h2 : up U w = up V w) :
    netOut U w = netOut V w := by
  unfold netOut down
  rw [h2, h0, sumC_congr (g := fun c => V w + -V (c :: w)) (fun c => by rw [h1 c])]

theorem pull_push {n : TreeN} {U : Word (Child b) → QStar} (hU : ∀ w, depth w = n → U w = 𝟘)
    {w : Word (Child b)} (h : PathLE (depth w) n) : pull (push (n := n) U) w = U w := by
  unfold pull
  cases TreeN.eq_or_lt_of_le h with
  | inl e =>
    rw [wire_level e, hU w e]
    rfl
  | inr l =>
    rw [wire_of_lt l]
    rfl

theorem depth_cons (c : Child b) (w : Word (Child b)) : depth (c :: w) = succ (depth w) := rfl

theorem up_congr {U V : Word (Child b) → QStar} :
    (w : Word (Child b)) → (∀ u, PathLE (depth u) (depth w) → U u = V u) → up U w = up V w
  | [], _ => rfl
  | e :: p, h => by
    show U (e :: p) + -U p = V (e :: p) + -V p
    rw [h (e :: p) (TreeN.le_refl _), h p (TreeN.le_of_lt (TreeN.lt_succ_self _))]

/-- The word formulation and the quotient formulation of the experiment agree. -/
theorem nodeExp_toWord {J : QStar} {m : TreeN} {V : Node b m → QStar}
    (hV : NodeExperiment m J V) : IsExperiment m J (pull V) := by
  refine ⟨fun w hw => ?_, hV.kirch⟩
  show V (wire m w) = 𝟘
  rw [wire_level hw]
  exact hV.ground

theorem nodeExp_ofWord {n : TreeN} {J : QStar} {U : Word (Child b) → QStar}
    (hU : IsExperiment n J U) : NodeExperiment n J (push (n := n) U) := by
  refine ⟨rfl, fun w h => ?_⟩
  rw [← hU.kirch w h]
  have hle : ∀ u, PathLE (depth u) (succ (depth w)) → pull (push (n := n) U) u = U u :=
    fun u hu => pull_push hU.ground (TreeN.le_trans hu (TreeN.succ_le_of_lt h))
  apply netOut_congr (hle w (TreeN.le_of_lt (TreeN.lt_succ_self _)))
    (fun c => hle (c :: w) (TreeN.le_refl _))
  exact up_congr w (fun u hu => hle u (TreeN.le_trans hu (TreeN.le_of_lt (TreeN.lt_succ_self _))))

/-! ## The explicit potential profile -/

/-- Auxiliary potential profile: `phi b n k` is the potential at depth `k` of the explicit
unit-current solution on the depth-`n` network. -/
def phi (b : TreeN) : TreeN → TreeN → QStar
  | [], _ => 𝟘
  | _ :: n, [] => (𝟙 + phi b n []) * binv b
  | _ :: n, _ :: k => phi b n k * binv b

/-- The explicit candidate potential on the addressed words. -/
def wiredPot (b n : TreeN) : Word (Child b) → QStar := fun w => phi b n (depth w)

/-- **The measured wired resistance**: the root potential of the (explicit) unit-current
experiment, with the counterelectrode grounded.  `wiredR_measured` shows it is the root potential
of *every* unit experiment on the actual network. -/
def wiredR (b n : TreeN) : QStar := wiredPot b n Word.root

theorem phi_eq_zero : (n k : TreeN) → PathLE n k → phi b n k = 𝟘
  | [], _, _ => rfl
  | _ :: _, [], h => nomatch h
  | _ :: n, _ :: k, h => by
    show phi b n k * binv b = 𝟘
    cases h with
    | succ_le _ _ h' => rw [phi_eq_zero n k h', zero_mul]

/-- The voltage drop across a depth-`k` edge of the explicit solution is `(1/b)^(k+1)`. -/
theorem phi_drop : (n k : TreeN) → PathLT k n →
    phi b n k + -phi b n (succ k) = pw (binv b) (succ k)
  | [], _, h => absurd h (TreeN.not_lt_zero _)
  | _ :: n, [], _ => by
    show (𝟙 + phi b n []) * binv b + -(phi b n [] * binv b) = binv b * 𝟙
    rw [right_distrib, one_mul, add_assoc, add_neg_cancel, add_zero, mul_one]
  | _ :: n, c :: k, h => by
    cases c
    show phi b n k * binv b + -(phi b n (succ k) * binv b) = binv b * pw (binv b) (succ k)
    have h' : PathLT k n := by
      cases h with
      | succ_lt _ _ h' => exact h'
    rw [← neg_mul, ← right_distrib, phi_drop n k h', mul_comm]

theorem phi_nonneg (hb : PathLT TreeN.zero b) : (n k : TreeN) → 𝟘 ≤ phi b n k
  | [], _ => TOField.le_refl _
  | _ :: n, [] => by
    show 𝟘 ≤ (𝟙 + phi b n []) * binv b
    apply mul_nonneg _ (binv_nonneg hb)
    exact le_trans zero_le_one (le_add_of_nonneg_right (phi_nonneg hb n []))
  | _ :: n, _ :: k => mul_nonneg (phi_nonneg hb n k) (binv_nonneg hb)

theorem wiredR_nonneg (hb : PathLT TreeN.zero b) (n : TreeN) : 𝟘 ≤ wiredR b n :=
  phi_nonneg hb n TreeN.zero

theorem wiredR_zero : wiredR b TreeN.zero = 𝟘 := rfl

theorem one_add_pos {r : QStar} (hr : 𝟘 ≤ r) : 𝟘 < 𝟙 + r :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hr)

/-- The explicit potential solves the unit-current experiment (existence). -/
theorem wiredPot_exp (hb : PathLT TreeN.zero b) (n : TreeN) : IsExperiment n 𝟙 (wiredPot b n) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · show phi b n (depth w) = 𝟘
    rw [hw]
    exact phi_eq_zero n n (TreeN.le_refl n)
  · cases w with
    | nil =>
      show sumC b (fun c => phi b n TreeN.zero + -phi b n (succ TreeN.zero)) + 𝟘 = 𝟙 * 𝟙
      rw [phi_drop n TreeN.zero hw, add_zero, sumC_const, pw_succ, pw_zero, mul_one,
        natCast_mul_binv hb, mul_one]
    | cons e p =>
      have hk : PathLT (depth p) n := TreeN.lt_trans (TreeN.lt_succ_self _) hw
      show sumC b (fun c => phi b n (succ (depth p)) + -phi b n (succ (succ (depth p)))) +
          (phi b n (succ (depth p)) + -phi b n (depth p)) = 𝟙 * 𝟘
      rw [phi_drop n (succ (depth p)) hw, sumC_const, pw_succ (binv b) (succ (depth p)),
        ← mul_assoc, natCast_mul_binv hb, one_mul, ← neg_sub_eq (phi b n (depth p)),
        phi_drop n (depth p) hk,
        add_neg_cancel, mul_zero]

/-! ## Branch reduction -/

/-- The address map of the branch below the root child `c`: `w ↦ w ++ [c]` (the root-first
symbol of a word is its last list entry). -/
def graft (c : Child b) (w : Word (Child b)) : Word (Child b) := ListOps.appL w [c]

theorem graft_nil (c : Child b) : graft c [] = [c] := rfl

theorem graft_cons (c e : Child b) (w : Word (Child b)) : graft c (e :: w) = e :: graft c w := rfl

theorem depth_graft (c : Child b) : (w : Word (Child b)) → depth (graft c w) = succ (depth w)
  | [] => rfl
  | e :: w => by
    show succ (depth (graft c w)) = succ (succ (depth w))
    rw [depth_graft c w]

/-- Every nonroot word lies in the branch of exactly one root child. -/
theorem exists_graft : (e : Child b) → (p : Word (Child b)) →
    ∃ c : Child b, ∃ w : Word (Child b), e :: p = graft c w ∧ depth w = depth p
  | e, [] => ⟨e, [], rfl, rfl⟩
  | e, e' :: p => by
    obtain ⟨c, w, h1, h2⟩ := exists_graft e' p
    refine ⟨c, e :: w, ?_, ?_⟩
    · rw [h1]
      rfl
    · show succ (depth w) = succ (depth p)
      rw [h2]

theorem graft_injective {c : Child b} : {v w : Word (Child b)} → graft c v = graft c w → v = w
  | [], [], _ => rfl
  | [], e :: w, h => by
    have h2 := congrArg depth h
    rw [depth_graft, depth_graft] at h2
    exact nomatch (TreeN.succ_injective h2)
  | e :: v, [], h => by
    have h2 := congrArg depth h
    rw [depth_graft, depth_graft] at h2
    exact nomatch (TreeN.succ_injective h2)
  | e :: v, e' :: w, h => by
    rw [graft_cons, graft_cons] at h
    injection h with h1 h2
    rw [h1, graft_injective h2]

/-- **Recursive branch reduction.**  The branch below the root child `c` of a depth-`(n+1)`
`J`-experiment is a depth-`n` experiment (in the addresses `w ↦ w ++ [c]`) carrying the branch
current `U root - U [c]` entering through the edge `root → [c]`. -/
theorem branch_exp {n : TreeN} {J : QStar} {U : Word (Child b) → QStar}
    (hU : IsExperiment (succ n) J U) (c : Child b) :
    IsExperiment n (U [] + -U [c]) (fun w => U (graft c w)) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · apply hU.ground
    rw [depth_graft, hw]
  · cases w with
    | nil =>
      have h1 : PathLT (depth [c]) (succ n) := TreeN.lt_succ_of_le (TreeN.succ_le_of_lt hw)
      have h2 := hU.kirch [c] h1
      have h3 : sumC b (fun d => U [c] + -U [d, c]) + (U [c] + -U []) = J * 𝟘 := h2
      rw [mul_zero] at h3
      have h4 := eq_add_of_sub_eq (x := sumC b (fun d => U [c] + -U [d, c])) (y := -(U [c] + -U []))
        (z := 𝟘) (by rw [neg_neg]; exact h3)
      rw [zero_add, neg_sub_eq] at h4
      show sumC b (fun d => U [c] + -U [d, c]) + 𝟘 = (U [] + -U [c]) * 𝟙
      rw [add_zero, mul_one, h4]
    | cons e p =>
      have h1 : PathLT (depth (graft c (e :: p))) (succ n) := by
        rw [depth_graft]
        exact TreeN.PathLT.succ_lt _ _ hw
      have h2 := hU.kirch (graft c (e :: p)) h1
      show netOut U (graft c (e :: p)) = (U [] + -U [c]) * 𝟘
      rw [h2, mul_zero]
      exact mul_zero J

/-- Solving the branch relation `U [c] = (U root - U [c]) * r` for the branch current. -/
theorem branch_current_solve {a x r : QStar} (hr : 𝟘 ≤ r) (h : x = (a + -x) * r) :
    a + -x = inv (𝟙 + r) * a := by
  apply eq_inv_mul_of_mul_eq (ne_zero_of_pos (one_add_pos hr))
  have e : a = a + -x + x := (sub_add_cancel' a x).symm
  conv => rhs; rw [e]
  conv => rhs; rhs; rw [h]
  rw [right_distrib, one_mul, mul_comm]

theorem rearr (x y a z w : QStar) : x * (y * a) * (z * w) = x * w * (y * z) * a := by
  rw [mul_comm z w, mul_mul_mul_comm x (y * a) w z, mul_right_comm y a z, ← mul_assoc]

/-- The root Kirchhoff law, given the branch relations: `U root = J (1 + r)/b`. -/
theorem step_root (hb : PathLT TreeN.zero b) {n : TreeN} {J r : QStar}
    {U : Word (Child b) → QStar} (hU : IsExperiment (succ n) J U) (hr : 𝟘 ≤ r)
    (hbr : ∀ c : Child b, U [c] = (U [] + -U [c]) * r) : U [] = J * ((𝟙 + r) * binv b) := by
  have hk := hU.kirch [] (TreeN.zero_lt_succ n)
  have hJ : sumC b (fun c => U [] + -U [c]) + 𝟘 = J * 𝟙 := hk
  rw [add_zero, mul_one, sumC_congr (fun c => branch_current_solve hr (hbr c)), sumC_const] at hJ
  rw [← hJ, rearr, natCast_mul_binv hb, inv_mul_cancel' (ne_zero_of_pos (one_add_pos hr)),
    one_mul, one_mul]

/-! ## Root formula and grounded uniqueness -/

theorem le_zero_eq {w : Word (Child b)} (h : PathLE (depth w) TreeN.zero) : w = [] := by
  cases w with
  | nil => rfl
  | cons e p => exact nomatch h

/-- **Root formula and uniqueness** for every `J`-experiment, by induction on the depth through
branch reduction. -/
theorem exp_root_unique (hb : PathLT TreeN.zero b) : (n : TreeN) → ∀ (J : QStar)
    (U V : Word (Child b) → QStar), IsExperiment n J U → IsExperiment n J V →
    U [] = J * wiredR b n ∧ ∀ w : Word (Child b), PathLE (depth w) n → U w = V w
  | [], J, U, V, hU, hV => by
    refine ⟨?_, fun w hw => ?_⟩
    · rw [hU.ground [] rfl]
      exact (mul_zero J).symm
    · rw [le_zero_eq hw, hU.ground [] rfl, hV.ground [] rfl]
  | c0 :: n, J, U, V, hU, hV => by
    cases c0
    have ih := exp_root_unique hb n
    have hr := wiredR_nonneg hb n
    have bU : ∀ c : Child b, U [c] = (U [] + -U [c]) * wiredR b n := fun c =>
      (ih _ _ _ (branch_exp hU c) (branch_exp hU c)).1
    have bV : ∀ c : Child b, V [c] = (V [] + -V [c]) * wiredR b n := fun c =>
      (ih _ _ _ (branch_exp hV c) (branch_exp hV c)).1
    have rU := step_root hb hU hr bU
    have rV := step_root hb hV hr bV
    have e0 : U [] = V [] := by rw [rU, rV]
    have ec : ∀ c : Child b, U [] + -U [c] = V [] + -V [c] := fun c => by
      rw [branch_current_solve hr (bU c), branch_current_solve hr (bV c), e0]
    refine ⟨rU, fun w hw => ?_⟩
    cases w with
    | nil => exact e0
    | cons e p =>
      obtain ⟨c, w', h1, h2⟩ := exists_graft e p
      have hV' := branch_exp hV c
      rw [← ec c] at hV'
      have hw' : PathLE (depth w') n := by
        rw [h2]
        cases hw with
        | succ_le _ _ h => exact h
      rw [h1]
      exact (ih _ _ _ (branch_exp hU c) hV').2 w' hw'

/-- Every `J`-experiment has root potential `J * R_n`. -/
theorem exp_root (hb : PathLT TreeN.zero b) {n : TreeN} {J : QStar} {U : Word (Child b) → QStar}
    (hU : IsExperiment n J U) : U Word.root = J * wiredR b n :=
  (exp_root_unique hb n J U U hU hU).1

/-- **Grounded uniqueness**: two `J`-experiments agree on every word of the network. -/
theorem exp_unique (hb : PathLT TreeN.zero b) {n : TreeN} {J : QStar}
    {U V : Word (Child b) → QStar} (hU : IsExperiment n J U) (hV : IsExperiment n J V)
    (w : Word (Child b)) (hw : PathLE (depth w) n) : U w = V w :=
  (exp_root_unique hb n J U V hU hV).2 w hw

/-- **Measured resistance**: every unit-current experiment has root potential `R_n`. -/
theorem wiredR_measured (hb : PathLT TreeN.zero b) {n : TreeN} {U : Word (Child b) → QStar}
    (hU : IsExperiment n 𝟙 U) : U Word.root = wiredR b n := by
  rw [exp_root hb hU, one_mul]

/-- Node-level existence. -/
theorem nodeExp_exists (hb : PathLT TreeN.zero b) (n : TreeN) :
    NodeExperiment n 𝟙 (push (n := n) (wiredPot b n)) :=
  nodeExp_ofWord (wiredPot_exp hb n)

/-- Node-level grounded uniqueness: two node `J`-experiments are equal at every node. -/
theorem nodeExp_unique (hb : PathLT TreeN.zero b) {n : TreeN} {J : QStar}
    {V W : Node b n → QStar} (hV : NodeExperiment n J V) (hW : NodeExperiment n J W)
    (x : Node b n) : V x = W x := by
  cases x with
  | counter => rw [hV.ground, hW.ground]
  | vert w h =>
    have e := exp_unique hb (nodeExp_toWord hV) (nodeExp_toWord hW) w
      (TreeN.le_of_lt h)
    unfold pull at e
    rw [wire_of_lt h] at e
    exact e

/-- Node-level measured resistance: for `n ≥ 1`, the root node potential of every node unit
experiment is `R_n`. -/
theorem nodeExp_measured (hb : PathLT TreeN.zero b) {n : TreeN} (hn : PathLT TreeN.zero n)
    {V : Node b n → QStar} (hV : NodeExperiment n 𝟙 V) : V (Node.vert Word.root hn) = wiredR b n := by
  have e := wiredR_measured hb (nodeExp_toWord hV)
  unfold pull at e
  rw [wire_of_lt (w := Word.root) hn] at e
  exact e

/-! ## The recurrence, derived from the network -/

/-- In the unit experiment on the depth-`(n+1)` network each root branch carries current `1/b`. -/
theorem branch_current (hb : PathLT TreeN.zero b) {n : TreeN} {U : Word (Child b) → QStar}
    (hU : IsExperiment (succ n) 𝟙 U) (c : Child b) : U [] + -U [c] = binv b := by
  have hr := wiredR_nonneg hb n
  have bU : ∀ c : Child b, U [c] = (U [] + -U [c]) * wiredR b n := fun c =>
    exp_root hb (branch_exp hU c)
  have rU := step_root hb hU hr bU
  rw [branch_current_solve hr (bU c), rU, one_mul, ← mul_assoc,
    inv_mul_cancel' (ne_zero_of_pos (one_add_pos hr)), one_mul]

/-- **The recurrence** `R_{n+1} = (1 + R_n)/b` (for `b ≥ 1`), derived from branch reduction and the
root Kirchhoff law of the actual depth-`(n+1)` network (not by unfolding a definition). -/
theorem wiredR_succ (hb : PathLT TreeN.zero b) (n : TreeN) :
    wiredR b (succ n) = (𝟙 + wiredR b n) * binv b := by
  have hU := wiredPot_exp hb (succ n)
  have hr := wiredR_nonneg hb n
  have bU : ∀ c : Child b, wiredPot b (succ n) [c] =
      (wiredPot b (succ n) [] + -wiredPot b (succ n) [c]) * wiredR b n := fun c =>
    exp_root hb (branch_exp hU c)
  have h := step_root hb hU hr bU
  rw [one_mul] at h
  exact h

/-- Positivity of the wired resistance at positive depth. -/
theorem wiredR_pos (hb : PathLT TreeN.zero b) {n : TreeN} (hn : PathLT TreeN.zero n) :
    𝟘 < wiredR b n := by
  obtain ⟨m, hm⟩ := TreeN.pos_iff_succ hn
  rw [hm, wiredR_succ hb m]
  exact mul_pos (one_add_pos (wiredR_nonneg hb m)) (binv_pos hb)

theorem wiredR_ne_zero (hb : PathLT TreeN.zero b) {n : TreeN} (hn : PathLT TreeN.zero n) :
    wiredR b n ≠ 𝟘 := ne_zero_of_pos (wiredR_pos hb hn)

/-- For arity `0` and depth `≥ 1` the root is isolated: no experiment with nonzero current exists.
So `b ≥ 1` is necessary for the two-terminal wired experiment. -/
theorem no_experiment_arity_zero {n : TreeN} (hn : PathLT TreeN.zero n) {J : QStar} (hJ : J ≠ 𝟘)
    {U : Word (Child TreeN.zero) → QStar} : ¬ IsExperiment n J U := by
  intro hU
  have h := hU.kirch [] hn
  have h2 : 𝟘 + 𝟘 = J * 𝟙 := h
  rw [add_zero, mul_one] at h2
  exact hJ h2.symm

-- (moved from `WiredScope`, Task 13 import repair)

/-! ## The pointwise infinite Kirchhoff operator (optional item 12) -/

/-- Pointwise Kirchhoff operator on all potentials on the infinite word tree: the net unit-
conductance current leaving `w` towards its `b` children and (if `w ≠ root`) its parent. -/
def infLap (U : Word (Child b) → QStar) (w : Word (Child b)) : QStar := netOut U w

/-- Local formula at the root (`b` neighbours). -/
theorem infLap_root (U : Word (Child b) → QStar) :
    infLap U [] = sumC b (fun c => U [] + -U [c]) + 𝟘 := rfl

/-- Local formula at a nonroot vertex (`b + 1` neighbours). -/
theorem infLap_cons (U : Word (Child b) → QStar) (e : Child b) (p : Word (Child b)) :
    infLap U (e :: p) = sumC b (fun c => U (e :: p) + -U (c :: e :: p)) + (U (e :: p) + -U p) :=
  rfl

/-- Locality: `infLap U w` only depends on `U` at `w`, its children and its parent. -/
theorem infLap_local {U V : Word (Child b) → QStar} {w : Word (Child b)} (h0 : U w = V w)
    (h1 : ∀ c : Child b, U (c :: w) = V (c :: w))
    (h2 : ∀ (e : Child b) (p : Word (Child b)), w = e :: p → U p = V p) :
    infLap U w = infLap V w := by
  apply netOut_congr h0 h1
  cases w with
  | nil => rfl
  | cons e p =>
    show U (e :: p) + -U p = V (e :: p) + -V p
    rw [h0, h2 e p rfl]

/-- Agreement with the finite wired networks at their interior vertices. -/
theorem infLap_agrees {n : TreeN} {J : QStar} {U : Word (Child b) → QStar}
    (hU : IsExperiment n J U) {w : Word (Child b)} (hw : PathLT (depth w) n) :
    infLap U w = J * rootInd w :=
  hU.kirch w hw


end LocalStar.Wired
end
