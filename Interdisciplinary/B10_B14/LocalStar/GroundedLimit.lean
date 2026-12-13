module

public import LocalStar.CoreStability
public import LocalStar.WiredLimit

@[expose] public section

/-!
# Task 04 — C11–C12, D13. The derived limiting finite-terminal response

The limit is **defined only after** the finite-core construction, the exact network equality,
the explicit error estimate and the cutoff independence (modules `TailShunt`, `CoreStability`):

* `Klim B := K_{cutoff B}(b − 1)` — the derived limiting `B × B` response (any admissible cutoff
  gives the same entries: `Klim_eq`);
* `Klim_tail` — explicit modulus: `n ≥ modulus N m ⇒ |K(n,B)(x,y) − Klim B (x,y)| ≤ 2^{−m}`;
* `conv_of_tail`, **`Klim_converges`** — entrywise convergence in the Foundation's real
  completion `TreeRStar` (`TreeR.ConvergesTo`) of the embedded actual finite responses to
  `ofQ (Klim B x y)`; `Klim_unique_real`, `Klim_unique` — uniqueness of the limit;
  `KlimSeq` / **`KlimSeq_class`** — rational Cauchy data with modulus `succ` whose class is
  `ofQ (Klim B x y)`.  The entries are rational (`QStar`); no irrational entry is claimed.
* `Klim_symm`, **`Klim_pos_def`** (strict positive definiteness on the terminal carrier),
  `Klim_diag_pos`;
* **Further elimination compatibility**: `Kgr_schur_compat` (actual finite responses) and
  `Klim_schur_compat` (limit) — Schur-eliminating the terminals `l = B \ B'` from the response of
  `B` gives the response of the retained nonempty `B'`; `Klim_schur_pivot_pos` — every pivot met
  is strictly positive (it is a diagonal entry of a positive definite derived response).
* **Free versus grounded** (`D13`): `free_root_zero` (the free singleton DtN of `T_n` is zero),
  `Klim_root` (the grounded limit for `B = {root}` is `b − 1`, traced through the measured
  experiment `tail_shunt_measured`), `free_ne_grounded`.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Ground

open FTree Shunt
open Wired (wiredR)

variable {b : TreeN}

/-! ## The derived limit response -/

/-- **The derived limiting finite-terminal response** (grounded full-depth exhaustion): the
finite-core response at the witnessed cutoff with the positive fixed-point shunt `b − 1`. -/
def Klim (B : Terminals b) (x y : Word (Child b)) : QStar := KcoreInf (cutoff B) B x y

/-- Every admissible cutoff computes the same limit entries. -/
theorem Klim_eq (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (x y : Word (Child b)) : Klim B x y = KcoreInf N B x y :=
  KcoreInf_indep hb (cutoff_admissible B) hN x y

/-- **Explicit modulus of convergence** to the derived limit (any admissible cutoff `N`). -/
theorem Klim_tail (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) (m n : TreeN)
    (hn : PathLE (modulus N m) n) : abs (Kgr n B x y + -Klim B x y) ≤ eps m := by
  rw [Klim_eq hb hN]
  exact Kgr_tail hb hN hx hy m n hn

/-- A rational tail estimate gives convergence of the embedded sequence in `TreeRStar`. -/
theorem conv_of_tail {s : TreeN → QStar} {L : QStar}
    (h : ∀ k, ∃ M : TreeN, ∀ n, PathLE M n → abs (s n + -L) ≤ eps k) :
    ConvergesTo (fun n => ofQ (s n)) (ofQ L) := by
  intro k
  obtain ⟨M, hM⟩ := h k
  refine ⟨M, fun n hn => ⟨?_, ?_⟩⟩
  · show ofQ (s n) ≤ ofQ L + ofQ (eps k)
    rw [← ofQ_add]
    apply ofQ_le_ofQ
    have h2 := add_le_add_right L (le_of_abs_le (hM n hn))
    rw [add_assoc, neg_add_cancel, add_zero, add_comm (eps k)] at h2
    exact h2
  · show ofQ L ≤ ofQ (s n) + ofQ (eps k)
    rw [← ofQ_add]
    apply ofQ_le_ofQ
    have h4 := add_le_add_right (eps k) (neg_le_of_abs_le (hM n hn))
    rw [neg_add_cancel, add_right_comm] at h4
    exact le_of_sub_nonneg h4

/-- **Entrywise convergence in the real completion**: the embedded actual finite grounded responses
`ofQ (K(n,B)(x,y))` converge in `TreeRStar` to `ofQ (Klim B x y)`. -/
theorem Klim_converges (hb : PathLT TreeN.one b) {B : Terminals b} {x y : Word (Child b)}
    (hx : InL x B.list) (hy : InL y B.list) :
    ConvergesTo (fun n => ofQ (Kgr n B x y)) (ofQ (Klim B x y)) :=
  conv_of_tail fun k => ⟨modulus (cutoff B) k, fun n hn =>
    Klim_tail hb (cutoff_admissible B) hx hy k n hn⟩

/-- **Uniqueness of the real limit.** -/
theorem Klim_unique_real (hb : PathLT TreeN.one b) {B : Terminals b} {x y : Word (Child b)}
    (hx : InL x B.list) (hy : InL y B.list) {L : TreeRStar}
    (h : ConvergesTo (fun n => ofQ (Kgr n B x y)) L) : L = ofQ (Klim B x y) :=
  limit_unique h (Klim_converges hb hx hy)

/-- **Uniqueness of the rational limit**: any rational number approached by the actual finite
responses in the sense of explicit `2^{−m}` tails is the derived limit entry. -/
theorem Klim_unique (hb : PathLT TreeN.one b) {B : Terminals b} {x y : Word (Child b)}
    (hx : InL x B.list) (hy : InL y B.list) {L : QStar}
    (h : ∀ m, ∃ M : TreeN, ∀ n, PathLE M n → abs (Kgr n B x y + -L) ≤ eps m) : L = Klim B x y :=
  ofQ_injective (Klim_unique_real hb hx hy (conv_of_tail h))

/-- The reindexed entry sequence `m ↦ K(modulus N m, B)(x,y)` has the tail bound `eps m`. -/
theorem KlimSeq_tail (hb : PathLT TreeN.one b) {B : Terminals b} {x y : Word (Child b)}
    (hx : InL x B.list) (hy : InL y B.list) (m : TreeN) :
    abs (Kgr (modulus (cutoff B) m) B x y + -Klim B x y) ≤ eps m :=
  Klim_tail hb (cutoff_admissible B) hx hy m _ (TreeN.le_refl _)

/-- **Rational Cauchy data** (Foundation `CSeq`, modulus `succ`) of the actual finite responses. -/
def KlimSeq (hb : PathLT TreeN.one b) (B : Terminals b) {x y : Word (Child b)} (hx : InL x B.list)
    (hy : InL y B.list) : CSeq QStar :=
  Wired.tailCSeq (fun m => Kgr (modulus (cutoff B) m) B x y) (Klim B x y) (KlimSeq_tail hb hx hy)

/-- **Real-completion identity**: the class of the Cauchy data of actual finite responses is the
embedded rational derived limit. -/
theorem KlimSeq_class (hb : PathLT TreeN.one b) (B : Terminals b) {x y : Word (Child b)}
    (hx : InL x B.list) (hy : InL y B.list) :
    (mkR (KlimSeq hb B hx hy) : TreeRStar) = ofQ (Klim B x y) :=
  Wired.mkR_tailCSeq (KlimSeq_tail hb hx hy)

theorem KlimSeq_mod (hb : PathLT TreeN.one b) (B : Terminals b) {x y : Word (Child b)}
    (hx : InL x B.list) (hy : InL y B.list) : (KlimSeq hb B hx hy).mod = succ := rfl

/-! ## Symmetry and strict positive definiteness of the limit -/

theorem Klim_symm (hb : PathLT TreeN.one b) (B : Terminals b) (x y : Word (Child b)) :
    Klim B x y = Klim B y x :=
  Kcore_symm (cutoff_admissible B) (Ginf_nonneg hb) x y

/-- The terminal quadratic form of the core response is the boundary energy form. -/
theorem QB_Kcore {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g : QStar} (hg : 𝟘 ≤ g)
    (f : Word (Child b) → QStar) :
    QB B (Kcore N g B) f =
      sumL (Tfull b N).verts (fun z => ind (B.memB z) * (f z * dtnS (Tfull b N) (levelShunt N g) B.memB f z)) := by
  have hs := levelShunt_nonneg (Tfull b N) N hg
  have hB := terminals_nonempty B N hN
  have hsub : ∀ z, InL z B.list → InL z (Tfull b N).verts := fun z hz => terminal_mem_Tfull hN hz
  show _ = sumL (Tfull b N).verts (fun z => ind (LocalStar.memB z B.list) *
    (f z * dtnS (Tfull b N) (levelShunt N g) B.memB f z))
  rw [sumL_restrict B.nodup (Tfull b N).nodup hsub]
  unfold QB
  refine sumL_congr fun z _ => ?_
  rw [dtnS_repr' hs hB]
  refine congrArg _ (sumL_sub_carrier B.nodup (Tfull b N).nodup hsub (fun y _ hy => ?_))
  show dtnMatS (Tfull b N) (levelShunt N g) B.memB z y * f y = 𝟘
  rw [dtnMatS_col_zero hs hB (fun _ => Terminals.memB_false hy), zero_mul]

/-- **Strict positive definiteness of the derived limit** on the terminal carrier (`b ≥ 2`). -/
theorem Klim_pos_def (hb : PathLT TreeN.one b) (B : Terminals b) {f : Word (Child b) → QStar}
    {x : Word (Child b)} (hx : InL x B.list) (hne : f x ≠ 𝟘) : 𝟘 < QB B (Klim B) f := by
  have hN := cutoff_admissible B
  have hb0 := Wired.zero_lt_of_one_lt hb
  have hg := Ginf_nonneg hb
  show 𝟘 < QB B (Kcore (cutoff B) (Wired.Ginf b) B) f
  rw [QB_Kcore hN hg f]
  let v := deepWord (Child.first hb0) (cutoff B)
  have hvd : depth v = cutoff B := depth_deepWord _ _
  refine dtnS_pos_of_shunt (levelShunt_nonneg _ _ hg) (terminals_nonempty B _ hN)
    (level_mem_Tfull _ hvd) ?_ (terminal_mem_Tfull hN hx) (Terminals.memB_true hx) hne
  rw [levelShunt_at _ hvd]
  exact Ginf_pos hb

/-- Diagonal entries of the derived limit are strictly positive. -/
theorem Klim_diag_pos (hb : PathLT TreeN.one b) (B : Terminals b) {v : Word (Child b)}
    (hv : InL v B.list) : 𝟘 < Klim B v v := by
  rw [← QB_pt B (Klim B) hv]
  refine Klim_pos_def hb B hv ?_
  rw [pt_self]
  exact one_ne_zero'

/-! ## Further Schur elimination of fixed terminals -/

theorem memB_split {B B' : Terminals b} {l : List (Word (Child b))}
    (hmem : ∀ z, InL z B.list ↔ InL z B'.list ∨ InL z l) (z : Word (Child b)) :
    B.memB z = (B'.memB z || LocalStar.memB z l) := by
  cases h1 : B'.memB z with
  | true => exact Terminals.memB_true ((hmem z).mpr (Or.inl (Terminals.mem_of_memB h1)))
  | false =>
    cases h2 : LocalStar.memB z l with
    | true => exact Terminals.memB_true ((hmem z).mpr (Or.inr ((memB_iff _ _).mp h2)))
    | false =>
      refine Terminals.memB_false (fun h => ?_)
      cases (hmem z).mp h with
      | inl h' => rw [Terminals.memB_true h'] at h1; exact nomatch h1
      | inr h' => rw [memB_true h'] at h2; exact nomatch h2

theorem admissible_sub {B B' : Terminals b} {l : List (Word (Child b))}
    (hmem : ∀ z, InL z B.list ↔ InL z B'.list ∨ InL z l) {N : TreeN} (hN : Admissible B N) :
    Admissible B' N := fun z hz => hN z ((hmem z).mpr (Or.inl hz))

/-- **Further elimination, actual finite responses**: if `B = B' ∪ l` (disjointly), then
Schur-eliminating the terminals listed in `l` from `K(n,B)` gives `K(n,B')`, entrywise on the
whole ambient carrier (no pivot hypothesis; pivots are positive by `Kgr_pivots_pos`-type
arguments of Task 03). -/
theorem Kgr_schur_compat {B B' : Terminals b} {n : TreeN} (hN : Admissible B n)
    {l : List (Word (Child b))} (hl : NodupL l)
    (hmem : ∀ z, InL z B.list ↔ InL z B'.list ∨ InL z l) (hdisj : ∀ z, InL z l → ¬ InL z B'.list)
    (x y : Word (Child b)) : schurSeq (Kgr n B) l x y = Kgr n B' x y := by
  have hN' := admissible_sub hmem hN
  have hB' := gP_nonempty B' n hN'
  have hcong : ∀ z, InL z (Tfull b n).verts → addL (gP B'.memB n) l z = gP B.memB n z := fun z _ => by
    unfold addL gP
    rw [memB_split hmem z]
    cases B'.memB z <;> cases decide (depth z = n) <;> cases LocalStar.memB z l <;> rfl
  unfold Kgr
  rw [schurSeq_congr l (K' := dtnMat (Tfull b n) (addL (gP B'.memB n) l)) (fun x y =>
    (dtnMat_congr_B (Tfull b n) (gP_nonempty B n hN) (fun z hz => (hcong z hz).symm) x y))]
  refine schurSeq_dtn (Tfull b n) l (gP B'.memB n) hl (fun v hv => ?_) hB' x y
  have hvB : InL v B.list := (hmem v).mpr (Or.inr hv)
  exact ⟨terminal_mem_Tfull hN hvB, gP_false (Terminals.memB_false (hdisj v hv))
    (TreeN.ne_of_lt (hN v hvB))⟩

/-- **Further elimination, derived limit**: with `B = B' ∪ l` (disjointly, `B'` nonempty),
Schur-eliminating `l` from `Klim B` gives `Klim B'`, entrywise. -/
theorem Klim_schur_compat (hb : PathLT TreeN.one b) {B B' : Terminals b}
    {l : List (Word (Child b))} (hl : NodupL l)
    (hmem : ∀ z, InL z B.list ↔ InL z B'.list ∨ InL z l) (hdisj : ∀ z, InL z l → ¬ InL z B'.list)
    (x y : Word (Child b)) : schurSeq (Klim B) l x y = Klim B' x y := by
  have hN := cutoff_admissible B
  have hN' := admissible_sub hmem hN
  have hs := levelShunt_nonneg (Tfull b (cutoff B)) (cutoff B) (Ginf_nonneg hb)
  rw [Klim_eq hb hN' x y]
  unfold Klim KcoreInf Kcore
  have hcong : ∀ z, InL z (Tfull b (cutoff B)).verts → addL B'.memB l z = B.memB z := fun z _ => by
    unfold addL
    rw [memB_split hmem z]
  rw [schurSeq_congr l (K' := dtnMatS (Tfull b (cutoff B)) (levelShunt (cutoff B) (Wired.Ginf b))
    (addL B'.memB l)) (fun x y => (dtnMatS_congr_B hs (terminals_nonempty B _ hN)
      (fun z hz => (hcong z hz).symm) x y))]
  refine schurSeqS_dtn hs l B'.memB hl (fun v hv => ?_) (terminals_nonempty B' _ hN') x y
  exact ⟨terminal_mem_Tfull hN ((hmem v).mpr (Or.inr hv)), Terminals.memB_false (hdisj v hv)⟩

/-- **Positive pivots in the limit**: after eliminating the terminals `p` (with `B = Bp ∪ p`), the
next pivot at a retained terminal `v ∈ Bp` is the diagonal entry `Klim Bp v v > 0`. -/
theorem Klim_schur_pivot_pos (hb : PathLT TreeN.one b) {B Bp : Terminals b}
    {p : List (Word (Child b))} (hp : NodupL p)
    (hmem : ∀ z, InL z B.list ↔ InL z Bp.list ∨ InL z p) (hdisj : ∀ z, InL z p → ¬ InL z Bp.list)
    {v : Word (Child b)} (hv : InL v Bp.list) : 𝟘 < schurSeq (Klim B) p v v := by
  rw [Klim_schur_compat hb hp hmem hdisj v v]
  exact Klim_diag_pos hb Bp hv

/-! ## Free versus grounded boundary conditions (`B = {root}`) -/

/-- **Free response**: the free singleton-root DtN matrix of every `T_n` is zero. -/
theorem free_root_zero (n : TreeN) (x y : Word (Child b)) : Kfree n (rootTerm b) x y = 𝟘 :=
  Kfree_singleton n (rootTerm b) rfl (TreeN.zero_le n) x y

/-- **Grounded limit for `B = {root}`**: `Klim {root} (root, root) = b − 1` (`b ≥ 2`).  Traced to
the finite networks: `K(k+1, {root}) = 1/R_{k+1}` by the measured unit-current experiment
(`tail_shunt_measured`), whose tails converge to `b − 1`, and the derived limit is unique. -/
theorem Klim_root (hb : PathLT TreeN.one b) : Klim (rootTerm b) [] [] = Wired.Ginf b := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  have hr : InL ([] : Word (Child b)) (rootTerm b).list := Or.inl rfl
  refine (Klim_unique hb hr hr (fun m => ⟨succ m, fun n hn => ?_⟩)).symm
  obtain ⟨j, hj⟩ := TreeN.exists_of_le hn
  have e : n = succ (m + j) := by rw [hj, TreeN.succ_add]
  rw [e, tail_shunt_measured hb0 (TreeN.zero_lt_succ _)]
  exact le_trans (Wired.wiredG_tail hb (m + j)) (eps_le_eps (TreeN.le_add m j))

/-- **Free and grounded limits differ** (`b ≥ 2`): for `B = {root}` the free finite-tree response
is `0` at every depth while the derived grounded limit is the positive scalar `b − 1`. -/
theorem free_ne_grounded (hb : PathLT TreeN.one b) :
    (∀ n : TreeN, Kfree n (rootTerm b) [] [] = 𝟘) ∧ Klim (rootTerm b) [] [] = Wired.Ginf b ∧
      𝟘 < Klim (rootTerm b) [] [] := by
  refine ⟨fun n => free_root_zero n [] [], Klim_root hb, ?_⟩
  rw [Klim_root hb]
  exact Ginf_pos hb

end Ground

end LocalStar
end
