module

public import LocalStar.BarycentricCompletion
public import LocalStar.BarycentricInfiniteSupport

@[expose] public section

/-!
# Task 31 — weak versus metric topology, local compactness and manifold obstructions

Topologies are values of the Foundation structure `Topology X`; compactness, neighbourhoods and
local compactness are the Foundation notions `Topology.Compact` (open covers indexed by an arbitrary
type, finite subcovers given by explicit lists), `Topology.IsNbhd`, `Topology.LocallyCompactAt`;
charts are the Foundation `Topology.Chart` (homeomorphisms between open subsets).

**Weak versus metric (§19).**  `weakTopologyE` — the weak finite-simplex topology transported to
the extensional carrier (W1: `U` is weakly open iff its pull-back to `BaryPt b` is);
`metricE_open_weakE_open`, `weightedUE_not_metric_open`, `weakE_strictly_finer` (W2: still strictly
finer for `b ≥ 1`); `completion_trace_ne_weak` (W3: the topology induced from `BaryComplete b` on
the embedded rational points is `baryTopologyE`, hence differs from the weak topology).

**Local compactness (§20, §21).**  `compact_totallyBoundedE` / `compact_totallyBoundedC` —
compact sets are totally bounded (rational carrier / completion); `not_locallyCompact_root` —
`baryTopologyE` is not locally compact at the root vertex (`b ≥ 1`);
`cball_not_totallyBounded`, `not_locallyCompact_completion_root` — the obstruction survives
completion: no completed ball around the embedded root vertex is totally bounded, and the
completion is not locally compact at the embedded root vertex.

**Manifold obstruction (§22, CONDITIONAL on the model).**  `StronglyLocallyCompact TY` — every
point of the model has arbitrarily small compact neighbourhoods (a hypothesis on the model space,
not proved for any `TreeR`-based Euclidean model here); `locallyCompact_of_chart` — local
compactness is pulled back along charts; `no_chart_at_root_completion`, `no_chart_at_root_rational`
— no chart of the completion (resp. the rational space) whose domain contains the root vertex has
a strongly locally compact target.

**Local dimension in the completion (§23).**  `completion_local_dim` — every completed ball around
an embedded vertex contains embedded relative-interior points of rational faces containing chain
simplices of every finite dimension (affine dimension of rational faces only; no topological
dimension is claimed).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ maxN)

namespace LocalStar

namespace SComplex

open FTree MetricTop

variable {b : TreeN}

/-!
**Task 33 additions (global obstructions).**  `not_totallyBoundedE_of_separated`,
`not_totallyBoundedC_of_separated` — a set containing a `TreeN`-indexed `eps s`-separated family is
not totally bounded; `perturbPt p c j n = (1 − eps j) p + eps j · rayPt c 0 n` with
`perturbPt_dist_le`, `perturbPt_separated` (via `bdist_mix_common`), `separated_family_in_ball` (M2);
`ballE_not_totallyBounded`, `cballE_not_totallyBounded` (M3, every rational centre);
`open_contains_embedded_ball` (M4, density transfer); `not_locallyCompact_completion` (M5, every
point of `BaryComplete b`, `b ≥ 1`); `not_locallyCompact_rational` (S1); `no_chart_completion`,
`no_chart_rational` (M6); `no_chart_cover_completion` (S2, conditional on the model);
`baryPtE_zero_arity_eq`, `locallyCompactAt_of_subsingleton`, `rational_zero_arity_locallyCompact`
(M7, arity zero); regression controls in `Task33Tests`.
-/

/-! ## §19. The weak topology on the extensional carrier -/

/-- **W1.** The weak finite-simplex topology transported to `BaryPtE b`. -/
def weakTopologyE (b : TreeN) : Topology (BaryPtE b) where
  IsOpen := fun U => WeakOpen (fun p => U (BaryPtE.mk p))
  isOpen_univ := (weakTopology b).isOpen_univ
  isOpen_inter := fun _ _ hU hV => (weakTopology b).isOpen_inter _ _ hU hV
  isOpen_union := fun ι F hF => (weakTopology b).isOpen_union ι (fun i p => F i (BaryPtE.mk p)) hF

/-- Metric-open extensional sets are weakly open. -/
theorem metricE_open_weakE_open {U : BaryPtE b → Prop} (hU : (baryTopologyE b).IsOpen U) :
    (weakTopologyE b).IsOpen U :=
  metric_open_weak_open (isometry_preimage_open mk_isometry hU)

/-- The separating set `WeightedU` on the extensional carrier. -/
def WeightedUE : BaryPtE b → Prop :=
  Quot.lift WeightedU fun _ _ h => propext
    ⟨fun hp v => by rw [← h v]; exact hp v, fun hq v => by rw [h v]; exact hq v⟩

theorem weightedUE_weakOpen : (weakTopologyE b).IsOpen (WeightedUE (b := b)) :=
  weightedU_weakOpen

theorem weightedUE_not_metric_open (c : Child b) : ¬ (baryTopologyE b).IsOpen (WeightedUE (b := b)) :=
  fun h => weightedU_not_open c (isometry_preimage_open mk_isometry h)

/-- **W2.** On the extensional carrier the weak topology is still strictly finer than the metric
topology (`b ≥ 1`). -/
theorem weakE_strictly_finer (c : Child b) :
    (∀ U, (baryTopologyE b).IsOpen U → (weakTopologyE b).IsOpen U) ∧
      ∃ U, (weakTopologyE b).IsOpen U ∧ ¬ (baryTopologyE b).IsOpen U :=
  ⟨fun _ hU => metricE_open_weakE_open hU, WeightedUE, weightedUE_weakOpen,
    weightedUE_not_metric_open c⟩

/-- **W3.** The topology induced from the completion on the embedded rational points is the metric
topology, not the weak topology: some weakly open set is not the trace of any open set of the
completion. -/
theorem completion_trace_ne_weak (c : Child b) :
    ∃ V : BaryPtE b → Prop, (weakTopologyE b).IsOpen V ∧
      ¬ ∃ U : BaryComplete b → Prop, (completionTopology b).IsOpen U ∧
        ∀ x, U (embedBary x) ↔ V x :=
  ⟨WeightedUE, weightedUE_weakOpen, fun h =>
    weightedUE_not_metric_open c ((induced_open_iff _).mpr h)⟩

/-! ## §20. Local compactness of the rational carrier -/

/-- Compact sets are totally bounded (rational carrier). -/
theorem compact_totallyBoundedE {N : BaryPtE b → Prop} (hN : (baryTopologyE b).Compact N) :
    TotallyBoundedE N := fun j =>
  hN (BaryPtE b) (fun y x => bdistE y x < eps j) (fun y => ball_open (baryDistE b) y j)
    (fun x _ => ⟨x, mem_ball_self (baryDistE b) x j⟩)

theorem totallyBoundedE_mono {S T : BaryPtE b → Prop} (h : ∀ x, S x → T x)
    (hT : TotallyBoundedE T) : TotallyBoundedE S := fun j => by
  obtain ⟨l, hl⟩ := hT j
  exact ⟨l, fun x hx => hl x (h x hx)⟩

/-- **The rational barycentric metric space is not locally compact at the root vertex** (`b ≥ 1`). -/
theorem not_locallyCompact_root (c : Child b) :
    ¬ (baryTopologyE b).LocallyCompactAt (BaryPtE.mk (vertexPt [])) := by
  intro ⟨N, ⟨U, hU, hUx, hUN⟩, hc⟩
  obtain ⟨k, hk⟩ := hU _ hUx
  exact ball_not_totallyBounded c k
    (totallyBoundedE_mono (fun x hx => hUN x (hk x hx)) (compact_totallyBoundedE hc))

/-! ## §21. The obstruction survives completion -/

/-- Total boundedness for the completed distance. -/
def TotallyBoundedC (S : BaryComplete b → Prop) : Prop :=
  ∀ j : TreeN, ∃ l : List (BaryComplete b), ∀ x, S x → ∃ y, InL y l ∧
    completedDist y x < TreeR.ofQ (eps j)

/-- Compact sets of the completion are totally bounded. -/
theorem compact_totallyBoundedC {N : BaryComplete b → Prop}
    (hN : (completionTopology b).Compact N) : TotallyBoundedC N := fun j =>
  hN (BaryComplete b) (fun y x => CBall y j x) (fun y => cball_open y j)
    (fun x _ => ⟨x, mem_cball_self x j⟩)

/-- The embedded ray family. -/
def rayC (c : Child b) (k m : TreeN) : BaryComplete b := embedBary (BaryPtE.mk (rayPt c k m))

theorem rayC_mem_cball (c : Child b) (k m : TreeN) :
    CBall (embedBary (BaryPtE.mk (vertexPt []))) k (rayC c k m) := by
  show completedDist _ _ < _
  unfold rayC
  rw [completedDist_embed]
  exact TreeR.ofQ_lt_ofQ (rayPt_mem_ball c k m)

/-- **The separated family survives the isometric embedding.** -/
theorem rayC_separated (c : Child b) (k : TreeN) {n m : TreeN} (h : PathLT n m) :
    TreeR.ofQ (eps (succ (succ k))) ≤ completedDist (rayC c k n) (rayC c k m) := by
  unfold rayC
  rw [completedDist_embed]
  exact TreeR.ofQ_le_ofQ (rayPt_separated c k h)

theorem rayC_index_eq (c : Child b) (k : TreeN) {n m : TreeN} (y : BaryComplete b)
    (hn : completedDist y (rayC c k n) < TreeR.ofQ (eps (succ (succ (succ k)))))
    (hm : completedDist y (rayC c k m) < TreeR.ofQ (eps (succ (succ (succ k))))) : n = m := by
  have key : ∀ {n m : TreeN}, completedDist y (rayC c k n) < TreeR.ofQ (eps (succ (succ (succ k)))) →
      completedDist y (rayC c k m) < TreeR.ofQ (eps (succ (succ (succ k)))) → ¬ PathLT n m := by
    intro n m hn hm hlt
    have t1 := completedDist_triangle (rayC c k n) y (rayC c k m)
    rw [completedDist_symm (rayC c k n) y] at t1
    have h1 : completedDist (rayC c k n) (rayC c k m) < TreeR.ofQ (eps (succ (succ k))) := by
      rw [← eps_succ_add (succ (succ k))]
      exact TreeR.lt_of_le_of_lt t1 (RBound.add_lt_ofQ_add hn (TreeR.le_of_lt hm))
    exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt (rayC_separated c k hlt) h1)
  cases TreeN.le_or_lt n m with
  | inl h =>
    cases TreeN.le_or_lt m n with
    | inl h' => exact TreeN.le_antisymm h h'
    | inr h' => exact (key hn hm h').elim
  | inr h => exact (key hm hn h).elim

/-- **No completed ball around the embedded root vertex is totally bounded** (`b ≥ 1`). -/
theorem cball_not_totallyBounded (c : Child b) (k : TreeN) :
    ¬ TotallyBoundedC (fun x => CBall (embedBary (BaryPtE.mk (vertexPt ([] : Word (Child b))))) k x) := by
  intro H
  obtain ⟨l, hl⟩ := H (succ (succ (succ k)))
  exact pigeonhole_treeN l (fun n y => completedDist y (rayC c k n) <
      TreeR.ofQ (eps (succ (succ (succ k))))) (fun n m y hn hm => rayC_index_eq c k y hn hm)
    fun n => hl _ (rayC_mem_cball c k n)

/-- **The completion is not locally compact at the embedded root vertex** (`b ≥ 1`).
Completeness of the base does not enter: the obstruction is the separated family inside every
ball. -/
theorem not_locallyCompact_completion_root (c : Child b) :
    ¬ (completionTopology b).LocallyCompactAt (embedBary (BaryPtE.mk (vertexPt []))) := by
  intro ⟨N, ⟨U, hU, hUx, hUN⟩, hcmp⟩
  obtain ⟨k, hk⟩ := hU _ hUx
  apply cball_not_totallyBounded c k
  intro j
  obtain ⟨l, hl⟩ := compact_totallyBoundedC hcmp j
  exact ⟨l, fun x hx => hl x (hUN x (hk x hx))⟩

/-! ## §22. Conditional manifold obstruction -/

/-- **Model hypothesis**: every point has arbitrarily small compact neighbourhoods. -/
def StronglyLocallyCompact {Y : Type} (TY : Topology Y) : Prop :=
  ∀ (y : Y) (V : Y → Prop), TY.IsOpen V → V y →
    ∃ N : Y → Prop, TY.IsNbhd N y ∧ (∀ z, N z → V z) ∧ TY.Compact N

/-- **Local compactness is pulled back along charts** (into a strongly locally compact model). -/
theorem locallyCompact_of_chart {X Y : Type} {TX : Topology X} {TY : Topology Y}
    (ch : Topology.Chart TX TY) {x : X} (hx : ch.U x) (hY : StronglyLocallyCompact TY) :
    TX.LocallyCompactAt x := by
  obtain ⟨N, ⟨W, hW, hWy, hWN⟩, hNV, hNc⟩ := hY (ch.f x) ch.V ch.V_open (ch.maps_f x hx)
  refine ⟨fun z => ch.U z ∧ N (ch.f z),
    ⟨fun z => ch.U z ∧ W (ch.f z), ch.f_cont W hW, ⟨hx, hWy⟩, fun z hz => ⟨hz.1, hWN _ hz.2⟩⟩, ?_⟩
  intro ι F hF hcov
  obtain ⟨l, hl⟩ := hNc ι (fun i y => ch.V y ∧ F i (ch.g y)) (fun i => ch.g_cont (F i) (hF i))
    (fun y hy => by
      obtain ⟨i, hi⟩ := hcov (ch.g y) ⟨ch.maps_g y (hNV y hy), by rw [ch.fg y (hNV y hy)]; exact hy⟩
      exact ⟨i, hNV y hy, hi⟩)
  refine ⟨l, fun z hz => ?_⟩
  obtain ⟨i, hil, _, hi⟩ := hl (ch.f z) hz.2
  rw [ch.gf z hz.1] at hi
  exact ⟨i, hil, hi⟩

/-- **Conditional manifold no-go for the completion**: no chart of the completed space whose
domain contains the embedded root vertex has a strongly locally compact target (`b ≥ 1`). -/
theorem no_chart_at_root_completion (c : Child b) {Y : Type} {TY : Topology Y}
    (hY : StronglyLocallyCompact TY) (ch : Topology.Chart (completionTopology b) TY) :
    ¬ ch.U (embedBary (BaryPtE.mk (vertexPt []))) := fun hx =>
  not_locallyCompact_completion_root c (locallyCompact_of_chart ch hx hY)

/-- The same conditional no-go for the rational extensional carrier. -/
theorem no_chart_at_root_rational (c : Child b) {Y : Type} {TY : Topology Y}
    (hY : StronglyLocallyCompact TY) (ch : Topology.Chart (baryTopologyE b) TY) :
    ¬ ch.U (BaryPtE.mk (vertexPt [])) := fun hx =>
  not_locallyCompact_root c (locallyCompact_of_chart ch hx hY)

/-! ## §23. Local affine dimension inside the completion -/

/-- **Local unbounded affine dimension survives completion**: every completed ball around an
embedded vertex contains embedded relative-interior points of rational faces containing the chain
simplex with `n + 1` vertices, for every `n`. -/
theorem completion_local_dim (c : Child b) (u : Word (Child b)) (k n : TreeN) :
    ∃ (q : BaryPt b) (T : SimplicialFace b),
      CBall (embedBary (BaryPtE.mk (vertexPt u))) k (embedBary (BaryPtE.mk q)) ∧ RelInt q T ∧
        FaceIncl (chainFace c n) T ∧ countL (chainFace c n).verts = succ n := by
  obtain ⟨q, T, h1, h2, h3, h4⟩ := local_unbounded_dim_chain c u k n
  refine ⟨q, T, ?_, h2, h3, h4⟩
  show completedDist _ _ < _
  rw [completedDist_embed]
  exact TreeR.ofQ_lt_ofQ h1

/-! ## Task 33 §A. Separated perturbation families around arbitrary rational centres -/

/-- **Generic obstruction (rational carrier)**: a set containing an `eps s`-separated family indexed
by `TreeN` is not totally bounded (finite-cover pigeonhole `pigeonhole_treeN`). -/
theorem not_totallyBoundedE_of_separated {S : BaryPtE b → Prop} (f : TreeN → BaryPtE b) (s : TreeN)
    (hS : ∀ n, S (f n)) (hsep : ∀ n m, PathLT n m → eps s ≤ bdistE (f n) (f m)) :
    ¬ TotallyBoundedE S := by
  intro H
  obtain ⟨l, hl⟩ := H (succ s)
  have key : ∀ {n m : TreeN} (y : BaryPtE b), bdistE y (f n) < eps (succ s) →
      bdistE y (f m) < eps (succ s) → ¬ PathLT n m := by
    intro n m y hn hm hlt
    have t1 : bdistE (f n) (f m) ≤ bdistE (f n) y + bdistE y (f m) := (baryDistE b).tri (f n) y (f m)
    have s1 : bdistE (f n) y = bdistE y (f n) := (baryDistE b).symm (f n) y
    rw [s1] at t1
    have h1 : bdistE (f n) (f m) < eps s := by
      rw [← eps_succ_add s]
      exact lt_of_le_of_lt t1 (add_lt_add_of_lt_of_le hn (le_of_lt hm))
    exact lt_irrefl _ (lt_of_le_of_lt (hsep n m hlt) h1)
  refine pigeonhole_treeN l (fun n y => bdistE y (f n) < eps (succ s)) (fun n m y hn hm => ?_)
    fun n => hl _ (hS n)
  cases TreeN.le_or_lt n m with
  | inl h =>
    cases TreeN.le_or_lt m n with
    | inl h' => exact TreeN.le_antisymm h h'
    | inr h' => exact (key y hn hm h').elim
  | inr h => exact (key y hm hn h).elim

/-- **Generic obstruction (completion)**: a set of completion points containing an
`eps s`-separated family indexed by `TreeN` is not totally bounded. -/
theorem not_totallyBoundedC_of_separated {S : BaryComplete b → Prop} (f : TreeN → BaryComplete b)
    (s : TreeN) (hS : ∀ n, S (f n))
    (hsep : ∀ n m, PathLT n m → TreeR.ofQ (eps s) ≤ completedDist (f n) (f m)) :
    ¬ TotallyBoundedC S := by
  intro H
  obtain ⟨l, hl⟩ := H (succ s)
  have key : ∀ {n m : TreeN} (y : BaryComplete b), completedDist y (f n) < TreeR.ofQ (eps (succ s)) →
      completedDist y (f m) < TreeR.ofQ (eps (succ s)) → ¬ PathLT n m := by
    intro n m y hn hm hlt
    have t1 := completedDist_triangle (f n) y (f m)
    rw [completedDist_symm (f n) y] at t1
    have h1 : completedDist (f n) (f m) < TreeR.ofQ (eps s) := by
      rw [← eps_succ_add s]
      exact TreeR.lt_of_le_of_lt t1 (RBound.add_lt_ofQ_add hn (TreeR.le_of_lt hm))
    exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt (hsep n m hlt) h1)
  refine pigeonhole_treeN l (fun n y => completedDist y (f n) < TreeR.ofQ (eps (succ s)))
    (fun n m y hn hm => ?_) fun n => hl _ (hS n)
  cases TreeN.le_or_lt n m with
  | inl h =>
    cases TreeN.le_or_lt m n with
    | inl h' => exact TreeN.le_antisymm h h'
    | inr h' => exact (key y hn hm h').elim
  | inr h => exact (key y hm hn h).elim

/-- **Choice of the perturbation scale**: for every rational point `p` and radius `eps k` there is a
dyadic `t = eps j` with `t · (bdist p root + 1) < eps k` (independent of the family index). -/
theorem exists_perturb_scale (p : BaryPt b) (k : TreeN) :
    ∃ j : TreeN, eps j * (bdist p (vertexPt []) + 𝟙) < eps k := by
  have hB : 𝟘 < bdist p (vertexPt []) + 𝟙 := lt_of_le_of_lt (bdist_nonneg _ _) (lt_add_one_self _)
  obtain ⟨j, hj⟩ := exists_eps_lt (mul_pos (eps_pos k) (inv_pos hB))
  refine ⟨j, ?_⟩
  have e1 : (bdist p (vertexPt []) + 𝟙) * (eps k * inv (bdist p (vertexPt []) + 𝟙)) = eps k := by
    rw [mul_comm (eps k), ← mul_assoc, mul_inv_cancel' (ne_of_lt hB).symm, one_mul]
  rw [mul_comm, ← e1]
  exact mul_lt_mul_left_pos hB hj

/-- **The perturbation family** `q_n = (1 − eps j) p + eps j · rayPt c 0 n` around a rational
centre `p` (the parameter `eps j` does not depend on `n`). -/
def perturbPt (p : BaryPt b) (c : Child b) (j n : TreeN) : BaryPt b :=
  mixPt p (rayPt c TreeN.zero n) (eps j) (eps_nonneg j) (eps_le_one j)

/-- **Distance from the centre**: `bdist p q_n ≤ eps j · (bdist p root + 1)`. -/
theorem perturbPt_dist_le (p : BaryPt b) (c : Child b) (j n : TreeN) :
    bdist p (perturbPt p c j n) ≤ eps j * (bdist p (vertexPt []) + 𝟙) := by
  refine le_trans (bdist_mix_le_via p (rayPt c TreeN.zero n) (vertexPt []) (eps j) _ _) ?_
  rw [rayPt_dist_root]
  exact mul_le_mul_of_nonneg_left (eps_nonneg j) (add_le_add_left _ (eps_le_one _))

/-- **Uniform separation of the perturbation family**: `eps (j + 2) ≤ bdist q_n q_m` for `n < m`
(affine scaling `bdist_mix_common` applied to the root-centred ray family). -/
theorem perturbPt_separated (p : BaryPt b) (c : Child b) (j : TreeN) {n m : TreeN} (h : PathLT n m) :
    eps (j + succ (succ TreeN.zero)) ≤ bdist (perturbPt p c j n) (perturbPt p c j m) := by
  unfold perturbPt
  rw [bdist_mix_common, eps_add]
  exact mul_le_mul_of_nonneg_left (eps_nonneg j) (rayPt_separated c TreeN.zero h)

/-- Distinct indices give extensionally distinct perturbation points (the family is infinite). -/
theorem perturbPt_not_eqv (p : BaryPt b) (c : Child b) (j : TreeN) {n m : TreeN} (h : PathLT n m) :
    ¬ BaryPt.Eqv (perturbPt p c j n) (perturbPt p c j m) := fun e => by
  have h1 := perturbPt_separated p c j h
  rw [(bdist_eq_zero_iff _ _).mpr e] at h1
  exact lt_irrefl _ (lt_of_lt_of_le (eps_pos _) h1)

/-- **M2. Every rational ball contains an infinite uniformly separated family**: for every rational
centre `p` and radius `eps k` there are a scale `j` and the family `perturbPt p c j`, all of whose
members lie in the ball, pairwise `eps (j + 2)`-separated (hence pairwise extensionally distinct). -/
theorem separated_family_in_ball (c : Child b) (p : BaryPt b) (k : TreeN) :
    ∃ j : TreeN, (∀ n, bdist p (perturbPt p c j n) < eps k) ∧
      (∀ n m, PathLT n m → eps (j + succ (succ TreeN.zero)) ≤
        bdist (perturbPt p c j n) (perturbPt p c j m)) ∧
      (∀ n m, PathLT n m → ¬ BaryPt.Eqv (perturbPt p c j n) (perturbPt p c j m)) := by
  obtain ⟨j, hj⟩ := exists_perturb_scale p k
  exact ⟨j, fun n => lt_of_le_of_lt (perturbPt_dist_le p c j n) hj,
    fun _ _ h => perturbPt_separated p c j h, fun _ _ h => perturbPt_not_eqv p c j h⟩

/-- **M3 (rational carrier). No metric ball around any rational barycentric point is totally
bounded** (`b ≥ 1`). -/
theorem ballE_not_totallyBounded (c : Child b) (p : BaryPtE b) (k : TreeN) :
    ¬ TotallyBoundedE (fun x => bdistE p x < eps k) := by
  induction p using Quot.ind with | mk p => ?_
  obtain ⟨j, hball, hsep, _⟩ := separated_family_in_ball c p k
  exact not_totallyBoundedE_of_separated (fun n => BaryPtE.mk (perturbPt p c j n))
    (j + succ (succ TreeN.zero)) hball hsep

/-- **M3 (completion). No completed ball around any embedded rational barycentric point is totally
bounded** (`b ≥ 1`). -/
theorem cballE_not_totallyBounded (c : Child b) (p : BaryPtE b) (k : TreeN) :
    ¬ TotallyBoundedC (CBall (embedBary p) k) := by
  induction p using Quot.ind with | mk p => ?_
  obtain ⟨j, hball, hsep, _⟩ := separated_family_in_ball c p k
  refine not_totallyBoundedC_of_separated (fun n => embedBary (BaryPtE.mk (perturbPt p c j n)))
    (j + succ (succ TreeN.zero)) (fun n => ?_) (fun n m h => ?_)
  · change completedDist (embedBary (BaryPtE.mk p))
        (embedBary (BaryPtE.mk (perturbPt p c j n))) < TreeR.ofQ (eps k)
    calc
      completedDist (embedBary (BaryPtE.mk p))
          (embedBary (BaryPtE.mk (perturbPt p c j n))) =
          TreeR.ofQ (bdistE (BaryPtE.mk p) (BaryPtE.mk (perturbPt p c j n))) :=
        completedDist_embed _ _
      _ = TreeR.ofQ (bdist p (perturbPt p c j n)) :=
        congrArg TreeR.ofQ (bdistE_mk _ _)
      _ < TreeR.ofQ (eps k) := TreeR.ofQ_lt_ofQ (hball n)
  · calc
      TreeR.ofQ (eps (j + succ (succ TreeN.zero))) ≤
          TreeR.ofQ (bdist (perturbPt p c j n) (perturbPt p c j m)) :=
        TreeR.ofQ_le_ofQ (hsep n m h)
      _ = TreeR.ofQ (bdistE (BaryPtE.mk (perturbPt p c j n))
          (BaryPtE.mk (perturbPt p c j m))) :=
        (congrArg TreeR.ofQ (bdistE_mk _ _)).symm
      _ = completedDist (embedBary (BaryPtE.mk (perturbPt p c j n)))
          (embedBary (BaryPtE.mk (perturbPt p c j m))) :=
        (completedDist_embed _ _).symm

/-! ## Task 33 §B. Density transfer and global non-local-compactness -/

theorem totallyBoundedC_mono {S T : BaryComplete b → Prop} (h : ∀ x, S x → T x)
    (hT : TotallyBoundedC T) : TotallyBoundedC S := fun j => by
  obtain ⟨l, hl⟩ := hT j
  exact ⟨l, fun x hx => hl x (h x hx)⟩

/-- **M4. Density transfer**: every nonempty open set of the completion contains a completed ball
around an embedded rational barycentric point (`embed_dense_open` plus openness at that point). -/
theorem open_contains_embedded_ball {U : BaryComplete b → Prop}
    (hU : (completionTopology b).IsOpen U) {x : BaryComplete b} (hx : U x) :
    ∃ (p : BaryPtE b) (k : TreeN), U (embedBary p) ∧ ∀ y, CBall (embedBary p) k y → U y := by
  obtain ⟨p, hp⟩ := embed_dense_open hU hx
  obtain ⟨k, hk⟩ := hU _ hp
  exact ⟨p, k, hp, hk⟩

/-- **M5. The completed barycentric metric space is nowhere locally compact** (positive arity,
witnessed by a child direction `c`): no point of `BaryComplete b` — embedded or not, finitely or
infinitely supported — has a compact neighbourhood. -/
theorem not_locallyCompact_completion (c : Child b) (x : BaryComplete b) :
    ¬ (completionTopology b).LocallyCompactAt x := by
  intro ⟨N, ⟨U, hU, hUx, hUN⟩, hcmp⟩
  obtain ⟨p, k, _, hk⟩ := open_contains_embedded_ball hU hUx
  exact cballE_not_totallyBounded c p k
    (totallyBoundedC_mono (fun y hy => hUN y (hk y hy)) (compact_totallyBoundedC hcmp))

/-- **S1. The rational barycentric metric space is nowhere locally compact** (`b ≥ 1`). -/
theorem not_locallyCompact_rational (c : Child b) (p : BaryPtE b) :
    ¬ (baryTopologyE b).LocallyCompactAt p := by
  intro ⟨N, ⟨U, hU, hUx, hUN⟩, hc⟩
  obtain ⟨k, hk⟩ := hU _ hUx
  exact ballE_not_totallyBounded c p k
    (totallyBoundedE_mono (fun x hx => hUN x (hk x hx)) (compact_totallyBoundedE hc))

/-! ## Task 33 §C. Global chart obstruction, chart covers, zero arity -/

/-- **M6. Global conditional chart obstruction**: no chart of the completed space into a strongly
locally compact model contains any point (`b ≥ 1`). -/
theorem no_chart_completion (c : Child b) {Y : Type} {TY : Topology Y}
    (hY : StronglyLocallyCompact TY) (ch : Topology.Chart (completionTopology b) TY)
    (x : BaryComplete b) : ¬ ch.U x := fun hx =>
  not_locallyCompact_completion c x (locallyCompact_of_chart ch hx hY)

/-- The same global conditional chart obstruction for the rational extensional carrier. -/
theorem no_chart_rational (c : Child b) {Y : Type} {TY : Topology Y}
    (hY : StronglyLocallyCompact TY) (ch : Topology.Chart (baryTopologyE b) TY)
    (p : BaryPtE b) : ¬ ch.U p := fun hx =>
  not_locallyCompact_rational c p (locallyCompact_of_chart ch hx hY)

/-- **S2. Conditional no-atlas statement**: no family of charts (indexed by an arbitrary type) into
a strongly locally compact model covers the completed space (`b ≥ 1`; the space is inhabited by the
embedded root vertex). -/
theorem no_chart_cover_completion (c : Child b) {Y : Type} {TY : Topology Y}
    (hY : StronglyLocallyCompact TY) {ι : Type} (ch : ι → Topology.Chart (completionTopology b) TY)
    (hcov : ∀ x : BaryComplete b, ∃ i, (ch i).U x) : False := by
  obtain ⟨i, hi⟩ := hcov (embedBary (BaryPtE.mk (vertexPt [])))
  exact no_chart_completion c hY (ch i) _ hi

/-- **Zero arity, rational carrier**: `BaryPtE 0` has exactly one point. -/
theorem baryPtE_zero_arity_eq (x y : BaryPtE TreeN.zero) : x = y := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  exact (bdistE_eq_zero_iff _ _).mp (BaryMetricExamples.test_b0_trivial p q)

/-- A topology on a carrier with at most one point is locally compact at every point (the whole
space is an open, compact neighbourhood: one member of any open cover covers it). -/
theorem locallyCompactAt_of_subsingleton {X : Type} (T : Topology X) (hX : ∀ x y : X, x = y)
    (x : X) : T.LocallyCompactAt x :=
  ⟨fun _ => True, ⟨fun _ => True, T.isOpen_univ, True.intro, fun _ _ => True.intro⟩,
    fun _ _ _ hcov => by
      obtain ⟨i, hi⟩ := hcov x True.intro
      exact ⟨[i], fun y _ => ⟨i, Or.inl rfl, by rw [hX y x]; exact hi⟩⟩⟩

/-- **M7 (zero arity, rational carrier)**: for `b = 0` the rational space is locally compact at its
unique point, so the positive-arity hypothesis of `not_locallyCompact_rational` cannot be dropped. -/
theorem rational_zero_arity_locallyCompact (p : BaryPtE TreeN.zero) :
    (baryTopologyE TreeN.zero).LocallyCompactAt p :=
  locallyCompactAt_of_subsingleton _ baryPtE_zero_arity_eq p

/-! ### Task 33 §C end -/

/-! ## Controls (arities `1, 2, 4`) -/

namespace LocalExamples

open BaryMetricExamples

theorem test_b1_not_locallyCompact :
    ¬ (completionTopology TreeN.one).LocallyCompactAt (embedBary (BaryPtE.mk (vertexPt []))) :=
  not_locallyCompact_completion_root u1

theorem test_b2_not_locallyCompact :
    ¬ (completionTopology TreeN.two).LocallyCompactAt (embedBary (BaryPtE.mk (vertexPt []))) :=
  not_locallyCompact_completion_root d0

theorem test_b4_not_locallyCompact :
    ¬ (completionTopology four).LocallyCompactAt (embedBary (BaryPtE.mk (vertexPt []))) :=
  not_locallyCompact_completion_root h0

theorem test_b4_rational_not_locallyCompact :
    ¬ (baryTopologyE four).LocallyCompactAt (BaryPtE.mk (vertexPt [])) :=
  not_locallyCompact_root h0

theorem test_b4_weak_strict :
    ∃ U, (weakTopologyE four).IsOpen U ∧ ¬ (baryTopologyE four).IsOpen U :=
  (weakE_strictly_finer h0).2

/-- `b = 4`: no chart at the root vertex into a strongly locally compact model. -/
theorem test_b4_no_chart {Y : Type} {TY : Topology Y} (hY : StronglyLocallyCompact TY)
    (ch : Topology.Chart (completionTopology four) TY) :
    ¬ ch.U (embedBary (BaryPtE.mk (vertexPt []))) :=
  no_chart_at_root_completion h0 hY ch

/-- `b = 4`: a completed ball of radius `1/2` around the root contains a point of a face containing
the chain simplex with `6` vertices. -/
theorem test_b4_local_dim :
    ∃ (q : BaryPt four) (T : SimplicialFace four),
      CBall (embedBary (BaryPtE.mk (vertexPt []))) TreeN.one (embedBary (BaryPtE.mk q)) ∧
        RelInt q T ∧ FaceIncl (chainFace h0 (succ (succ (succ (succ (succ TreeN.zero)))))) T ∧
        countL (chainFace h0 (succ (succ (succ (succ (succ TreeN.zero)))))).verts =
          succ (succ (succ (succ (succ (succ TreeN.zero))))) :=
  completion_local_dim h0 [] TreeN.one _

end LocalExamples

/-! ## Task 33 controls (arities `0, 1, 2, 4`; nonroot centres, mixtures, arbitrary completion points) -/

namespace Task33Tests

open BaryMetricExamples

/-- `b = 4`: the finite mixture `½ δ[h0] + ½ δ[h1]` of two vertices. -/
def mix4 : BaryPt four := mixPt (vertexPt [h0]) (vertexPt [h1]) (eps TreeN.one) half_nonneg half_le_one

/-- `b = 4`, M1 with a nonroot basepoint `[h1, h0]`: mixing two sibling vertices with weight `½`
scales their distance `2` by `½`. -/
theorem test_b4_affine_scaling :
    bdist (mixPt (vertexPt [h1, h0]) (vertexPt [h0]) (eps TreeN.one) half_nonneg half_le_one)
        (mixPt (vertexPt [h1, h0]) (vertexPt [h1]) (eps TreeN.one) half_nonneg half_le_one) =
      eps TreeN.one * (𝟙 + 𝟙) := by
  rw [bdist_mix_common, test_b4_siblings]

/-- `b = 2`: the ball of radius `½` around the nonroot vertex `[d0]` contains an infinite
uniformly separated family. -/
theorem test_b2_nonroot_family :
    ∃ j : TreeN, (∀ n, bdist (vertexPt [d0]) (perturbPt (vertexPt [d0]) d0 j n) < eps TreeN.one) ∧
      (∀ n m, PathLT n m → eps (j + succ (succ TreeN.zero)) ≤
        bdist (perturbPt (vertexPt [d0]) d0 j n) (perturbPt (vertexPt [d0]) d0 j m)) ∧
      (∀ n m, PathLT n m →
        ¬ BaryPt.Eqv (perturbPt (vertexPt [d0]) d0 j n) (perturbPt (vertexPt [d0]) d0 j m)) :=
  separated_family_in_ball d0 (vertexPt [d0]) TreeN.one

/-- `b = 4`: two concrete members of the perturbation family around `[h0]` (scale `eps 1`) are
`eps 3`-separated. -/
theorem test_b4_perturb_separated :
    eps (TreeN.one + succ (succ TreeN.zero)) ≤
      bdist (perturbPt (vertexPt [h0]) h0 TreeN.one TreeN.zero)
        (perturbPt (vertexPt [h0]) h0 TreeN.one TreeN.one) :=
  perturbPt_separated _ _ _ (TreeN.lt_succ_self _)

/-- `b = 4`: no rational ball around the nonroot vertex `[h1, h0]` is totally bounded. -/
theorem test_b4_nonroot_ball_not_totallyBounded (k : TreeN) :
    ¬ TotallyBoundedE (fun x => bdistE (BaryPtE.mk (vertexPt [h1, h0])) x < eps k) :=
  ballE_not_totallyBounded h0 _ k

/-- `b = 4`: no completed ball around the embedded mixture `mix4` is totally bounded. -/
theorem test_b4_mixture_cball_not_totallyBounded (k : TreeN) :
    ¬ TotallyBoundedC (CBall (embedBary (BaryPtE.mk mix4)) k) :=
  cballE_not_totallyBounded h0 _ k

/-- `b = 1`: the completion is not locally compact at the embedded nonroot vertex `[u1]`. -/
theorem test_b1_nonroot_not_locallyCompact :
    ¬ (completionTopology TreeN.one).LocallyCompactAt (embedBary (BaryPtE.mk (vertexPt [u1]))) :=
  not_locallyCompact_completion u1 _

/-- `b = 2`: the completion is not locally compact at the embedded nonroot vertex `[d1, d0]`. -/
theorem test_b2_nonroot_not_locallyCompact :
    ¬ (completionTopology TreeN.two).LocallyCompactAt (embedBary (BaryPtE.mk (vertexPt [d1, d0]))) :=
  not_locallyCompact_completion d0 _

/-- `b = 4`: the completion is not locally compact at the embedded mixture `mix4`. -/
theorem test_b4_mixture_not_locallyCompact :
    ¬ (completionTopology four).LocallyCompactAt (embedBary (BaryPtE.mk mix4)) :=
  not_locallyCompact_completion h0 _

/-- `b = 4`: the rational space is not locally compact at the nonroot vertex `[h1]`. -/
theorem test_b4_rational_nonroot_not_locallyCompact :
    ¬ (baryTopologyE four).LocallyCompactAt (BaryPtE.mk (vertexPt [h1])) :=
  not_locallyCompact_rational h0 _

/-- `b = 4`: every completion point (no restriction to embedded points). -/
theorem test_b4_every_point (x : BaryComplete four) :
    ¬ (completionTopology four).LocallyCompactAt x :=
  not_locallyCompact_completion h0 x

/-- `b = 2`: the class of an arbitrary supplied Cauchy sequence of rational points. -/
theorem test_b2_cauchy_class (p : BaryCSeq TreeN.two) :
    ¬ (completionTopology TreeN.two).LocallyCompactAt (BaryComplete.mk p) :=
  not_locallyCompact_completion d0 _

/-- `b = 1`: the diagonal limit of an arbitrary tower of completion points. -/
theorem test_b1_tower_limit (T : BaryTower TreeN.one) :
    ¬ (completionTopology TreeN.one).LocallyCompactAt T.limit :=
  not_locallyCompact_completion u1 _

/-- `b = 4`: the infinite-support completion point (the class of the explicit Cauchy data of
`infPt h0`, definitionally `infPoint h0`) is not an embedded rational point, and the completion is
not locally compact there. -/
theorem test_b4_infinite_support_point :
    (∀ x : BaryPtE four, embedBary x ≠
        BaryComplete.mk ⟨fun n => BaryPtE.mk (infPt h0 n), fun k => k, infPt_isMod h0⟩) ∧
      ¬ (completionTopology four).LocallyCompactAt
        (BaryComplete.mk ⟨fun n => BaryPtE.mk (infPt h0 n), fun k => k, infPt_isMod h0⟩) := by
  refine ⟨fun x h => ?_, not_locallyCompact_completion h0 _⟩
  have hE := (completion_mk_eq_iff (constB x) _).mp h
  apply infPt_no_limit h0
  refine ⟨x, fun k => ?_⟩
  obtain ⟨N, hN⟩ := hE k
  exact ⟨N, fun n hn => by rw [bdistE_symm]; exact hN n hn⟩

/-- `b = 4`: the global conditional no-chart theorem at an arbitrary point. -/
theorem test_b4_no_chart_anywhere {Y : Type} {TY : Topology Y} (hY : StronglyLocallyCompact TY)
    (ch : Topology.Chart (completionTopology four) TY) (x : BaryComplete four) : ¬ ch.U x :=
  no_chart_completion h0 hY ch x

/-- `b = 2`: no chart cover of the completion by charts into a strongly locally compact model. -/
theorem test_b2_no_chart_cover {Y : Type} {TY : Topology Y} (hY : StronglyLocallyCompact TY)
    {ι : Type} (ch : ι → Topology.Chart (completionTopology TreeN.two) TY) :
    ¬ ∀ x : BaryComplete TreeN.two, ∃ i, (ch i).U x :=
  no_chart_cover_completion d0 hY ch

/-- `b = 0`: the rational space is a single point, locally compact there. -/
theorem test_b0_rational_locallyCompact :
    (baryTopologyE TreeN.zero).LocallyCompactAt (BaryPtE.mk (vertexPt [])) :=
  rational_zero_arity_locallyCompact _

end Task33Tests

end SComplex

end LocalStar

end
