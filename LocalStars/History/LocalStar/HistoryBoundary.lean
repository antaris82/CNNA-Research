module

public import LocalStar.GlobalHistory
public import LocalStar.GroundLevels

@[expose] public section

/-!
# Task 11 — infinite exhaustive histories and their local historical data

**Admissible infinite histories** (`IHist`): `TreeN`-indexed nested finite subnetworks
`T_0 ⊆ T_1 ⊆ ⋯` of the fixed tree with the constructive exhaustion property
`∀ v, ∃ n, v ∈ T_n` (no completion of the space of histories is introduced).

* `IHist.mono_le`, `IHist.edge_exhaust`: nesting along `≤`; every primitive edge is eventually
  present.
* `IHist.cofinal`, `cofinalEq_all`: **any two exhaustive histories are mutually cofinal**, so
  cofinality is a single class on exhaustive histories and cannot separate them.
* `levelHist`, `shiftHist`, `pertHist`: concrete exhaustive histories with the same union and
  different stages.
* `IHist.local_stabilizes`: at every center the induced local selection is eventually the full
  child set; hence the induced local partial sums `Σ_n` of historical commutators are eventually
  constant (`locSig_stable`).
* **History dependence of the stabilized local observable** (`level_locSig_zero`,
  `pert_locSig_value`, `pert_locSig_nonzero`): for `b ≥ 2` the level history induces `Σ_n = 0`
  at the root for all `n`, while the cofinal, exhaustive history `pertHist` induces
  `Σ_n = [R_all, R_{c}] ≠ 0` for all `n ≥ 2`.  The difference persists for all larger stages.
  It is a fixed-address statement at one center; no limiting operator on a boundary carrier is
  claimed.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

open FTree Ground

variable {b : TreeN}

/-- An admissible infinite (exhaustive) construction history of the fixed tree. -/
structure IHist (b : TreeN) where
  stage : TreeN → FTree b
  mono : ∀ n, Sub (stage n) (stage (TreeN.succ n))
  exhaust : ∀ v : Word (Child b), ∃ n, InL v (stage n).verts

namespace IHist

theorem mono_add (H : IHist b) (n : TreeN) : (k : TreeN) → Sub (H.stage n) (H.stage (n + k))
  | [] => by
    show Sub (H.stage n) (H.stage (n + TreeN.zero))
    rw [TreeN.add_zero]
    exact sub_refl _
  | UnitChild.only :: k => by
    show Sub (H.stage n) (H.stage (n + TreeN.succ k))
    rw [TreeN.add_succ]
    exact sub_trans (mono_add H n k) (H.mono (n + k))

theorem mono_le (H : IHist b) {n m : TreeN} (h : TreeN.PathLE n m) : Sub (H.stage n) (H.stage m) := by
  obtain ⟨k, hk⟩ := TreeN.exists_of_le h
  rw [hk]
  exact mono_add H n k

/-- Finitely many addresses are eventually present simultaneously. -/
theorem eventually_list (H : IHist b) : (l : List (Word (Child b))) →
    ∃ N, ∀ x, InL x l → InL x (H.stage N).verts
  | [] => ⟨TreeN.zero, fun _ h => h.elim⟩
  | y :: l => by
    obtain ⟨n, hn⟩ := H.exhaust y
    obtain ⟨N, hN⟩ := eventually_list H l
    refine ⟨maxN n N, fun x hx => ?_⟩
    cases hx with
    | inl e => rw [e]; exact H.mono_le (le_maxN_left n N) y hn
    | inr hx => exact H.mono_le (le_maxN_right n N) x (hN x hx)

/-- **Edge exhaustion**: every primitive edge of the ambient tree is eventually present. -/
theorem edge_exhaust (H : IHist b) (e : Word.Edge (Child b)) : ∃ n, InL e (H.stage n).edges := by
  obtain ⟨N, hN⟩ := eventually_list H [e.parent, e.child]
  exact ⟨N, (mem_edges_iff _ _).mpr ⟨hN _ (Or.inl rfl), hN _ (Or.inr (Or.inl rfl))⟩⟩

/-- **Cofinality**: every stage of an exhaustive history is contained in some stage of any other
exhaustive history. -/
theorem cofinal (H H' : IHist b) (n : TreeN) : ∃ m, Sub (H.stage n) (H'.stage m) := by
  obtain ⟨N, hN⟩ := eventually_list H' (H.stage n).verts
  exact ⟨N, hN⟩

end IHist

/-- Mutual cofinality of two histories. -/
def CofinalEq (H H' : IHist b) : Prop :=
  (∀ n, ∃ m, Sub (H.stage n) (H'.stage m)) ∧ (∀ m, ∃ n, Sub (H'.stage m) (H.stage n))

/-- **All exhaustive histories are cofinally equivalent** (a single class). -/
theorem cofinalEq_all (H H' : IHist b) : CofinalEq H H' := ⟨H.cofinal H', H'.cofinal H⟩

/-- Exhaustive histories have the same union (the whole tree). -/
theorem same_union (H H' : IHist b) (v : Word (Child b)) :
    (∃ n, InL v (H.stage n).verts) ↔ (∃ n, InL v (H'.stage n).verts) :=
  ⟨fun _ => H'.exhaust v, fun _ => H.exhaust v⟩

/-! ## Concrete exhaustive histories -/

/-- The level-by-level history `T_n = ` full Word.depth-`n` subtree. -/
def levelHist (b : TreeN) : IHist b where
  stage := Tfull b
  mono := fun n _ hx => Tfull_nested (TreeN.le_of_lt (TreeN.lt_succ_self n)) hx
  exhaust := fun v => ⟨Word.depth v, level_mem_Tfull (Word.depth v) rfl⟩

/-- The shifted level history `T'_n = T_{n+1}`. -/
def shiftHist (b : TreeN) : IHist b where
  stage := fun n => Tfull b (TreeN.succ n)
  mono := fun n _ hx => Tfull_nested (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ n))) hx
  exhaust := fun v => ⟨Word.depth v, Tfull_nested (TreeN.le_of_lt (TreeN.lt_succ_self (Word.depth v)))
    (level_mem_Tfull (Word.depth v) rfl)⟩

theorem not_succ_le_zero (n : TreeN) : ¬ TreeN.PathLE (TreeN.succ n) TreeN.zero := fun h =>
  TreeN.not_lt_zero n (TreeN.lt_of_succ_le h)

theorem child_mem_Tfull_iff (c : Child b) (n : TreeN) :
    InL (c :: []) (Tfull b n).verts ↔ TreeN.PathLE TreeN.one n := Tfull_mem n (c :: [])

/-- **Distinct histories with the same union**: the level and shifted histories differ (already
at stage `0`) although both exhaust the tree and are cofinally equivalent. -/
theorem level_ne_shift (c : Child b) : (levelHist b).stage ≠ (shiftHist b).stage := fun e => by
  have h' : Tfull b TreeN.zero = Tfull b (TreeN.succ TreeN.zero) := congrFun e TreeN.zero
  have h1 : InL (c :: []) (Tfull b (TreeN.succ TreeN.zero)).verts :=
    (child_mem_Tfull_iff c _).mpr (TreeN.le_refl _)
  have h2 : InL (c :: []) (Tfull b TreeN.zero).verts := by rw [h']; exact h1
  exact not_succ_le_zero TreeN.zero ((child_mem_Tfull_iff c _).mp h2)

/-! ## Local stabilization -/

/-- **Local stabilization**: at every center the induced local selection is eventually the full
child set. -/
theorem IHist.local_stabilizes (H : IHist b) (v : Word (Child b)) :
    ∃ N, ∀ n, TreeN.PathLE N n → localSel (H.stage n) v = fun _ => true := by
  obtain ⟨N, hN⟩ := H.eventually_list (mapL (fun c => c :: v) (Child.enum b))
  refine ⟨N, fun n hn => funext fun c => ?_⟩
  exact memB_true (H.mono_le hn _ (hN _ (inL_mapL (fun c => c :: v) (Child.mem_enum b c))))

/-- Partial sums of the historical commutators of a `TreeN`-indexed selection sequence. -/
def locSig (A : TreeN → Sel b) : TreeN → Op b
  | [] => fun _ _ => 𝟘
  | UnitChild.only :: n => fun u w => locSig A n u w + comm (respR (A (UnitChild.only :: n))) (respR (A n)) u w

/-- **Stabilization of the local observable**: once the selections are constant, the partial
sums are constant. -/
theorem locSig_stable (A : TreeN → Sel b) (N : TreeN) (hA : ∀ n, TreeN.PathLE N n → A n = A N) :
    (k : TreeN) → ∀ u w, locSig A (N + k) u w = locSig A N u w
  | [] => fun u w => by
    show locSig A (N + TreeN.zero) u w = _
    rw [TreeN.add_zero]
  | UnitChild.only :: k => fun u w => by
    show locSig A (N + TreeN.succ k) u w = _
    rw [TreeN.add_succ]
    show locSig A (N + k) u w + comm (respR (A (UnitChild.only :: (N + k)))) (respR (A (N + k))) u w = _
    rw [hA (UnitChild.only :: (N + k)) (TreeN.le_trans (TreeN.le_add N k) (TreeN.le_of_lt (TreeN.lt_succ_self _))),
      hA (N + k) (TreeN.le_add N k), comm_self, add_zero]
    exact locSig_stable A N hA k u w

/-- The induced root selections of an infinite history. -/
def rootSel (H : IHist b) (n : TreeN) : Sel b := localSel (H.stage n) []

/-- Every exhaustive history has an eventually constant root observable. -/
theorem rootSig_stabilizes (H : IHist b) :
    ∃ N, ∀ k u w, locSig (rootSel H) (N + k) u w = locSig (rootSel H) N u w := by
  obtain ⟨N, hN⟩ := H.local_stabilizes []
  exact ⟨N, locSig_stable (rootSel H) N (fun n hn => (hN n hn).trans (hN N (TreeN.le_refl N)).symm)⟩

/-! ## The level history: identically zero root observable -/

theorem level_rootSel_zero (c : Child b) : rootSel (levelHist b) [] c = false := by
  show memB (c :: []) (Tfull b TreeN.zero).verts = false
  exact memB_false fun h => not_succ_le_zero TreeN.zero ((child_mem_Tfull_iff c TreeN.zero).mp h)

theorem level_rootSel_succ (n : TreeN) (c : Child b) : rootSel (levelHist b) (UnitChild.only :: n) c = true := by
  show memB (c :: []) (Tfull b (TreeN.succ n)).verts = true
  exact memB_true ((child_mem_Tfull_iff c (TreeN.succ n)).mpr (TreeN.succ_le_of_lt (TreeN.zero_lt_succ n)))

/-- **The level history induces the zero root observable at every stage.** -/
theorem level_locSig_zero : (n : TreeN) → ∀ u w, locSig (rootSel (levelHist b)) n u w = 𝟘
  | [] => fun _ _ => rfl
  | [UnitChild.only] => fun u w => by
    show locSig _ [] u w + comm (respR (rootSel (levelHist b) [UnitChild.only]))
      (respR (rootSel (levelHist b) [])) u w = 𝟘
    rw [level_locSig_zero [] u w, zero_add]
    exact comm_zero_right (respR_empty _ level_rootSel_zero) u w
  | UnitChild.only :: UnitChild.only :: n => fun u w => by
    show locSig _ (UnitChild.only :: n) u w + comm (respR (rootSel (levelHist b) (UnitChild.only :: UnitChild.only :: n)))
      (respR (rootSel (levelHist b) (UnitChild.only :: n))) u w = 𝟘
    rw [level_locSig_zero (UnitChild.only :: n) u w, zero_add,
      show rootSel (levelHist b) (UnitChild.only :: UnitChild.only :: n) = fun _ => true from
        funext (level_rootSel_succ (UnitChild.only :: n)),
      show rootSel (levelHist b) (UnitChild.only :: n) = fun _ => true from funext (level_rootSel_succ n)]
    exact comm_self _ u w

/-! ## A perturbed exhaustive history -/

theorem root_child_adm (c : Child b) : SchedAdm [] [(([] : Word (Child b)), c)] :=
  ⟨Or.inl rfl, fun h => by
    cases h with
    | inl e => exact nomatch e
    | inr h => exact h.elim, trivial⟩

/-- The root together with the single child `c`. -/
def rootChild (c : Child b) : FTree b := schedTree [] [([], c)] (root_child_adm c)

/-- Stages of the perturbed history: `T_0`, then `{root, c}`, then `T_1, T_2, …`. -/
def pertStage (c : Child b) : TreeN → FTree b
  | [] => Tfull b TreeN.zero
  | [_] => rootChild c
  | _ :: _ :: n => Tfull b (TreeN.succ n)

theorem Word.depth_le_one_of_rootChild (c : Child b) {x : Word (Child b)} (hx : InL x (rootChild c).verts) :
    TreeN.PathLE (Word.depth x) TreeN.one := by
  rcases hx with h | h | h
  · rw [h]; exact TreeN.le_refl _
  · rw [h]; exact TreeN.zero_le _
  · exact h.elim

theorem pert_mono (c : Child b) (n : TreeN) : Sub (pertStage c n) (pertStage c (TreeN.succ n)) := by
  match n with
  | [] =>
    intro x hx
    have hx' : TreeN.PathLE (Word.depth x) TreeN.zero := (Tfull_mem _ x).mp hx
    have hx0 : x = [] := Ground.depth_eq_zero (TreeN.le_antisymm hx' (TreeN.zero_le _))
    rw [hx0]
    exact Or.inr (Or.inl rfl)
  | [_] =>
    intro x hx
    exact (Tfull_mem _ x).mpr (Word.depth_le_one_of_rootChild c hx)
  | _ :: _ :: n =>
    intro x hx
    exact Tfull_nested (TreeN.le_of_lt (TreeN.lt_succ_self _)) hx

/-- The perturbed exhaustive history. -/
def pertHist (c : Child b) : IHist b where
  stage := pertStage c
  mono := pert_mono c
  exhaust := fun v => ⟨TreeN.succ (TreeN.succ (Word.depth v)),
    Tfull_nested (TreeN.le_of_lt (TreeN.lt_succ_self (Word.depth v))) (level_mem_Tfull (Word.depth v) rfl)⟩

theorem pert_rootSel_one (c : Child b) : rootSel (pertHist c) [UnitChild.only] = single c := funext fun c' => by
  show memB (c' :: []) (vertsOf [] [([], c)]) = single c c'
  cases Child.decEq c' c with
  | isTrue e => rw [e, single_self]; exact memB_true (Or.inl rfl)
  | isFalse n =>
    rw [single_ne n]
    refine memB_false fun h => ?_
    rcases h with h | h | h
    · exact n (List.cons.inj h).1
    · exact nomatch h
    · exact h.elim

theorem pert_rootSel_zero (c : Child b) (c' : Child b) : rootSel (pertHist c) [] c' = false :=
  level_rootSel_zero c'

theorem pert_rootSel_ge (c : Child b) (n : TreeN) :
    rootSel (pertHist c) (UnitChild.only :: UnitChild.only :: n) = fun _ => true :=
  funext fun c' => level_rootSel_succ n c'

/-- **Value of the perturbed root observable**: `Σ_{n+2} = [R_all, R_{c}]` for every `n`. -/
theorem pert_locSig_value (c : Child b) : (n : TreeN) → ∀ u w,
    locSig (rootSel (pertHist c)) (UnitChild.only :: UnitChild.only :: n) u w =
      comm (respR (fun _ => true)) (respR (single c)) u w
  | [] => fun u w => by
    show (𝟘 + comm (respR (rootSel (pertHist c) [UnitChild.only])) (respR (rootSel (pertHist c) [])) u w) +
      comm (respR (rootSel (pertHist c) [UnitChild.only, UnitChild.only]))
        (respR (rootSel (pertHist c) [UnitChild.only])) u w = _
    rw [comm_zero_right (respR_empty _ (pert_rootSel_zero c)) u w, zero_add, zero_add,
      pert_rootSel_ge c [], pert_rootSel_one]
  | UnitChild.only :: n => fun u w => by
    show locSig _ (UnitChild.only :: UnitChild.only :: n) u w +
      comm (respR (rootSel (pertHist c) (UnitChild.only :: UnitChild.only :: UnitChild.only :: n)))
        (respR (rootSel (pertHist c) (UnitChild.only :: UnitChild.only :: n))) u w = _
    rw [pert_locSig_value c n u w, pert_rootSel_ge c (UnitChild.only :: n), pert_rootSel_ge c n, comm_self,
      add_zero]

/-- `[R_all, R_{c}] ≠ 0` as soon as there is a second child `d ≠ c` (entry `(e_d, e_c) = 1`). -/
theorem pert_locSig_nonzero {c d : Child b} (hcd : d ≠ c) (n : TreeN) :
    locSig (rootSel (pertHist c)) (UnitChild.only :: UnitChild.only :: n) (LV.leaf d) (LV.leaf c) ≠ 𝟘 := by
  rw [pert_locSig_value, comm_respR_wedge]
  show ind true * ind (single c c) + -(ind (single c d) * ind true) ≠ 𝟘
  rw [single_self, single_ne hcd]
  show (𝟙 : QStar) * 𝟙 + -(𝟘 * 𝟙) ≠ 𝟘
  rw [mul_one, zero_mul, sub_zero']
  exact one_ne_zero'

/-- **History dependence of a stabilized local observable** (`b ≥ 2`): the level history and the
perturbed history are both exhaustive and cofinally equivalent, yet their stabilized root
observables differ at every stage `n ≥ 2`. -/
theorem stabilized_observable_history_dependent {c d : Child b} (hcd : d ≠ c) :
    CofinalEq (levelHist b) (pertHist c) ∧
      ∀ n, locSig (rootSel (levelHist b)) (UnitChild.only :: UnitChild.only :: n) (LV.leaf d) (LV.leaf c) ≠
        locSig (rootSel (pertHist c)) (UnitChild.only :: UnitChild.only :: n) (LV.leaf d) (LV.leaf c) :=
  ⟨cofinalEq_all _ _, fun n e => pert_locSig_nonzero hcd n (by rw [← e, level_locSig_zero])⟩

end LocalStar
end
