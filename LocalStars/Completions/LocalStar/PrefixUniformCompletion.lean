module

public import BoundaryTopology.TopologicalObstructions
public import TreeAnalysis.CompletenessScope

@[expose] public section

/-!
# Task 30 — prefix-uniform completeness and constructive compactness of ray spaces

All statements concern the existing ray carrier `Ray α = TreeN → α` with the existing prefix
entourages `Agree n` and the existing prefix topology `Ray.prefixTopology α`; no second ray
carrier is introduced.

**Prefix-uniform completeness (P1–P6, S1).**
* `RayCauchyMod s μ` — for every precision `k`, all terms beyond `μ k` agree on their first `k`
  letters (a supplied modulus `μ`, arbitrary: not assumed monotone);
* `modLimit s μ i := s (μ (i+1)) i` — the limit ray, built from finitely many letters of the
  sequence by primitive evaluation (no choice);
* `modLimit_agree` (P2), `rayLimit_unique` (P3), `modLimit_indep` (P4: two valid moduli give the
  same ray), `coherent_cauchyMod` / `modLimit_coherent` (P5: the existing `coherentLimit` is the
  special case `μ = id`, definitionally);
* `RayCauchy s` — the modulus-free (propositional) Cauchy condition; `rayLimit_of_choice` — under
  the existing countable-choice principle `TreeR.ChoiceNN` it has a limit (P6: the only missing
  datum is the modulus; the limit construction itself is choice-free);
* `rayConverges_iff_open` — prefix-uniform convergence is exactly convergence in the prefix
  topology.

**Arity cases.**  `ray_b0_empty` — for `b = 0` there is no ray (the boundary is empty);
`fan_b1` — for `b = 1` the fan principle holds outright (one ray).

**Constructive compactness (S4).**  `FanPrinciple α` — every bar (a predicate on finite words met
by every ray) is uniformly bounded.  For an alphabet enumerated by a list and inhabited,
`compact_iff_fan` — the whole prefix-topology boundary is `Topology.Compact` **iff** the fan
principle holds.  Both directions are constructive; the bar and the cover are arbitrary
propositions (no decidability is assumed) and the finite subcover is extracted by finite choice
along an explicit list of words.  Neither side is claimed provable or refutable for `b ≥ 2`.
-/

open TreeN ListOps Word Ray

namespace RayUniform

variable {α : Type}

/-! ## Prefix-uniform Cauchy sequences with a supplied modulus -/

/-- **Prefix-uniform Cauchy condition with an explicit modulus.** -/
def RayCauchyMod (s : TreeN → Ray α) (μ : TreeN → TreeN) : Prop :=
  ∀ k m n, PathLE (μ k) m → PathLE (μ k) n → Agree k (s m) (s n)

/-- **The limit ray** of a modulated prefix-Cauchy sequence. -/
def modLimit (s : TreeN → Ray α) (μ : TreeN → TreeN) : Ray α := fun i => s (μ (succ i)) i

/-- Prefix-uniform convergence of a sequence of rays to a ray. -/
def RayConverges (s : TreeN → Ray α) (L : Ray α) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ n, PathLE N n → Agree k L (s n)

/-- **P2. The limit agrees with all sufficiently late terms**, at every precision. -/
theorem modLimit_agree {s : TreeN → Ray α} {μ : TreeN → TreeN} (h : RayCauchyMod s μ) (k n : TreeN)
    (hn : PathLE (μ k) n) : Agree k (modLimit s μ) (s n) := by
  apply agree_of_pointwise
  intro i hi
  show s (μ (succ i)) i = s n i
  let m := maxN (μ (succ i)) (μ k)
  have h1 := pointwise_of_agree (h (succ i) (μ (succ i)) m (TreeN.le_refl _) (le_maxN_left _ _)) i
    (lt_succ_self i)
  have h2 := pointwise_of_agree (h k m n (le_maxN_right _ _) hn) i hi
  exact h1.trans h2

/-- **P1/P2.** The constructed ray is a prefix-uniform limit. -/
theorem modLimit_converges {s : TreeN → Ray α} {μ : TreeN → TreeN} (h : RayCauchyMod s μ) :
    RayConverges s (modLimit s μ) := fun k => ⟨μ k, fun n hn => modLimit_agree h k n hn⟩

/-- **P3. Uniqueness of prefix-uniform limits.** -/
theorem rayLimit_unique {s : TreeN → Ray α} {L L' : Ray α} (h : RayConverges s L)
    (h' : RayConverges s L') : L = L' := by
  apply eq_of_agree_all
  intro k
  obtain ⟨N, hN⟩ := h k
  obtain ⟨N', hN'⟩ := h' k
  exact agree_trans (hN (maxN N N') (le_maxN_left _ _))
    (agree_symm (hN' (maxN N N') (le_maxN_right _ _)))

/-- **P4. Independence of the chosen valid modulus.** -/
theorem modLimit_indep {s : TreeN → Ray α} {μ ν : TreeN → TreeN} (hμ : RayCauchyMod s μ)
    (hν : RayCauchyMod s ν) : modLimit s μ = modLimit s ν :=
  rayLimit_unique (modLimit_converges hμ) (modLimit_converges hν)

/-- **P5.** Prefix-coherent sequences are Cauchy with the identity modulus. -/
theorem coherent_cauchyMod {s : TreeN → Ray α} (h : PrefixCoherent s) :
    RayCauchyMod s (fun k => k) := by
  intro k m n hm hn
  obtain ⟨d, hd⟩ := exists_of_le hm
  obtain ⟨d', hd'⟩ := exists_of_le hn
  have h1 := coherent_agree_le h k d
  have h2 := coherent_agree_le h k d'
  rw [← hd] at h1
  rw [← hd'] at h2
  exact agree_trans (agree_symm h1) h2

/-- **P5.** The existing `coherentLimit` is `modLimit` for the identity modulus (definitionally). -/
theorem modLimit_coherent (s : TreeN → Ray α) : modLimit s (fun k => k) = coherentLimit s := rfl

/-- **P5.** Compatibility: for a prefix-coherent sequence and *any* valid modulus, the limit is the
existing `coherentLimit`. -/
theorem modLimit_eq_coherentLimit {s : TreeN → Ray α} (h : PrefixCoherent s) {μ : TreeN → TreeN}
    (hμ : RayCauchyMod s μ) : modLimit s μ = coherentLimit s :=
  modLimit_indep hμ (coherent_cauchyMod h)

/-! ## The modulus-free condition -/

/-- **Prefix-uniform Cauchy condition without a modulus** (a `Prop`-level tail index for every
precision). -/
def RayCauchy (s : TreeN → Ray α) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ m n, PathLE N m → PathLE N n → Agree k (s m) (s n)

theorem rayCauchy_of_mod {s : TreeN → Ray α} {μ : TreeN → TreeN} (h : RayCauchyMod s μ) :
    RayCauchy s := fun k => ⟨μ k, h k⟩

theorem rayCauchy_of_converges {s : TreeN → Ray α} {L : Ray α} (h : RayConverges s L) :
    RayCauchy s := fun k => by
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun m n hm hn => agree_trans (agree_symm (hN m hm)) (hN n hn)⟩

/-- **P6.** Under the existing countable choice principle `TreeR.ChoiceNN`, a modulus can be
selected, and the modulus-free Cauchy sequence converges.  Without it, only the modulus is
missing: the limit construction `modLimit` uses no choice. -/
theorem rayLimit_of_choice (hc : TreeR.ChoiceNN) {s : TreeN → Ray α} (h : RayCauchy s) :
    ∃ L, RayConverges s L := by
  obtain ⟨μ, hμ⟩ := hc _ h
  exact ⟨modLimit s μ, modLimit_converges (fun k m n hm hn => hμ k m n hm hn)⟩

/-- A supplied modulus suffices for convergence (no choice).  The converse — extracting a modulus
*function* from a merely propositional limit — is not claimed. -/
theorem converges_of_exists_mod (s : TreeN → Ray α) :
    (∃ μ, RayCauchyMod s μ) → ∃ L, RayConverges s L
  | ⟨μ, hμ⟩ => ⟨modLimit s μ, modLimit_converges hμ⟩

/-- **Prefix-uniform convergence is topological convergence** in the prefix topology. -/
theorem rayConverges_iff_open (s : TreeN → Ray α) (L : Ray α) :
    RayConverges s L ↔
      ∀ U : Ray α → Prop, PrefixOpen U → U L → ∃ N : TreeN, ∀ n, PathLE N n → U (s n) := by
  constructor
  · intro h U hU hL
    obtain ⟨m, hm⟩ := hU L hL
    obtain ⟨N, hN⟩ := h m
    exact ⟨N, fun n hn => hm (s n) (agree_symm (hN n hn))⟩
  · intro h k
    obtain ⟨N, hN⟩ := h (Cyl (prefixAt L k)) (cyl_open _) (cyl_prefixAt L k)
    exact ⟨N, fun n hn => agree_symm (agree_of_cyl_prefixAt (hN n hn))⟩

/-! ## Arity cases -/

/-- **`b = 0`: the boundary is empty** (a ray would need a child symbol at position `0`). -/
theorem ray_b0_empty (r : Ray (Child TreeN.zero)) : False := Child.zero_empty (r TreeN.zero)

/-! ## The fan principle and compactness -/

/-- **The fan principle** for the alphabet `α`: every bar (a property of finite words met by a
prefix of every ray) is met below a uniform length. -/
def FanPrinciple (α : Type) : Prop :=
  ∀ B : Word α → Prop, (∀ r : Ray α, ∃ n, B (prefixAt r n)) →
    ∃ N : TreeN, ∀ r : Ray α, ∃ n, PathLE n N ∧ B (prefixAt r n)

/-- `b = 1`: the fan principle holds (the boundary is a single ray). -/
theorem fan_b1 : FanPrinciple (Child TreeN.one) := by
  intro B hB
  obtain ⟨r0, hr0⟩ := Ray.unary_singleton
  obtain ⟨n, hn⟩ := hB r0
  exact ⟨n, fun r => ⟨n, TreeN.le_refl n, by rw [hr0 r]; exact hn⟩⟩

/-- Maximal depth along a list of indexed words. -/
def depthMax {ι : Type} (w : ι → Word α) : List ι → TreeN
  | [] => TreeN.zero
  | i :: l => maxN (depth (w i)) (depthMax w l)

theorem le_depthMax {ι : Type} (w : ι → Word α) {i : ι} :
    {l : List ι} → InL i l → PathLE (depth (w i)) (depthMax w l)
  | _ :: _, Or.inl e => by rw [e]; exact le_maxN_left _ _
  | _ :: _, Or.inr h => le_trans (le_depthMax w h) (le_maxN_right _ _)

/-- **Compactness implies the fan principle** (no hypothesis on the alphabet). -/
theorem fan_of_compact (h : (prefixTopology α).Compact (fun _ => True)) : FanPrinciple α := by
  intro B hB
  obtain ⟨l, hl⟩ := h { w : Word α // B w } (fun i => Cyl i.1) (fun i => cyl_open i.1)
    (fun r _ => match hB r with
      | ⟨n, hn⟩ => ⟨⟨prefixAt r n, hn⟩, cyl_prefixAt r n⟩)
  refine ⟨depthMax (fun i : { w : Word α // B w } => i.1) l, fun r => ?_⟩
  obtain ⟨i, hi, hr⟩ := hl r True.intro
  refine ⟨depth i.1, le_depthMax _ hi, ?_⟩
  have e : prefixAt r (depth i.1) = i.1 := hr
  rw [e]
  exact i.2

/-- Prepending every letter of a list to a word. -/
def consAll : List α → Word α → List (Word α)
  | [], _ => []
  | a :: l, w => (a :: w) :: consAll l w

/-- All one-letter extensions of a list of words. -/
def extendAll (enum : List α) : List (Word α) → List (Word α)
  | [] => []
  | w :: ws => appL (consAll enum w) (extendAll enum ws)

/-- All words of length `n` over the enumerated alphabet. -/
def allWords (enum : List α) : TreeN → List (Word α)
  | [] => [[]]
  | _ :: n => extendAll enum (allWords enum n)

theorem mem_consAll {enum : List α} {a : α} (ha : InL a enum) (w : Word α) :
    InL (a :: w) (consAll enum w) := by
  induction enum with
  | nil => exact ha.elim
  | cons x l ih =>
    cases ha with
    | inl e => rw [e]; exact Or.inl rfl
    | inr h => exact Or.inr (ih h)

theorem consAll_depth {enum : List α} {w x : Word α} (hx : InL x (consAll enum w)) :
    depth x = succ (depth w) := by
  induction enum with
  | nil => exact hx.elim
  | cons a l ih =>
    cases hx with
    | inl e => rw [e]; rfl
    | inr h => exact ih h

theorem inL_appL_or {l m : List α} {x : α} (h : InL x (appL l m)) : InL x l ∨ InL x m := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr h' =>
      cases ih h' with
      | inl h1 => exact Or.inl (Or.inr h1)
      | inr h2 => exact Or.inr h2

theorem mem_extendAll {enum : List α} {a : α} (ha : InL a enum) {w : Word α} :
    {ws : List (Word α)} → InL w ws → InL (a :: w) (extendAll enum ws)
  | _ :: _, Or.inl e => by rw [← e]; exact inL_appL_left _ (mem_consAll ha w)
  | _ :: _, Or.inr h => inL_appL_right _ (mem_extendAll ha h)

theorem extendAll_depth {enum : List α} {n : TreeN} :
    {ws : List (Word α)} → (∀ w, InL w ws → depth w = n) →
      ∀ x, InL x (extendAll enum ws) → depth x = succ n
  | [], _, _, hx => hx.elim
  | w :: ws, h, x, hx => by
    cases inL_appL_or hx with
    | inl h1 => rw [consAll_depth h1, h w (Or.inl rfl)]
    | inr h2 => exact extendAll_depth (fun v hv => h v (Or.inr hv)) x h2

theorem allWords_depth (enum : List α) : (n : TreeN) → ∀ x, InL x (allWords enum n) → depth x = n
  | [], x, hx => by
    cases hx with
    | inl e => rw [e]; rfl
    | inr h => exact h.elim
  | c :: n, x, hx => by
    cases c
    exact extendAll_depth (allWords_depth enum n) x hx

theorem prefixAt_mem_allWords {enum : List α} (henum : ∀ a, InL a enum) (r : Ray α) :
    (n : TreeN) → InL (prefixAt r n) (allWords enum n)
  | [] => Or.inl rfl
  | c :: n => by
    cases c
    exact mem_extendAll (henum (r n)) (prefixAt_mem_allWords henum r n)

/-- Finite choice along an explicit list. -/
theorem list_choice {β ι : Type} (P : β → ι → Prop) :
    (l : List β) → (∀ x, InL x l → ∃ i, P x i) → ∃ L : List ι, ∀ x, InL x l → ∃ i, InL i L ∧ P x i
  | [], _ => ⟨[], fun _ h => h.elim⟩
  | x :: l, h => by
    obtain ⟨i, hi⟩ := h x (Or.inl rfl)
    obtain ⟨L, hL⟩ := list_choice P l (fun y hy => h y (Or.inr hy))
    refine ⟨i :: L, fun y hy => ?_⟩
    cases hy with
    | inl e => rw [e]; exact ⟨i, Or.inl rfl, hi⟩
    | inr hy' =>
      obtain ⟨j, hj, hP⟩ := hL y hy'
      exact ⟨j, Or.inr hj, hP⟩

/-- **The fan principle implies compactness** of the whole boundary, for an alphabet enumerated by
an explicit list and inhabited by `a0`. -/
theorem compact_of_fan (enum : List α) (henum : ∀ a, InL a enum) (a0 : α) (hfan : FanPrinciple α) :
    (prefixTopology α).Compact (fun _ => True) := by
  intro ι F hF hcov
  obtain ⟨N, hN⟩ := hfan (fun w => ∃ i, ∀ r', Cyl w r' → F i r') (fun r => by
    obtain ⟨i, hi⟩ := hcov r True.intro
    obtain ⟨n, hn⟩ := hF i r hi
    exact ⟨n, i, fun r' hr' => hn r' (agree_of_cyl_prefixAt hr')⟩)
  obtain ⟨L, hL⟩ := list_choice (fun w i => ∀ r', Cyl w r' → F i r') (allWords enum N) (by
    intro w hw
    have hdw := allWords_depth enum N w hw
    let t := rayOf (const a0) w
    obtain ⟨n, hnN, i, hi⟩ := hN t
    refine ⟨i, fun r' hr' => hi r' (cyl_prefixAt_of_agree ?_)⟩
    have h1 : Agree (depth w) r' t := hr'.trans (rayOf_cyl (const a0) w).symm
    rw [hdw] at h1
    exact agree_mono hnN h1)
  refine ⟨L, fun r _ => ?_⟩
  obtain ⟨i, hi, hP⟩ := hL (prefixAt r N) (prefixAt_mem_allWords henum r N)
  exact ⟨i, hi, hP r (cyl_prefixAt r N)⟩

/-- **S4. Exact characterization**: for an enumerated inhabited alphabet, compactness of the
prefix-topology boundary is equivalent to the fan principle. -/
theorem compact_iff_fan (enum : List α) (henum : ∀ a, InL a enum) (a0 : α) :
    (prefixTopology α).Compact (fun _ => True) ↔ FanPrinciple α :=
  ⟨fan_of_compact, compact_of_fan enum henum a0⟩

/-- **Finite arity**: for `b ≥ 1` (witness `c`), compactness of the arity-`b` boundary is
equivalent to the fan principle for `Child b`. -/
theorem compact_iff_fan_child {b : TreeN} (c : Child b) :
    (prefixTopology (Child b)).Compact (fun _ => True) ↔ FanPrinciple (Child b) :=
  compact_iff_fan (Child.enum b) (Child.mem_enum b) c

/-- `b = 1`: the boundary is compact (unconditionally). -/
theorem compact_b1 : (prefixTopology (Child TreeN.one)).Compact (fun _ => True) :=
  compact_of_fan (Child.enum TreeN.one) (Child.mem_enum TreeN.one)
    (Child.first (TreeN.zero_lt_succ TreeN.zero)) fan_b1

/-- `b = 0`: the (empty) boundary is compact. -/
theorem compact_b0 : (prefixTopology (Child TreeN.zero)).Compact (fun _ => True) :=
  fun _ _ _ _ => ⟨[], fun r _ => (ray_b0_empty r).elim⟩

end RayUniform

end
