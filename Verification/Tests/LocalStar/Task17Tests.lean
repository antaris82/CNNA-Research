module

public import LocalStar.ProvenanceReconstruction
public import LocalStar.ProvenanceTransfer
public import LocalStar.AlphabetDomains
public import LocalStar.NormalFormCompatibility
public import LocalStar.HistoryObservables
public import LocalStar.TerminalBoundary
public import LocalStar.AddressReconstruction
public import LocalStar.FreeTrace

@[expose] public section

/-!
# Task 17 — control examples

Concrete instances (arities zero, one, two and four; fractions zero, positive, negative,
nonreduced; sums and products; empty and nonempty boundaries; complete histories) of the
universal Task 17 statements.  They support and do not replace the universal theorems.
-/

open CSR CRing TField TOField FinSum ListOps Word TreeZ TriplePath

namespace LocalStar.Task17Tests

open TreeN (PathLT PathLE)
open Info WordPre NumPre NumRep RatNF Prov Alph AddrRec HistObs FTree

theorem q1_ne_q2 : q1 ≠ q2 := by decide

/-! ## Arity zero: the empty alphabet -/

theorem child_zero_empty : Child TreeN.zero → False := Child.zero_empty

/-- `b = 0`: no admissible triple, no rational value, no field structure on `TreeQ (Child 0)`. -/
theorem b0_degenerate :
    (TriplePath (Child TreeN.zero) → False) ∧ (TreeQ (Child TreeN.zero) → False) ∧
    (TField (TreeQ (Child TreeN.zero)) → False) :=
  ⟨triple_empty child_zero_empty, treeQ_empty child_zero_empty, no_field_empty child_zero_empty⟩

/-- `b = 0`: the homomorphism condition alone characterizes `pathSum`; `double = pathSum`. -/
theorem b0_double (w : Word (Child TreeN.zero)) : double w = pathSum w :=
  double_eq_pathSum_empty child_zero_empty w

/-! ## The one-letter alphabet -/

theorem unary_controls :
    (∃ x : TreeQ UnitChild, x = TreeQ.mk unaryTriple) ∧
    (∀ x : TreeQ UnitChild, canonQ x ≠ Frac.zero) ∧ (TwoLetters UnitChild → False) :=
  ⟨unary_inhabited, unary_canon_ne_zero, unary_not_twoLetters⟩

/-! ## Arity two -/

def c0 : Child TreeN.two := Child.first (TreeN.zero_lt_succ TreeN.one)
def c1 : Child TreeN.two := Child.second (TreeN.lt_succ_self TreeN.one)

theorem c0_ne_c1 : c0 ≠ c1 := Child.first_ne_second _ _

/-- The two children of arity two, as a designated ordered pair. -/
instance : TwoLetters (Child TreeN.two) := ⟨c0, c1, c0_ne_c1⟩

/-- The fixed-point-free swap of the two children. -/
def flip2 (x : Child TreeN.two) : Child TreeN.two := if x = c0 then c1 else c0

theorem flip2_c0 : flip2 c0 = c1 := ite_eq_left rfl

theorem flip2_c1 : flip2 c1 = c0 := ite_eq_right (fun e => c0_ne_c1 e.symm)

theorem flip2_free (x : Child TreeN.two) : flip2 x ≠ x := by
  rcases Child.two_cases x with h | h
  · have e : x = c0 := h
    rw [e, flip2_c0]
    exact fun e' => c0_ne_c1 e'.symm
  · have e : x = c1 := h
    rw [e, flip2_c1]
    exact c0_ne_c1

theorem flip2_injective : Function.Injective flip2 := by
  intro x y hxy
  rcases Child.two_cases x with h | h <;> rcases Child.two_cases y with h' | h'
  · exact h.trans h'.symm
  · have e1 : x = c0 := h
    have e2 : y = c1 := h'
    rw [e1, e2, flip2_c0, flip2_c1] at hxy
    exact absurd hxy.symm c0_ne_c1
  · have e1 : x = c1 := h
    have e2 : y = c0 := h'
    rw [e1, e2, flip2_c0, flip2_c1] at hxy
    exact absurd hxy c0_ne_c1
  · exact h.trans h'.symm

/-- `b = 2`: no equivariant section of `TreeQ.mk` under the child swap, although an explicit
non-equivariant section exists. -/
theorem b2_no_equivariant_section :
    (¬ ∃ s : TreeQ (Child TreeN.two) → TriplePath (Child TreeN.two),
      (∀ x, TreeQ.mk (s x) = x) ∧ ∀ x, s x = mapA flip2 flip2_injective (s x)) ∧
    (∀ x : TreeQ (Child TreeN.two), forget (sectionQ x) = x) :=
  ⟨no_equivariant_section flip2 flip2_injective flip2_free (TreeQ.ofF Frac.zero),
    forget_sectionQ⟩

/-- `b = 2`: forgetting provenance loses the source. -/
theorem b2_forget_not_injective : ¬ Function.Injective (forget (α := Child TreeN.two)) :=
  forget_not_injective

/-- `b = 2`: `(cq, prefixObs one)` is injective on `depth P1 ≤ 1`.  This is a corollary of the
prefix-only statement `b2_prefix_only`; the canonical value is redundant there. -/
theorem b2_reconstruct :
    InjOn (fun t : TriplePath (Child TreeN.two) => PathLE (depth t.p1) TreeN.one)
      (pairMap cq (prefixObs TreeN.one)) :=
  reconstruct_from_canon_prefix TreeN.one

/-- `b = 2`: the prefix data alone (no canonical value) are injective on `depth P1 ≤ 1`. -/
theorem b2_prefix_only :
    InjOn (fun t : TriplePath (Child TreeN.two) => PathLE (depth t.p1) TreeN.one)
      (prefixObs TreeN.one) :=
  prefixObs_injOn_depth_le TreeN.one

/-- `b = 2`, `k = 2`: on `depth P1 ≤ 2` the canonical value does not refine the prefix fibers. -/
theorem b2_canon_redundant (t t' : TriplePath (Child TreeN.two))
    (ht : PathLE (depth t.p1) TreeN.two) (ht' : PathLE (depth t'.p1) TreeN.two) :
    prefixObs TreeN.two t = prefixObs TreeN.two t' ↔
      pairMap cq (prefixObs TreeN.two) t = pairMap cq (prefixObs TreeN.two) t' :=
  canon_redundant_on_depth_le TreeN.two ht ht'

/-- `b = 2`: `prefixObs one` is not globally injective, and its collision leaves `D_one`. -/
theorem b2_prefix_global :
    ¬ Function.Injective (prefixObs (α := Child TreeN.two) TreeN.one) ∧
    ∃ t t' : TriplePath (Child TreeN.two), prefixObs TreeN.one t = prefixObs TreeN.one t' ∧
      PathLE (depth t.p1) TreeN.one ∧ ¬ PathLE (depth t'.p1) TreeN.one ∧ t ≠ t' :=
  ⟨prefixObs_not_injective c0_ne_c1, prefix_needs_value_outside c0_ne_c1⟩

/-- `b = 2`, `k = 1`: the depth-two collision of `(cq, prefixObs one)` has both witnesses at
depth two. -/
theorem b2_prefix_insufficient :
    ∃ t t' : TriplePath (Child TreeN.two),
      pairMap cq (prefixObs TreeN.one) t = pairMap cq (prefixObs TreeN.one) t' ∧
      depth t.p1 = TreeN.succ TreeN.one ∧ depth t'.p1 = TreeN.succ TreeN.one ∧ t ≠ t' :=
  prefix_insufficient_same_domain TreeN.one c0_ne_c1

/-- `b = 1` (one letter) and `b = 2`: on the unary branch of a letter, `cq` strictly refines
`(P2, P3)`. -/
theorem branch_refines_b1_b2 :
    (InjOn (OnBranch UnitChild.only) (pairMap cq (fun t : TriplePath UnitChild => (t.p2, t.p3))) ∧
      ¬ InjOn (OnBranch UnitChild.only) (fun t : TriplePath UnitChild => (t.p2, t.p3))) ∧
    (InjOn (OnBranch c1)
        (pairMap cq (fun t : TriplePath (Child TreeN.two) => (t.p2, t.p3))) ∧
      ¬ InjOn (OnBranch c1) (fun t : TriplePath (Child TreeN.two) => (t.p2, t.p3))) :=
  ⟨branch_canon_strictly_refines _, branch_canon_strictly_refines _⟩

/-- `b = 2`: the hypotheses of the length reconstruction are necessary. -/
theorem b2_length_witnesses :
    pathSum (tZ1 (TwoLetters.ne (α := Child TreeN.two))).p3 ≠
      pathSum (tZ2 (TwoLetters.ne (α := Child TreeN.two))).p3 ∧
    pathSum (tN1 (TwoLetters.ne (α := Child TreeN.two))).p2 ≠
      pathSum (tN2 (TwoLetters.ne (α := Child TreeN.two))).p2 :=
  ⟨(len3_hyp_necessary _).2.2.2.2, (len2_hyp_necessary _).2.2.2.2⟩

/-- `b = 2`: the field operations do not depend on the order of the designated letters. -/
theorem b2_letters_indep (x y : TreeQ (Child TreeN.two)) :
    @TreeQ.addQ _ ⟨TwoLetters.l0, TwoLetters.l1, TwoLetters.ne⟩ x y =
      @TreeQ.addQ _ ⟨TwoLetters.l1, TwoLetters.l0, fun e => TwoLetters.ne e.symm⟩ x y :=
  addQ_letters_indep _ _ x y

/-- `b = 2`: the root-side prefix of depth one does not determine a depth-two word. -/
theorem b2_rootPrefix :
    rootPrefix TreeN.one ([TwoLetters.l0, TwoLetters.l0] : Word (Child TreeN.two)) =
      rootPrefix TreeN.one [TwoLetters.l1, TwoLetters.l0] :=
  (rootPrefix_insufficient TreeN.one (TwoLetters.ne (α := Child TreeN.two))).2.1

/-! ## Arity four -/

/-- `b = 4`: canonical values do not determine addresses. -/
theorem b4_canon_not_address :
    ∃ t t' : TriplePath (Child four), canonQ (TreeQ.mk t) = canonQ (TreeQ.mk t') ∧ t.p1 ≠ t'.p1 :=
  canon_eq_not_source_eq q1_ne_q2

/-- `b = 4`: the five weaker historical observables agree on two complete orders. -/
theorem b4_weak_history :
    weakObs Word.root Zorn.ordId = weakObs Word.root ZornPre.ordAlt ∧ Zorn.ordId ≠ ZornPre.ordAlt :=
  weak_observables_agree Word.root

/-- `b = 4`: the provenance transport along an injective relabelling keeps the canonical value. -/
theorem b4_transport (σ : Child four → Child four) (hσ : Function.Injective σ)
    (p : ProvQ (Child four)) : canon (mapProv σ hσ p) = canon p :=
  canon_mapProv σ hσ p

/-! ## Normal-form controls -/

def fr (n : TreeZ) (d : TreeN) (h : PathLT TreeN.zero d) : Frac := ⟨n, d, h⟩

/-- Zero: `0/3 ↦ 0/1`. -/
theorem nf_zero_ctrl : (RatNF.nf (fr 𝟘 (TreeN.succ TreeN.two) (TreeN.zero_lt_succ _))).num = 𝟘 ∧
    (RatNF.nf (fr 𝟘 (TreeN.succ TreeN.two) (TreeN.zero_lt_succ _))).den = TreeN.one := by
  decide +kernel

/-- Negative: `−4/6 ↦ −2/3`. -/
theorem nf_neg_ctrl :
    (RatNF.nf (fr (-ofN (TreeN.two * TreeN.two)) (TreeN.two + TreeN.two * TreeN.two)
      (TreeN.zero_lt_succ _))).num = -ofN TreeN.two ∧
    (RatNF.nf (fr (-ofN (TreeN.two * TreeN.two)) (TreeN.two + TreeN.two * TreeN.two)
      (TreeN.zero_lt_succ _))).den = TreeN.succ TreeN.two := by
  decide +kernel

/-- Addition: `1/2 + 1/2 = 4/4 ↦ 1/1` (sum of normal forms, not itself normal). -/
theorem nf_add_ctrl : (RatNF.nf (Frac.add half half)).num = 𝟙 ∧ (RatNF.nf (Frac.add half half)).den = TreeN.one := by
  decide +kernel

/-- Multiplication: `2/3 · 3/4 = 6/12 ↦ 1/2`. -/
theorem nf_mul_ctrl :
    (RatNF.nf (Frac.mul (fr (ofN TreeN.two) (TreeN.succ TreeN.two) (TreeN.zero_lt_succ _))
      (fr (ofN (TreeN.succ TreeN.two)) (TreeN.two * TreeN.two) (TreeN.zero_lt_succ _)))).num = 𝟙 ∧
    (RatNF.nf (Frac.mul (fr (ofN TreeN.two) (TreeN.succ TreeN.two) (TreeN.zero_lt_succ _))
      (fr (ofN (TreeN.succ TreeN.two)) (TreeN.two * TreeN.two) (TreeN.zero_lt_succ _)))).den =
        TreeN.two := by
  decide +kernel

/-- Coprimality control: `1/2` is a normal form, hence `|1|` and `2` are coprime; `2/2` is not. -/
theorem coprime_ctrl : CoprimeN (absN half.num) half.den ∧ ¬ CoprimeN (absN twoTwo.num) twoTwo.den :=
  ⟨(isNF_iff_coprime half).mp half_isNF, fun h => twoTwo_not_isNF ((isNF_iff_coprime twoTwo).mpr h)⟩

/-! ## Terminal sets -/

/-- The one-vertex tree at the root (arity four). -/
def rootTree : FTree four := hullOf [Word.root] ⟨_, Or.inl rfl⟩

/-- Empty boundary: harmonic extensions exist but are not unique; a singleton boundary at the
root is nonempty and gives uniqueness. -/
theorem terminal_ctrl :
    (∃ U, IsHarm rootTree emptyB (fun _ => 𝟘) U) ∧ ¬ HarmUnique rootTree emptyB ∧
    HarmUnique rootTree (fun x => decide (x = Word.root)) :=
  ⟨harm_empty_exists rootTree _, harm_empty_not_unique rootTree,
    (harm_unique_iff _ _).mpr ⟨Word.root, rootTree.anchor_mem, rfl⟩⟩

end LocalStar.Task17Tests
end
