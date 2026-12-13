module

public import LocalStar.NumberPrerequisites
public import LocalStar.LinearPrerequisites
public import LocalStar.RayPrerequisites
public import LocalStar.ResponsePrerequisites
public import LocalStar.HistoryPrerequisites
public import LocalStar.ZornPrerequisites
public import LocalStar.RationalNormalForm

@[expose] public section

/-!
# Task 16 — control examples

Concrete instances (arities zero, one, two and four; root and nonroot words; complete and
revisiting histories) of the universal Task 16 statements.  They support and do not replace the
universal theorems.
-/

open CSR CRing TField TOField FinSum ListOps Word TreeZ ChildModule

namespace LocalStar.Task16Tests

open Info WordAlg WordPre NumPre LinPre RayPre RespPre HistPre ZornPre Zorn TriplePath RatNF

theorem q1_ne_q2 : q1 ≠ q2 := by decide

/-! ## Words and path length -/

/-- `pathSum` is the free extension of the unit generator value (arity four). -/
theorem pathSum_universal_b4 (f : Word (Child four) → TreeN)
    (hf : IsHom (wordMonoid _) treeNMonoid f) (h1 : ∀ a, f [a] = TreeN.one) :
    f [q1, q2, q1] = TreeN.succ TreeN.two :=
  pathSum_universal f hf h1 [q1, q2, q1]

/-- Generators are the atoms; a two-letter word is not an atom (arity four). -/
theorem atoms_b4 : IsAtom ([q1] : Word (Child four)) ∧ ¬ IsAtom ([q1, q2] : Word (Child four)) :=
  ⟨isAtom_single q1, fun h => by
    obtain ⟨a, e⟩ := (isAtom_iff _).mp h
    exact nomatch (List.cons.inj e).2⟩

/-- A relabelling automorphism moves the generator `[q1]` (arity four). -/
theorem relabel_b4 : mapL (swapC q1 q2) [q1] ≠ [q1] :=
  relabel_moves_generator (swapC q1 q2) (swapC_left q1 q2) q1_ne_q2

/-- Two most recent letters do not determine words of depth three (nonroot words). -/
theorem positions_b4 :
    pathSum (appL (rep q1 TreeN.two) [q1]) = pathSum (appL (rep q1 TreeN.two) [q2]) ∧
    takeT TreeN.two (appL (rep q1 TreeN.two) [q1]) = takeT TreeN.two (appL (rep q1 TreeN.two) [q2]) ∧
    appL (rep q1 TreeN.two) [q1] ≠ appL (rep q1 TreeN.two) [q2] ∧
    depth (appL (rep q1 TreeN.two) [q1]) = TreeN.succ TreeN.two :=
  positions_insufficient TreeN.two q1_ne_q2

/-- First and last labels do not determine words of depth three. -/
theorem head_root_b4 :
    pathSum [q1, q1, q1] = pathSum [q1, q2, q1] ∧
    PathInfo.headLabel q1 [q1, q1, q1] = PathInfo.headLabel q1 [q1, q2, q1] ∧
    rootLabel q1 [q1, q1, q1] = rootLabel q1 [q1, q2, q1] ∧ ([q1, q1, q1] : Word (Child four)) ≠ [q1, q2, q1] :=
  head_root_insufficient q1 q1_ne_q2

/-- Arity one: path length alone reconstructs every address. -/
theorem arity_one_reconstruct {u v : Word (Child TreeN.one)} (h : pathSum u = pathSum v) : u = v :=
  PathInfo.arity_one_injective h

/-! ## Numbers -/

/-- `toFrac` collisions at arity four (address loss and length loss). -/
theorem toFrac_b4 :
    toFrac (tA q1_ne_q2) = toFrac (tB q1_ne_q2) ∧ (tA q1_ne_q2).p1 ≠ (tB q1_ne_q2).p1 ∧
    toFrac (tA q1_ne_q2) = toFrac (tC q1_ne_q2) ∧ lens (tA q1_ne_q2) ≠ lens (tC q1_ne_q2) :=
  ⟨(toFrac_collision q1_ne_q2).same, (toFrac_collision q1_ne_q2).differ,
    (lens_collision q1_ne_q2).same, (lens_collision q1_ne_q2).differ⟩

/-- The relabelling `q1 ↔ q2` acts on triples and preserves the fraction data. -/
theorem toFrac_swap_b4 (t : TriplePath (Child four)) :
    toFrac (mapA (swapC q1 q2) (fun x y e => by rw [← swapC_invol q1 q2 x, e, swapC_invol]) t) =
      toFrac t :=
  toFrac_mapA _ _ t

/-- The fraction `4/6`. -/
def frac46 : Frac :=
  ⟨ofN (TreeN.two * TreeN.two), TreeN.two + TreeN.two * TreeN.two, TreeN.zero_lt_succ _⟩

/-- Its canonical (least-denominator) representative is `2/3`, computed by the kernel. -/
theorem nf_frac46 : (RatNF.nf frac46).num = ofN TreeN.two ∧ (RatNF.nf frac46).den = TreeN.succ TreeN.two := by
  decide +kernel

/-- `4/6` and `2/3` have the same canonical representative; `4/6` and `1/1` do not. -/
theorem nf_frac46_classes :
    RatNF.nf frac46 = RatNF.nf ⟨ofN TreeN.two, TreeN.succ TreeN.two, TreeN.zero_lt_succ _⟩ ∧
    RatNF.nf frac46 ≠ RatNF.nf ⟨ofN TreeN.one, TreeN.one, TreeN.zero_lt_succ _⟩ :=
  ⟨RatNF.nf_sound (by decide +kernel), fun e => absurd ((RatNF.nf_eq_iff _ _).mp e) (by decide +kernel)⟩

/-! ## Linear structure -/

/-- Arity zero: `projS` lands in `T` without a positivity hypothesis. -/
theorem projS_arity_zero (x : F QStar TreeN.zero) : InS (projS x) := projS_inS_all x

/-- Arity one: the divisor of `projL` is nonzero. -/
theorem divisor_arity_one : natCast (K := QStar) TreeN.one ≠ 𝟘 :=
  (natCast_ne_zero_iff TreeN.one).mpr (TreeN.zero_lt_succ TreeN.zero)

/-- The two children at arity two. -/
def z2 : Child TreeN.two := Child.zeroC UnitChild.only TreeN.one
def s2 : Child TreeN.two := Child.shift UnitChild.only (Child.zeroC UnitChild.only TreeN.zero)

/-- Arity two: the transposition of the two children destroys the transverse basis family. -/
theorem tv_swap_b2 (j : Child TreeN.one) :
    (fun i => tv (K := QStar) UnitChild.only TreeN.one (Child.zeroC UnitChild.only TreeN.zero)
      (swapC z2 s2 i)) ≠ tv UnitChild.only TreeN.one j :=
  tv_not_perm_stable _ _ (swapC_left z2 s2) j

/-- Arity two: `projS` is equivariant under the same transposition. -/
theorem projS_swap_b2 (x : F QStar TreeN.two) :
    projS (fun i => x (swapC z2 s2 i)) = fun i => projS x (swapC z2 s2 i) :=
  projS_perm _ _ (swapC_invol z2 s2) (swapC_invol z2 s2) x

/-! ## Rays -/

theorem unary_rays (r : Ray UnitChild) : r = fun _ => UnitChild.only := unary_ray_unique _ _

/-! ## Responses -/

/-- Arity four: the hull of the root and the hull of `[q1]` lie in the single response fiber. -/
theorem response_single_fiber_b4 :
    RespInfo.respOf (RespInfo.rootB four) (FTree.hull (RespInfo.rootB four)) =
      RespInfo.respOf (RespInfo.rootB four) (RespInfo.hullChild q1) :=
  (respOf_single_fiber _ _ _ (RespInfo.contains_hull _) (RespInfo.contains_hullChild q1)).mpr rfl

/-! ## Histories and orientation -/

/-- Revisiting histories collide under final response and `Ω` (arity four). -/
theorem revisit_b4 :
    HistInfo.ordResp [q1, q1] = HistInfo.ordResp [q1] ∧ HistInfo.ordOmega [q1, q1] = HistInfo.ordOmega [q1] ∧
    ([q1, q1] : List (Child four)) ≠ [q1] :=
  revisit_collision q1

/-- `Ω` separates the two complete orders `ordId`, `ordSw`. -/
theorem omega_separates_b4 : HistInfo.ordOmega ordId ≠ HistInfo.ordOmega ordSw := fun e =>
  (by decide : ordId ≠ ordSw) (omega_alone_complete ordId_mem ordSw_mem e)

/-- Endpoint, orientation and last commutator do not determine the order (root center). -/
theorem orientation_last_b4 :
    EndpointEq (ordHist Word.root ordId) (ordHist Word.root ordAlt) ∧ histVol ordId = histVol ordAlt ∧
    (∀ u w, (ordHist Word.root ordId).lastComm u w = (ordHist Word.root ordAlt).lastComm u w) ∧
    ordId ≠ ordAlt :=
  endpoint_orientation_last_insufficient Word.root

/-- Products separate the two orientations. -/
theorem products_differ_b4 : prodH ordId ≠ prodH ordSw := fun e =>
  ZornInfo.histVol_differ (orientation_from_product ordId_mem ordSw_mem e)

end LocalStar.Task16Tests
end
