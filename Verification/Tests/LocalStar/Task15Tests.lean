module

public import LocalStar.PathInformation
public import LocalStar.NumberRepresentations
public import LocalStar.RayRealInformation
public import LocalStar.LinearInformation
public import LocalStar.ResponseInformation
public import LocalStar.HistoryInformation
public import LocalStar.ZornInformation

@[expose] public section

/-!
# Task 15 — control examples

Concrete instances of the universal Task 15 classification theorems (they support, and do not
replace, the universal statements): the empty word, unary words, two distinct children, one-edge
root paths at arities one, two and four, equivalent signed pairs, equivalent rational
representatives, two histories with the same final response, two opposite historical orientations
and the failed multiplicative Schur reduction of the Zorn algebra.
-/

open CSR CRing TField TOField FinSum ListOps Word TreeZ

namespace LocalStar.Task15Tests

open Info WordAlg PathInfo NumRep RayReal LinInfo RespInfo HistInfo ZornInfo

/-- Empty word: unit of concatenation, path length zero, the root of the generator action. -/
theorem empty_word (w : Word (Child four)) :
    appL [] w = w ∧ appL w [] = w ∧ pathSum (root : Word (Child four)) = TreeN.zero ∧ WordAlg.act w root = w :=
  ⟨rfl, appL_nil w, rfl, act_root w⟩

/-- Unary words: commutative concatenation, equal to path addition, lossless path length. -/
theorem unary_words :
    appL [UnitChild.only] [UnitChild.only, UnitChild.only] = TreeN.one + TreeN.two ∧
      Function.Injective (pathSum (α := UnitChild)) ∧
      (∀ u v : Word UnitChild, appL u v = appL v u) :=
  ⟨rfl, unary_pathSum_bijective.1, unary_appL_comm⟩

theorem q1_ne_q2 : q1 ≠ q2 := by decide

/-- Two distinct children at arity four: noncommutative words, colliding path lengths. -/
theorem two_children_b4 :
    [q1, q2] ≠ [q2, q1] ∧ pathSum [q1] = pathSum [q2] ∧ ([q1] : Word (Child four)) ≠ [q2] :=
  ⟨two_letter_order q1_ne_q2, rfl, (branch_collision q1_ne_q2).distinct⟩

/-- The concatenation of two children of the root is not a child of the root. -/
theorem children_not_closed_b4 : ¬ IsParent (root : Word (Child four)) (appL [q1] [q2]) :=
  children_not_closed root q1 q2

/-- Arity one is injective, arity two is not. -/
theorem arities_one_two :
    Function.Injective (pathSum (α := Child TreeN.one)) ∧
      ¬ Function.Injective (pathSum (α := Child TreeN.two)) :=
  ⟨arity_one_injective, arity_two_not_injective⟩

/-- Equivalent signed pairs: `(2,1)` and `(1,0)` are the same integer, different raw pairs. -/
theorem signed_pairs :
    mkZP (TreeN.two, TreeN.one) = mkZP (TreeN.one, TreeN.zero) ∧
      (TreeN.two, TreeN.one) ≠ (TreeN.one, TreeN.zero) :=
  ⟨by decide, fun h => nomatch h⟩

/-- Equivalent rational representatives over the omega alphabet. -/
theorem rational_representatives :
    TreeQ.mk (tOne (α := ChildOmega)) = TreeQ.mk tTwo ∧ (tOne (α := ChildOmega)).p1 ≠ tTwo.p1 :=
  ⟨triple_collision.same, triple_collision.differ⟩

/-- Unary triples never represent zero. -/
theorem unary_triples (t : TriplePath UnitChild) : TriplePath.numer t ≠ 𝟘 := unary_numer_ne_zero t

/-- Rays: the constant ray is reconstructed from its prefix tower. -/
theorem ray_control (a : Child four) :
    rayOfPrefixes (prefixMap (fun _ => a)) (prefixAt_coherent _) = fun _ => a :=
  rayOfPrefixes_prefixAt _

/-- Real carrier over `QStar`: the modulus is forgotten. -/
theorem real_modulus_control :
    TreeR.mkR (constSeq (𝟙 : QStar)) = TreeR.mkR (constSeqId 𝟙) := (modulus_collision 𝟙).same

/-- Linear split at arity four: `projS` forgets `u`, `projL` forgets `e₀ − e₁`. -/
theorem split_controls :
    ¬ Function.Injective (ChildModule.projS (K := QStar) (b := four)) ∧
      ¬ Function.Injective (ChildModule.projL (K := QStar) (b := four)) :=
  ⟨(projS_collision (TreeN.zero_lt_succ _)).not_injective,
   (projL_collision (TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _))).not_injective⟩

/-- Free responses at arity two: two different subnetworks, one response. -/
theorem response_control (c : Child TreeN.two) :
    respOf (rootB TreeN.two) (FTree.hull (rootB TreeN.two)) = respOf (rootB TreeN.two) (hullChild c) :=
  (subnetwork_collision c).same

/-- Two histories with the same final response and different `Ω` (arity four, root center). -/
theorem history_control :
    respMap (twoHist root q1 q2) = respMap (twoHist root q2 q1) ∧
      omegaObs (twoHist root q1 q2) ≠ omegaObs (twoHist root q2 q1) :=
  ⟨(omega_collision root q1_ne_q2).same, (omega_collision root q1_ne_q2).differ⟩

/-- Two opposite historical orientations with the same final network. -/
theorem orientation_control :
    finalNet root Zorn.ordId = finalNet root Zorn.ordSw ∧ Zorn.histVol Zorn.ordId ≠ Zorn.histVol Zorn.ordSw :=
  ⟨finalNet_same root, histVol_differ⟩

/-- The failed multiplicative reduction of the Zorn algebra. -/
theorem schur_control : schurPair (Zorn.eL, Zorn.X1) = schurPair (Zorn.zeroZ, Zorn.X1) ∧
    schurProd (Zorn.eL, Zorn.X1) ≠ schurProd (Zorn.zeroZ, Zorn.X1) :=
  ⟨schur_collision.same, schur_collision.differ⟩

end LocalStar.Task15Tests
end
