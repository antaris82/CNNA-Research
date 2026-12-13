module

public import LocalStar.InformationFibers
public import TreeFoundation.InfiniteRays
public import TreeAnalysis.CompletenessScope

@[expose] public section

/-!
# Task 15 — Part VII. Infinite rays and the regular Cauchy construction

**Rays versus finite words.**  `Ray α := TreeN → α` (Foundation).  The prefix map
`prefixAt : Ray α → (TreeN → Word α)` is injective (`prefixMap_injective`) with an explicit,
choice-free left inverse (`rayOfPrefixes`, `rayOfPrefixes_prefixAt`); its image is **exactly**
the coherent families of finite words (`Coherent`: `P 0 = root`, `P (n+1)` a child of `P n`):
`prefixMap_image`.  Rays are therefore the coherent towers of finite words, not finite words.
The construction does not need a default letter: the head of a nonempty word is read off
constructively (`headOf`).

**Regular Cauchy carrier.**  `TreeR K := Quot CRel` over raw data `CSeq K` (sequence + explicit
modulus + modulus proof).  The quotient map has fibers exactly `SeqEquiv` (`mkR_fiber`); it
forgets the supplied modulus (`modulus_collision`) and the values of the raw sequence at finitely
many indices (`seq_collision`).  The rational embedding `ofQ` is injective, additive and
multiplicative (`ofQ_embedding`, CASE F) and `natR = ofQ ∘ natCast` (`natR_factor`).

**Completeness status** (not re-proved, classified):  the unrestricted statement
`TreeR.UnrestrictedCompleteness K` is a *definition* (a proposition) that is **not proved**; the
Foundation proves it only under `SequenceLifting K` (`complete_of_lifting`, restated here as
`completeness_conditional`) and proves the tracked form `tower_limit` for
`TrackedCauchyTower` data.  Nothing here asserts unrestricted completeness or a selection
principle.
-/

open TreeN ListOps Word

namespace LocalStar
namespace RayReal

open Info

/-! ## Rays and coherent towers of finite words -/

section Rays

variable {α : Type}

/-- The prefix tower of a ray. -/
def prefixMap (r : Ray α) : TreeN → Word α := Ray.prefixAt r

theorem prefixMap_injective : Function.Injective (prefixMap (α := α)) := fun _ _ h =>
  funext (Ray.eq_of_prefixAt (fun n => congrFun h n))

/-- Coherent towers of finite words. -/
def Coherent (P : TreeN → Word α) : Prop := P TreeN.zero = [] ∧ ∀ n, IsParent (P n) (P (succ n))

/-- The head letter of a nonempty word (no default needed). -/
def headOf : (w : Word α) → w ≠ [] → α
  | [], h => absurd rfl h
  | a :: _, _ => a

theorem coherent_ne_nil {P : TreeN → Word α} (h : Coherent P) (n : TreeN) : P (succ n) ≠ [] := by
  obtain ⟨c, hc⟩ := h.2 n
  rw [hc]
  exact fun e => nomatch e

/-- The ray read off from a coherent tower. -/
def rayOfPrefixes (P : TreeN → Word α) (h : Coherent P) : Ray α :=
  fun n => headOf (P (succ n)) (coherent_ne_nil h n)

theorem headOf_cons (a : α) (w : Word α) (h : a :: w ≠ []) : headOf (a :: w) h = a := rfl

theorem headOf_eq {w : Word α} {a : α} {v : Word α} (e : w = a :: v) (h : w ≠ []) : headOf w h = a := by
  subst e
  rfl

theorem prefixAt_coherent (r : Ray α) : Coherent (prefixMap r) :=
  ⟨rfl, fun n => Ray.prefixAt_isParent r n⟩

/-- **Reconstruction**: a coherent tower is the prefix tower of the ray read off from it. -/
theorem prefixAt_rayOfPrefixes (P : TreeN → Word α) (h : Coherent P) (n : TreeN) :
    Ray.prefixAt (rayOfPrefixes P h) n = P n := by
  induction n with
  | nil => exact h.1.symm
  | cons c n ih =>
    cases c
    obtain ⟨a, ha⟩ := h.2 n
    show rayOfPrefixes P h n :: Ray.prefixAt (rayOfPrefixes P h) n = P (succ n)
    rw [ih, ha]
    show headOf (P (succ n)) (coherent_ne_nil h n) :: P n = a :: P n
    rw [headOf_eq ha]

/-- Left inverse of the prefix map. -/
theorem rayOfPrefixes_prefixAt (r : Ray α) : rayOfPrefixes (prefixMap r) (prefixAt_coherent r) = r :=
  prefixMap_injective (funext (prefixAt_rayOfPrefixes (prefixMap r) (prefixAt_coherent r)))

/-- **Image of the prefix map = coherent towers.** -/
theorem prefixMap_image (P : TreeN → Word α) : (∃ r, prefixMap r = P) ↔ Coherent P := by
  constructor
  · intro ⟨r, hr⟩
    rw [← hr]
    exact prefixAt_coherent r
  · intro h
    exact ⟨rayOfPrefixes P h, funext (prefixAt_rayOfPrefixes P h)⟩

/-- Each finite prefix has the prescribed depth and path length. -/
theorem prefix_depth (r : Ray α) (n : TreeN) : depth (prefixMap r n) = n ∧ pathSum (prefixMap r n) = n :=
  ⟨Ray.depth_prefixAt r n, Ray.pathSum_prefixAt r n⟩

end Rays

/-! ## Regular Cauchy data and `TreeR` -/

section CauchyCarrier

open CSR CRing TField TOField TreeR

variable {K : Type} [TOField K]

theorem mkR_fiber (a b : CSeq K) : FiberEq (mkR (K := K)) a b ↔ SeqEquiv a.seq b.seq :=
  ⟨mkR_exact, mkR_sound⟩

/-- Constant Cauchy data with the identity modulus. -/
def constSeqId (q : K) : CSeq K :=
  ⟨fun _ => q, fun k => k, fun k _ _ _ _ => by
    show abs (q + -q) ≤ eps k
    rw [add_neg_cancel, abs_zero]
    exact eps_nonneg k⟩

/-- **The supplied modulus is forgotten.** -/
def modulus_collision (q : K) : Collision (mkR (K := K)) (fun c => c.mod TreeN.one) :=
  ⟨constSeq q, constSeqId q, mkR_sound (seqEquiv_refl _), fun h => nomatch h⟩

/-- The sequence `p, q, q, q, …`. -/
def headSeq (p q : K) : TreeN → K
  | [] => p
  | _ :: _ => q

def headCSeq (p q : K) : CSeq K :=
  ⟨headSeq p q, fun _ => TreeN.one, fun k m n hm hn => by
    obtain ⟨m', hm'⟩ := TreeN.exists_of_le hm
    obtain ⟨n', hn'⟩ := TreeN.exists_of_le hn
    rw [hm', hn']
    show abs (q + -q) ≤ eps k
    rw [add_neg_cancel, abs_zero]
    exact eps_nonneg k⟩

/-- **Finitely many raw values are forgotten**: `0, 1, 1, …` and `1, 1, 1, …` are the same real. -/
def seq_collision : Collision (mkR (K := K)) (fun c => c.seq TreeN.zero) :=
  ⟨headCSeq 𝟘 𝟙, constSeq 𝟙,
   mkR_sound (seqEquiv_of_eventually_eq TreeN.one (fun n hn => by
     obtain ⟨n', hn'⟩ := TreeN.exists_of_le hn
     rw [hn']
     rfl)),
   TField.zero_ne_one⟩

/-- **CASE F**: the rational embedding is an injective ring map. -/
theorem ofQ_embedding :
    Function.Injective (ofQ (K := K)) ∧ (∀ p q : K, ofQ (p + q) = ofQ p + ofQ q) ∧
      (∀ p q : K, ofQ (p * q) = ofQ p * ofQ q) ∧ ofQ (𝟘 : K) = 𝟘 ∧ ofQ (𝟙 : K) = 𝟙 :=
  ⟨fun _ _ h => ofQ_injective h, ofQ_add, ofQ_mul, ofQ_zero, ofQ_one⟩

/-- The diagram `TreeN → K → TreeR K` commutes. -/
theorem natR_factor (n : TreeN) : natR (K := K) n = ofQ (natCast n) := rfl

/-- **Completeness status**: unrestricted completeness only under the lifting premise. -/
theorem completeness_conditional (hl : SequenceLifting K) : UnrestrictedCompleteness K :=
  complete_of_lifting hl

end CauchyCarrier

end RayReal
end LocalStar
end
