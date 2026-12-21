import Phase3_0182.GenesisPrimitiveEndpointCapacity
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TreeR
namespace LocalStar.Rootless.SuccessorBudget

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "dist" => r86C_haarDist
local notation "Cut" => OmegaHaarAnchorIndex
local notation "word" => p3psWord

theorem word_dist (p : N) (cuts : List Cut) (x y : H p) :
    dist p (word p cuts x) (word p cuts y) = dist p x y := by
    unfold r86C_haarDist r85D_energyNorm
    rw [← ff_endpoint_word_difference,← omegaHaarCompletion_pair_self,
      ← omegaHaarCompletion_pair_self]
    rw [p3ps_word_existing,p3dk_primitive_word_pair]

structure Step (p : N) where
    cuts : List Cut
    target : H p
    allowance : F

def cuts {p : N} : List (Step p) → List Cut
    | [] => []
    | a::L => a.cuts ++ cuts L

def endPoint {p : N} : List (Step p) → H p → H p
    | [], y => y
    | a::L, _ => endPoint L a.target

def budget {p : N} : List (Step p) → F
    | [] => 𝟘
    | a::L => a.allowance + budget L

def Certified {p : N} : List (Step p) → H p → Prop
    | [], _ => True
    | a::L, y => dist p (word p a.cuts y) a.target ≤ a.allowance ∧ Certified L a.target

theorem accumulated (p : N) (L : List (Step p)) (x y : H p) (h : Certified L y) :
    dist p (word p (cuts L) x) (endPoint L y) ≤ dist p x y + budget L := by
    induction L generalizing x y with
    | nil =>
      change dist p x y ≤ dist p x y + 𝟘
      rw [add_zero]
      exact TreeR.le_refl _
    | cons a L ih =>
      change dist p (word p a.cuts y) a.target ≤ a.allowance ∧ Certified L a.target at h
      change dist p (word p (a.cuts ++ cuts L) x) (endPoint L a.target) ≤
        dist p x y + (a.allowance + budget L)
      have hw : word p (a.cuts ++ cuts L) x = word p (cuts L) (word p a.cuts x) := by
        unfold p3psWord
        rw [List.foldl_append]
      rw [hw,← add_assoc]
      apply TreeR.le_trans (ih _ _ h.2)
      apply TreeR.add_le_add_right
      apply TreeR.le_trans (r87C_haarDist_triangle p (word p a.cuts x) (word p a.cuts y) a.target)
      rw [word_dist]
      exact TreeR.add_le_add_left _ h.1

def cap (n : TreeN) : F := TreeR.ofQ (TOField.eps (K := QStar) n)

def Rates {p : N} : TreeN → List (Step p) → Prop
    | _, [] => True
    | n, a::L => a.allowance ≤ cap (TreeN.succ n) ∧ Rates (TreeN.succ n) L

def nextIndex {p : N} : TreeN → List (Step p) → TreeN
    | n, [] => n
    | n, _::L => nextIndex (TreeN.succ n) L

theorem cap_split (n : TreeN) : cap (TreeN.succ n) + cap (TreeN.succ n) = cap n := by
    unfold cap
    rw [← TreeR.ofQ_add,TOField.eps_succ_add]

theorem budget_telescopes {p : N} (n : TreeN) (L : List (Step p)) (h : Rates n L) :
    budget L + cap (nextIndex n L) ≤ cap n := by
    induction L generalizing n with
    | nil =>
      change 𝟘 + cap n ≤ cap n
      rw [zero_add]
      exact TreeR.le_refl _
    | cons a L ih =>
      change a.allowance ≤ cap (TreeN.succ n) ∧ Rates (TreeN.succ n) L at h
      change (a.allowance + budget L) + cap (nextIndex (TreeN.succ n) L) ≤ cap n
      rw [add_assoc,← cap_split n]
      exact TreeR.add_le_add h.1 (ih _ h.2)

theorem accumulated_dyadic (p : N) (n : TreeN) (L : List (Step p)) (x y : H p)
    (h : Certified L y) (hr : Rates n L) :
    dist p (word p (cuts L) x) (endPoint L y) + cap (nextIndex n L) ≤
        dist p x y + cap n := by
    apply TreeR.le_trans (TreeR.add_le_add_right (cap (nextIndex n L)) (accumulated p L x y h))
    rw [add_assoc]
    exact TreeR.add_le_add_left _ (budget_telescopes n L hr)

end LocalStar.Rootless.SuccessorBudget
