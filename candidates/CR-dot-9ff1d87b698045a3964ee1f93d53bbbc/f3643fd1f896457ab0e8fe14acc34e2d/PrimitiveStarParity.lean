import Phase3_0220.CL218StarCompression
import Phase3_0182.GenesisPrimitiveEndpointCapacity
import Phase3_0154.ExteriorPackets
import Rootless_Global.G568HaarResponseCovariance

open CSR CRing TField TreeR ListOps

namespace LocalStar.Rootless.PrimitiveStarParity
open StarCompression

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "J" k => Child (r248Arity k)
local notation "t" => omegaRealTwo

def sign {ι : Type} : List ι → F
  | [] => 𝟙
  | _::L => -sign L

private theorem inOfMem {ι : Type} (i : ι) (L : List ι) (h : i ∈ L) : InL i L := by
    induction L with
    | nil => exact False.elim (List.not_mem_nil h)
    | cons j L ih =>
      rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)

private theorem childCuts_disjoint (p : N) (k m : TreeN) (L : List (J k)) (h : NodupL L) :
    ffEndpointDisjoint (L.map (cut p k m)) := by
    induction L with
    | nil => exact True.intro
    | cons i L ih =>
      change (¬ InL i L) ∧ NodupL L at h
      refine ⟨?_,ih h.2⟩
      intro b hb
      rcases List.mem_map.mp hb with ⟨j,hj,hb⟩
      subst b
      exact p3gp_sibling_disjoint p m m j.idx i.idx
        (fun hij => h.1 ((Child.ext hij) ▸ inOfMem j L hj))

private theorem childCuts_sum (p : N) (k m : TreeN) (L : List (J k)) (x : H p) :
    ffEndpointCutSum p (L.map (cut p k m)) x = family p k m L x := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      change omegaHaarCompletion_add p (P p (cut p k m i) x) (ffEndpointCutSum p
        (L.map (cut p k m)) x) = _
      rw [ih,family_cons]

private theorem childCuts_alternating (p : N) (k m : TreeN) (L : List (J k)) (x : H p) :
    ffPrimitiveAlternating p (L.map (cut p k m)) x = S p (sign L) x := by
    induction L generalizing x with
    | nil => exact (omegaHaarCompletion_scale_one p x).symm
    | cons i L ih =>
      change ffPrimitiveAlternating p (L.map (cut p k m)) (omegaHaarCompletion_neg p x) =
        S p (-sign L) x
      rw [ih]
      apply omegaHaarCompletion_pair_ext p
      intro z
      rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_neg_right,mul_neg,neg_mul]

theorem primitive_children (p : N) (k m : TreeN) (L : List (J k)) (h : NodupL L) (x : H p) :
    p3psWord p (L.map (cut p k m)) x =
        S p (sign L) (D p x (S p t (family p k m L x))) := by
    rw [ff_endpoint_disjoint_formula p _ x (childCuts_disjoint p k m L h),childCuts_sum,
      childCuts_alternating]

theorem primitive_star (p : N) (k m : TreeN) (x : H p) :
    p3psWord p ((Child.enum (r248Arity k)).map (cut p k m)) x =
        S p (sign (Child.enum (r248Arity k))) (D p x (S p t (star p k m x))) :=
    primitive_children p k m _ (Child.nodup_enum _) x


def turnCuts (p : N) (k m : TreeN) : List OmegaHaarAnchorIndex :=
    ((Child.enum (r248Arity k)).map (cut p k m)) ++ [r249Base p k]

def turnSign (k : TreeN) : F := -sign (Child.enum (r248Arity k))

private theorem opposite_difference (p : N) (x y : H p) :
    D p x y = S p (-𝟙) (D p y x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,neg_mul,one_mul,neg_add,neg_neg,add_comm]

theorem primitive_turn (p : N) (k m : TreeN) (x : H p) :
    p3psWord p (turnCuts p k m) x = S p (turnSign k) (turn p k m x) := by
    change List.foldl (fun y a => R p a y) x (turnCuts p k m) = _
    rw [turnCuts,List.foldl_append]
    change R p (r249Base p k)
        (p3psWord p ((Child.enum (r248Arity k)).map (cut p k m)) x) = _
    rw [primitive_star p k m x,opposite_difference p x (S p t (star p k m x)),
      omegaHaarCompletion_scale_mul,mul_neg,mul_one,ff_reflection_scale]
    rfl

theorem scale_difference (p : N) (x y : H p) (a : F) :
    D p (S p a x) (S p a y) = S p a (D p x y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]

private theorem family_scale (p : N) (k m : TreeN) (L : List (J k)) (x : H p) (a : F) :
    family p k m L (S p a x) = S p a (family p k m L x) := by
    induction L with
    | nil => exact (omegaHaarCompletion_scale_zeroVector p a).symm
    | cons i L ih =>
      rw [family_cons,family_cons,omegaHaarCompletion_reminimize_scale,ih,
        omegaHaarCompletion_scale_add]

private theorem turn_scale (p : N) (k m : TreeN) (x : H p) (a : F) :
    turn p k m (S p a x) = S p a (turn p k m x) := by
    unfold turn star
    rw [family_scale,omegaHaarCompletion_scale_mul,mul_comm t a,
        ← omegaHaarCompletion_scale_mul,scale_difference,ff_reflection_scale]

private theorem sign_square {ι : Type} (L : List ι) : sign L * sign L = 𝟙 := by
    induction L with
    | nil => exact one_mul _
    | cons i L ih => exact (neg_mul_neg (sign L) (sign L)).trans ih

theorem primitive_two_turns (p : N) (k m n : TreeN) (x : H p) :
    p3psWord p (turnCuts p k m ++ turnCuts p k n) x =
        turn p k n (turn p k m x) := by
    change List.foldl (fun y a => R p a y) x (turnCuts p k m ++ turnCuts p k n) = _
    rw [List.foldl_append]
    change p3psWord p (turnCuts p k n) (p3psWord p (turnCuts p k m) x) = _
    rw [primitive_turn p k m,primitive_turn p k n,turn_scale,omegaHaarCompletion_scale_mul]
    unfold turnSign
    rw [neg_mul_neg,sign_square,omegaHaarCompletion_scale_one]


local notation "Q" => omegaHaarCompletion_rebase

private theorem word_rebase (p q : N) (L : List OmegaHaarAnchorIndex) (x : H p) :
    Q p q (p3psWord p L x) = p3psWord q L (Q p q x) := by
    induction L generalizing x with
    | nil => rfl
    | cons i L ih =>
      change Q p q (p3psWord p L (R p i x)) = p3psWord q L (R q i (Q p q x))
      rw [ih,omegaHaarCompletion_reflection_rebase]

def placedTurn (p a : N) (k m : TreeN) (x : H p) : H p :=
    Q a p (turn a k m (Q p a x))

theorem primitive_placed_turn (p a : N) (k m : TreeN) (x : H p) :
    p3psWord p (turnCuts a k m) x = S p (turnSign k) (placedTurn p a k m x) := by
    have h := congrArg (Q a p) (primitive_turn a k m (Q p a x))
    rw [word_rebase,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
        omegaHaarCompletion_rebase_scale] at h
    exact h

private theorem placed_turn_scale (p a : N) (k m : TreeN) (x : H p) (s : F) :
    placedTurn p a k m (S p s x) = S p s (placedTurn p a k m x) := by
    unfold placedTurn
    rw [omegaHaarCompletion_rebase_scale,turn_scale,omegaHaarCompletion_rebase_scale]

abbrev TurnSite := N × TreeN × TreeN
abbrev TurnPair := N × TreeN × TreeN × TreeN

def blockCuts : List TurnSite → List OmegaHaarAnchorIndex
    | [] => []
    | a::L => turnCuts a.1 a.2.1 a.2.2 ++ blockCuts L

def blockSign : List TurnSite → F
    | [] => 𝟙
    | a::L => turnSign a.2.1 * blockSign L

def blockEval (p : N) : List TurnSite → H p → H p
    | [], x => x
    | a::L, x => blockEval p L (placedTurn p a.1 a.2.1 a.2.2 x)

theorem block_scale (p : N) (L : List TurnSite) (x : H p) (a : F) :
    blockEval p L (S p a x) = S p a (blockEval p L x) := by
    induction L generalizing x with
    | nil => rfl
    | cons l L ih =>
      change blockEval p L (placedTurn p l.1 l.2.1 l.2.2 (S p a x)) = S p a (blockEval p L (placedTurn p l.1 l.2.1 l.2.2 x))
      rw [placed_turn_scale,ih]

theorem primitive_block (p : N) (L : List TurnSite) (x : H p) :
    p3psWord p (blockCuts L) x =
        S p (blockSign L) (blockEval p L x) := by
    induction L generalizing x with
    | nil => exact (omegaHaarCompletion_scale_one p x).symm
    | cons a L ih =>
      change List.foldl (fun y i => R p i y) x (turnCuts a.1 a.2.1 a.2.2 ++ blockCuts L) = _
      rw [List.foldl_append]
      change p3psWord p (blockCuts L) (p3psWord p (turnCuts a.1 a.2.1 a.2.2) x) =
        S p (turnSign a.2.1 * blockSign L) (blockEval p L (placedTurn p a.1 a.2.1 a.2.2 x))
      rw [primitive_placed_turn,ih,block_scale,omegaHaarCompletion_scale_mul,
        mul_comm (blockSign L) (turnSign a.2.1)]

theorem primitive_unit_sign_block (p : N) (L : List TurnSite) (x : H p)
    (h : blockSign L = 𝟙) :
    p3psWord p (blockCuts L) x = blockEval p L x := by
    rw [primitive_block,h,omegaHaarCompletion_scale_one]

theorem block_sign_square (L : List TurnSite) :
    blockSign L * blockSign L = 𝟙 := by
    induction L with
    | nil => exact one_mul _
    | cons a L ih =>
      change (turnSign a.2.1 * blockSign L) * (turnSign a.2.1 * blockSign L) = _
      rw [mul_assoc, mul_left_comm (blockSign L) (turnSign a.2.1),← mul_assoc,← mul_assoc]
      have h : turnSign a.2.1 * turnSign a.2.1 = (𝟙 : F) :=
        (neg_mul_neg _ _).trans (sign_square _)
      rw [h,one_mul,ih]

theorem primitive_block_twice (p : N) (L : List TurnSite) (x : H p) :
    p3psWord p (blockCuts L ++ blockCuts L) x = blockEval p L (blockEval p L x) := by
    unfold p3psWord
    rw [List.foldl_append]
    change p3psWord p (blockCuts L) (p3psWord p (blockCuts L) x) = _
    rw [primitive_block p L x,primitive_block,block_scale,omegaHaarCompletion_scale_mul,
      block_sign_square,omegaHaarCompletion_scale_one]


theorem block_sign_perm {L M : List TurnSite} (h : List.Perm L M) :
    blockSign L = blockSign M := by
    induction h with
    | nil => rfl
    | cons a _ ih =>
      change turnSign a.2.1 * blockSign _ = turnSign a.2.1 * blockSign _
      rw [ih]
    | swap a b L =>
      change turnSign b.2.1 * (turnSign a.2.1 * blockSign L) =
        turnSign a.2.1 * (turnSign b.2.1 * blockSign L)
      rw [mul_left_comm (turnSign b.2.1) (turnSign a.2.1)]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def pairs : List TurnPair → List TurnSite
    | [] => []
    | a::L => (a.1,a.2.1,a.2.2.1)::(a.1,a.2.1,a.2.2.2)::pairs L

theorem pairs_sign (L : List TurnPair) : blockSign (pairs L) = 𝟙 := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      change turnSign a.2.1 * (turnSign a.2.1 * blockSign (pairs L)) = _
      rw [ih,mul_one]
      unfold turnSign
      rw [neg_mul_neg,sign_square]

theorem primitive_paired_block (p : N) (L : List TurnSite) (M : List TurnPair)
    (h : List.Perm L (pairs M)) (x : H p) :
    p3psWord p (blockCuts L) x = blockEval p L x :=
    primitive_unit_sign_block p L x ((block_sign_perm h).trans (pairs_sign M))


theorem block_sign_append (L M : List TurnSite) :
    blockSign (L ++ M) = blockSign L * blockSign M := by
    induction L with
    | nil => exact (one_mul _).symm
    | cons a L ih =>
      change turnSign a.2.1 * blockSign (L ++ M) =
        (turnSign a.2.1 * blockSign L) * blockSign M
      rw [ih,mul_assoc]

def markTurns (w c : TurnSite) (r : TreeN) : List TurnSite :=
    let L := r.map (fun _ => w)
    L ++ ([c] ++ ((L ++ L) ++ (L ++ [c])))

theorem mark_sign (w c : TurnSite) (r : TreeN) : blockSign (markTurns w c r) = 𝟙 := by
    unfold markTurns
    simp only [block_sign_append, blockSign, mul_one]
    rw [block_sign_square (r.map (fun _ => w)),one_mul,← mul_assoc,mul_mul_mul_comm,
        block_sign_square (r.map (fun _ => w)),one_mul]
    exact (neg_mul_neg _ _).trans (sign_square _)

theorem primitive_mark (p : N) (w c : TurnSite) (r : TreeN) (x : H p) :
    p3psWord p (blockCuts (markTurns w c r)) x = blockEval p (markTurns w c r) x :=
    primitive_unit_sign_block p _ x (mark_sign w c r)

end LocalStar.Rootless.PrimitiveStarParity
