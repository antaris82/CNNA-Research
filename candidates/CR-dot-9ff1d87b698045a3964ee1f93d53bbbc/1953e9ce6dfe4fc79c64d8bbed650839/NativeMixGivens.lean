import NativeMixFixedPlane

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixGivens
open NativeMixEntry NativeMixBinding NativeMixOrbit NativeMixFixedBasis NativeMixFixedPlane NativeMixTurn
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "d" => r86C_haarDist
local notation "cap" => MarkerModulus.precision
local notation "run" => PrimitiveConjugateMark.run
local notation "s" => TreeN.succ
local notation "C" => r173RotationCoord

def width (i j k : TreeN) : TreeN :=
    TreeN.maxN (TreeN.maxN i j)
      (TreeN.maxN (MarkerModulus.threshold (s (s (s (s k)))))
        (NativeMixModulus.threshold (NativeMixAngleBudget.precision ((s (s k))+(s (s k))))))

theorem width_left (i j k : TreeN) : TreeN.PathLE i (width i j k) :=
    TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_left _ _)
theorem width_right (i j k : TreeN) : TreeN.PathLE j (width i j k) :=
    TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_left _ _)
theorem width_marker (i j k : TreeN) :
    TreeN.PathLE (MarkerModulus.threshold (s (s (s (s k))))) (width i j k) :=
    TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_right _ _)
theorem width_angle (i j k : TreeN) :
    TreeN.PathLE (NativeMixModulus.threshold (NativeMixAngleBudget.precision ((s (s k))+(s (s k))))) (width i j k) :=
    TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_right _ _)

theorem shrink (x : F) (m : TreeN) (hx : x ≤ cap (m+m)) : x ≤ cap m := by
    have hc := TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (eps_nonneg (K := QStar) m)) (ofQ_le_ofQ (eps_le_one (K := QStar) m))
    rw [ofQ_one,mul_one,← ofQ_mul,← eps_add] at hc
    exact TreeR.le_trans hx hc

theorem sibling (p v : N) (i j k : TreeN) (hne : i ≠ j) (q : QStar) (y : F)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hy : 𝟘 ≤ y) (hu : ofQ q*ofQ q+y*y = 𝟙) :
    ∃ word : List OmegaHaarAnchorIndex, ∀ x : C, r173RotationUnit x →
      d p (run p word (frame p (U p (v,j)) (U p (v,i)) x))
        (frame p (U p (v,j)) (U p (v,i)) (r173RotationMul (ofQ q,y) x)) ≤ cap k := by
    let b := width i j k
    let c : Child (r248Arity b) := ⟨i,TreeN.lt_succ_of_le (TreeN.le_trans (width_left i j k) (TreeN.le_succ b))⟩
    let e : Child (r248Arity b) := ⟨j,TreeN.lt_succ_of_le (TreeN.le_trans (width_right i j k) (TreeN.le_succ b))⟩
    let beta := siblingBeta b
    have hbeta := (beta_square_width b _ (width_marker i j k)).1
    have hbeta' := shrink _ _ hbeta
    have hm : ofQ beta*ofQ beta ≤ 𝟙 := TreeR.le_trans hbeta' (ofQ_le_ofQ (eps_le_one _))
    let r := r84C_sqrtR (mass (ofQ beta))
    have hr := r84C_sqrtR_square _ (mass_nonneg _ hm)
    have hangle := (NativeMixModulus.native_bounds b _ (width_angle i j k)).1
    exact fixed_plane p (sourceMark v b e) (targetMark (v,i)) (U p (v,j)) beta r k q y
      (sibling_pair p v b c e (fun h => hne (congrArg Child.idx h))) hr (r84C_sqrtR_nonneg _)
      hangle.1 hangle.2.1 hq hq1 hy hu hangle.2.2 hbeta hbeta'
      (root_width_distance p v b e _ (width_marker i j k))

theorem child (p v : N) (j i k : TreeN) (q : QStar) (y : F)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hy : 𝟘 ≤ y) (hu : ofQ q*ofQ q+y*y = 𝟙) :
    ∃ word : List OmegaHaarAnchorIndex, ∀ x : C, r173RotationUnit x →
      d p (run p word (frame p (U p (v,j)) (U p (omegaStep TreeN.zero v j,i)) x))
        (frame p (U p (v,j)) (U p (omegaStep TreeN.zero v j,i)) (r173RotationMul (ofQ q,y) x)) ≤ cap k := by
    let b := width i j k
    let c : Child (r248Arity b) := ⟨i,TreeN.lt_succ_of_le (TreeN.le_trans (width_left i j k) (TreeN.le_succ b))⟩
    let e : Child (r248Arity b) := ⟨j,TreeN.lt_succ_of_le (TreeN.le_trans (width_right i j k) (TreeN.le_succ b))⟩
    let beta := childBeta b
    have hbeta := (beta_square_width b _ (width_marker i j k)).2
    have hbeta' := shrink _ _ hbeta
    have hm : ofQ beta*ofQ beta ≤ 𝟙 := TreeR.le_trans hbeta' (ofQ_le_ofQ (eps_le_one _))
    let r := r84C_sqrtR (mass (ofQ beta))
    have hr := r84C_sqrtR_square _ (mass_nonneg _ hm)
    have hangle := (NativeMixModulus.native_bounds b _ (width_angle i j k)).2
    exact fixed_plane p (sourceMark v b e) (targetMark (omegaStep TreeN.zero v j,i)) (U p (v,j)) beta r k q y
      (child_pair p v b e c) hr (r84C_sqrtR_nonneg _)
      hangle.1 hangle.2.1 hq hq1 hy hu hangle.2.2 hbeta hbeta'
      (root_width_distance p v b e _ (width_marker i j k))

end LocalStar.Rootless.NativeMixGivens
