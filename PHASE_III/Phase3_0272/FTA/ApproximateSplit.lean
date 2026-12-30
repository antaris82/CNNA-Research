import Phase3_0272.FTA.LeadingCoefficient
import Phase3_0263.NativePhaseMetric

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless SComplex
namespace CNNA.WordPolar.Track
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "M" => r86D_complexModulus
local notation "δ" => (fun k => (ofQ (eps k) : R))
local notation "ρ" => CNNA.NativePhaseMetric.dist

theorem im_abs (z : C) : absR z.2 ≤ M z := by
    have hu := r87C_absRe_le_modulus (z.2,z.1)
    change absR z.2 ≤ r84C_sqrtR (z.2*z.2 + z.1*z.1) at hu
    rw [add_comm] at hu
    exact hu

theorem box_small (z : R) (n : TreeN) (h : absR z ≤ δ n) : small n z := by
    have hl := TreeR.add_le_add_left z (TreeR.le_trans (neg_le_absR z) h)
    rw [add_neg_cancel] at hl
    exact ⟨TreeR.le_trans (le_absR z) h,hl⟩

theorem mod_test (z : C) (n : TreeN) (h : M z ≤ δ n) : test n z :=
    ⟨box_small _ _ (TreeR.le_trans (r87C_absRe_le_modulus z) h),
     box_small _ _ (TreeR.le_trans (im_abs z) h)⟩

theorem norm_le (u v : Point) :
        ofQ (radius u v) ≤ M (embedded u + -embedded v) := by
    have h₁ := r87C_absRe_le_modulus (embedded u + -embedded v)
    have h₂ := im_abs (embedded u + -embedded v)
    change absR (ofQ u.1 + -ofQ v.1) ≤ _ at h₁
    change absR (ofQ u.2 + -ofQ v.2) ≤ _ at h₂
    rw [← TreeR.ofQ_neg,← TreeR.ofQ_add,absR_ofQ] at h₁ h₂
    unfold radius
    split
    · exact h₂
    · exact h₁

def splitAt (xs : List Point) (u : Point) := factors (𝟙:C) (xs.map embedded) (embedded u)

theorem product_le (xs : List Point) (u : Point) :
        ofQ (product (radius u) xs) ≤ M (splitAt xs u) := by
    induction xs with
    | nil =>
        change ofQ (𝟙:QStar) ≤ M (𝟙:C)
        rw [TreeR.ofQ_one]
        have h : r173RotationUnit (𝟙:C) := by
            change (𝟙:R)*𝟙 + 𝟘*𝟘 = 𝟙
            rw [one_mul,zero_mul,add_zero]
        rw [NativePhaseMetric.mod_unit _ h]
        exact TreeR.le_refl _
    | cons v xs ih =>
        change ofQ (radius u v * product (radius u) xs) ≤
            M (r173RotationMul (embedded u + -embedded v) (splitAt xs u))
        rw [TreeR.ofQ_mul,NativePhaseMetric.mod_mul]
        have hr : 𝟘 ≤ ofQ (radius u v) := by
            rw [← TreeR.ofQ_zero]
            exact TreeR.ofQ_le_ofQ (TOField.le_trans (abs_nonneg _) (fst_le _ _))
        refine TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hr ih) ?_
        rw [mul_comm,mul_comm (M (embedded u + -embedded v))]
        exact TreeR.mul_le_mul_of_nonneg_left (r86D_complexModulus_nonneg _) (norm_le u v)

theorem zero_on_list (xs : List Point) (u : Point) (hu : u ∈ xs) :
        splitAt xs u = 𝟘 := by
    induction xs with
    | nil => cases hu
    | cons v xs ih =>
        change (embedded u + -embedded v) * splitAt xs u = 𝟘
        cases hu with
        | head => rw [add_neg_cancel,zero_mul]
        | tail _ hv => rw [ih hv,mul_zero]

theorem constant_product (xs : List Point) (k : TreeN) :
        product (fun _ => eps k) xs = eps (k * Word.depth xs) := by
    induction xs with
    | nil =>
        change (𝟙:QStar) = eps (k*o)
        rw [TreeN.mul_zero,eps_zero]
    | cons v xs ih =>
        change eps k * product (fun _ => eps k) xs = eps (k*s (Word.depth xs))
        rw [ih,TreeN.mul_succ,eps_add]

def precision (d k : TreeN) := s (s (s k * s d))

theorem precision_ge (d k : TreeN) : TreeN.PathLE k (precision d k) := by
    unfold precision
    rw [TreeN.mul_succ]
    exact TreeN.le_trans (TreeN.le_succ k) (TreeN.le_trans (TreeN.le_add _ _)
        (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))

theorem precision_next (d k : TreeN) : TreeN.PathLE (precision d k) (precision d (s k)) := by
    unfold precision
    apply TreeN.PathLE.succ_le
    apply TreeN.PathLE.succ_le
    rw [TreeN.succ_mul (s k),TreeN.add_comm (s d)]
    exact TreeN.le_add _ _

theorem slack (d k : TreeN) : δ (precision d k) + δ (precision d (s k)) < δ (s k * s d) := by
    have h := TreeR.add_le_add_left (δ (precision d k))
        (TreeR.ofQ_le_ofQ (eps_le_eps (K := QStar) (precision_next d k)))
    have he : δ (precision d k) + δ (precision d k) = δ (s (s k * s d)) := by
        unfold precision
        rw [← TreeR.ofQ_add,eps_succ_add]
    rw [he] at h
    exact TreeR.lt_of_le_of_lt h (TreeR.ofQ_lt_ofQ (eps_succ_lt _))

structure Approximation (cs : List C) (d : TreeN) where
    nodes : TreeN → List Point
    cardinal : ∀ i, Word.depth (nodes i) = s d
    region : Point → Prop
    inside : ∀ i u, u ∈ nodes i → region u
    error : ∀ i u, region u → ρ (horner 𝟙 cs (embedded u)) (splitAt (nodes i) u) ≤ δ (precision d i)

namespace Approximation
variable {cs : List C} {d : TreeN}

theorem residual (D : Approximation cs d) (k : TreeN) (u : Point) (hu : u ∈ D.nodes k) :
        M (horner 𝟙 cs (embedded u)) ≤ δ (precision d k) := by
    have h := D.error k u (D.inside k u hu)
    rw [zero_on_list _ _ hu] at h
    change M (horner 𝟙 cs (embedded u) + -(𝟘:C)) ≤ _ at h
    rw [neg_zero,add_zero] at h
    exact h

theorem step (D : Approximation cs d) (k : TreeN) (u : Point) (hu : u ∈ D.nodes k) :
        product (radius u) (D.nodes (s k)) <
        product (fun _ => eps (s k)) (D.nodes (s k)) := by
    let x := horner 𝟙 cs (embedded u)
    let y := splitAt (D.nodes (s k)) u
    have h := NativePhaseMetric.dist_triangle (𝟘:C) x y
    rw [NativePhaseMetric.dist_symm 𝟘 x,NativePhaseMetric.dist_symm 𝟘 y] at h
    change M (y + -(𝟘:C)) ≤ M (x + -(𝟘:C)) + ρ x y at h
    rw [neg_zero,add_zero,add_zero] at h
    have hb := TreeR.le_trans (product_le (D.nodes (s k)) u)
        (TreeR.le_trans h (TreeR.add_le_add (D.residual k u hu) (D.error (s k) u (D.inside k u hu))))
    rw [constant_product,D.cardinal]
    exact TreeR.lt_of_ofQ_lt (TreeR.lt_of_le_of_lt hb (slack d k))

theorem root_exists (D : Approximation cs d) : ∃ x : C, horner 𝟙 cs x = 𝟘 := by
    have h : ∃ u, u ∈ D.nodes [] := by
        have h₀ := D.cardinal []
        cases e : D.nodes [] with
        | nil => rw [e] at h₀; cases h₀
        | cons a xs => exact ⟨a,List.Mem.head _⟩
    obtain ⟨u,hu⟩ := h
    let W : Mesh := ⟨D.nodes,u,hu,D.step⟩
    refine ⟨W.limit,W.vanishes _ _ ?_⟩
    intro k v hv
    exact mod_test _ _ (TreeR.le_trans (D.residual k v hv)
        (TreeR.ofQ_le_ofQ (eps_le_eps (precision_ge d k))))

end Approximation

def ApproximateMonic := ∀ (c : C) (cs : List C),
    Nonempty (Approximation (c::cs) (Word.depth cs))

theorem from_approximate (h : ApproximateMonic) : UnitSplitting := by
    apply normalize
    intro c cs
    obtain ⟨D⟩ := h c cs
    exact D.root_exists

end CNNA.WordPolar.Track
