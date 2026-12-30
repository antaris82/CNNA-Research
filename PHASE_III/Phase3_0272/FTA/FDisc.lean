import Phase3_0272.FTA.FFactors

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

def sample (k : TreeN) (z : Z) : Point := (approxAt z.1 (s k),approxAt z.2 (s k))

theorem sampleErr (z : Z) (k : TreeN) : M (embedded (sample k z) + -value z) ≤ δ k := by
    refine TreeR.le_trans (norm_box _) (TreeR.le_trans (aa (absErr z.1 (s k)) (absErr z.2 (s k))) ?_)
    rw [twice]
    exact refl _

theorem reverseM (x y : C) : M (x + -y) = M (y + -x) := by
    rw [← negM,neg_sub']

theorem addGap (x y : C) : M x ≤ M (x + -y) + M y := by
    have h := triangle (x + -y) y
    rw [add_assoc,neg_add_cancel,add_zero] at h
    exact h

def coarse (z : Z) : Q := 𝟙+(abs (sample o z).1+abs (sample o z).2)
def disc : List Z → Q
    | [] => 𝟙
    | z::zs => coarse z + disc zs

theorem coarseBound (z : Z) : M (value z) ≤ ofQ (coarse z) := by
    unfold coarse
    rw [ofQ_add,ofQ_one,ofQ_add,← absR_ofQ,← absR_ofQ]
    have h := addGap (value z) (embedded (sample o z))
    rw [reverseM] at h
    exact TreeR.le_trans h (aa (TreeR.le_trans (sampleErr z o) (unitD o))
        (norm_box (embedded (sample o z))))

theorem discBound (rs : List Z) : 𝟙 + weight (rs.map value) ≤ ofQ (disc rs) := by
    induction rs with
    | nil =>
        change 𝟙 + (𝟘:F) ≤ ofQ 𝟙
        rw [add_zero,ofQ_one]
        exact refl _
    | cons x xs ih =>
        rw [List.map_cons,weight,disc,ofQ_add,add_left_comm]
        exact aa (coarseBound x) ih

def grid (rs : List Z) (k : TreeN) := rs.map (sample k)

theorem discPositive (rs : List Z) : (𝟘:F) ≤ ofQ (disc rs) :=
    TreeR.le_trans (sums (weak z1) (wn _)) (discBound rs)

theorem inDisc (rs : List Z) (k : TreeN) (u : Point) (hu : u ∈ grid rs k) :
        M (embedded u) ≤ ofQ (disc rs) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    exact TreeR.le_trans (addGap _ (value r)) (TreeR.le_trans
        (aa (TreeR.le_trans (sampleErr r k) (unitD k))
            (weightBound _ _ (List.mem_map.mpr ⟨r,hr,rfl⟩))) (discBound rs))

def budget (b : Q) : TreeN → Q
    | [] => 𝟙
    | _::n => (𝟙 + (b+b))*budget b n

def dyadicCap (e : Q) : {m : TreeN // e ≤ natCast (twoPow m)} := by
    let x := levels.search (fun m => decide (e ≤ natCast (twoPow m))) (by
        exact ⟨archBound e,decide_eq_true (TOField.le_trans (le_archBound e)
            (natCast_le (TreeN.le_of_lt (lt_twoPow _))))⟩)
    exact ⟨x.val,of_decide_eq_true x.property⟩

theorem budgetPos (b : Q) (h : (𝟘:F) ≤ ofQ b) (n : TreeN) :
        (𝟘:F) ≤ ofQ (budget b n) := by
    induction n with
    | nil =>
        rw [budget,ofQ_one]
        exact weak z1
    | cons j n ih =>
        rw [budget,ofQ_mul,ofQ_add,ofQ_add,ofQ_one]
        exact prod (sums (weak z1) (sums h h)) ih

theorem fitBound (b : Q) (m : TreeN) (hm : 𝟙+(b+b) ≤ natCast (twoPow m))
        (hb : (𝟘:F) ≤ ofQ b) (n j : TreeN) :
        δ (j+m*n) * ofQ (budget b n) ≤ δ j := by
    induction n with
    | nil =>
        change δ (j+m*o) * ofQ 𝟙 ≤ _
        rw [TreeN.mul_zero,TreeN.add_zero,ofQ_one,mul_one]
        exact refl _
    | cons l n ih =>
        cases l
        let k := j + m*n
        have h : δ (k+m) * ofQ (𝟙+(b+b)) ≤ δ k := by
            unfold δ
            rw [← ofQ_mul,mul_comm]
            apply ofQ_le_ofQ
            exact TOField.le_trans (TOField.mul_le_mul_of_nonneg_right (eps_nonneg _) hm)
                (by rw [natCast_twoPow_mul_eps_add]; exact TOField.le_refl _)
        change δ (j+m*s n) * ofQ ((𝟙+(b+b))*budget b n) ≤ _
        rw [TreeN.mul_succ,TreeN.add_comm m,← TreeN.add_assoc,ofQ_mul,← mul_assoc]
        exact TreeR.le_trans (mr (budgetPos b hb n) h) ih

def fit (b : Q) (hb : (𝟘:F) ≤ ofQ b) (n j : TreeN) :
        {k : TreeN // δ k * ofQ (budget b n) ≤ δ j} := by
    let m := dyadicCap (𝟙+(b+b))
    exact ⟨_,fitBound b m.val m.property hb n j⟩

end CNNA.WordPolar.Track.FTA
