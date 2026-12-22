import NativeEuler

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.NativeEuler

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival
local notation "cn" => (natCast : TreeN → Q)
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 600000

private theorem eps_nonnegR (i : TreeN) : 𝟘 ≤ E i := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (eps_nonneg _)

private theorem add_nn (x : F) {y : F} (hy : 𝟘 ≤ y) : x ≤ x+y := by
    have h := TreeR.add_le_add_left x hy
    rw [add_zero] at h
    exact h

private theorem dec {x : F} (hx : 𝟘 ≤ x) : 𝟙 + -x ≤ 𝟙 := by
    have h := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg hx)
    rw [neg_zero,add_zero] at h
    exact h

theorem pow_product (x y : F) (n : TreeN) : P (x*y) n = P x n*P y n := by
    induction n with
    | nil => exact (one_mul _).symm
    | cons j n ih =>
        cases j
        change (x*y)*P (x*y) n = x*P x n*(y*P y n)
        rw [ih,mul_mul_mul_comm x y]

private theorem eventually_order {f g : TreeN → F} {x y : F}
        (hf : ConvergesTo f x) (hg : ConvergesTo g y) (m : TreeN)
        (h : ∀ i, m ≤ₚ i → f i ≤ g i) : x ≤ y := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨l,hl⟩ := hf (s k)
    obtain ⟨j,hj⟩ := hg (s k)
    let i := TreeN.maxN m (TreeN.maxN l j)
    have hi : TreeN.maxN l j ≤ₚ i := TreeN.le_maxN_right _ _
    have h1 := (hl i (TreeN.le_of_maxN_le_left hi)).2
    have h2 := (hj i (TreeN.le_of_maxN_le_right hi)).1
    have h3 := TreeR.le_trans h1 (TreeR.add_le_add_right _
        (TreeR.le_trans (h i (TreeN.le_maxN_left _ _)) h2))
    rw [add_assoc,half] at h3
    exact h3

theorem euler_product (x y : F) (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y)
        (i : TreeN) (hi : (x+y)*E i ≤ 𝟙) :
        euler (x+y) i ≤ euler x i * euler y i ∧
        euler x i * euler y i ≤ euler (x+y) i + x*y*E i := by
    let a := x*E i
    let b := y*E i
    let u := 𝟙 + -a
    let v := 𝟙 + -b
    let w := 𝟙 + -(a+b)
    have ha : 𝟘 ≤ a := c109_mul_nonneg hx (eps_nonnegR _)
    have hb : 𝟘 ≤ b := c109_mul_nonneg hy (eps_nonnegR _)
    rw [right_distrib] at hi
    have hu : 𝟘 ≤ u := c109_sub_nonneg_of_le (TreeR.le_trans (add_nn _ hb) hi)
    have hv : 𝟘 ≤ v := c109_sub_nonneg_of_le
        (TreeR.le_trans (by change b ≤ a+b; rw [add_comm]; exact add_nn _ ha) hi)
    have hw : 𝟘 ≤ w := c109_sub_nonneg_of_le hi
    have hw' : w ≤ 𝟙 := dec (c109_add_nonneg ha hb)
    have hp : u*v ≤ 𝟙 := by
        have h1 := TreeR.mul_le_mul_of_nonneg_left hu (dec hb)
        rw [mul_one] at h1
        exact TreeR.le_trans h1 (dec ha)
    have he : u*v = w + a*b := by
        unfold u v w
        rw [right_distrib,one_mul,left_distrib,mul_one,neg_mul_neg,neg_add,
            ← add_assoc,← add_assoc,add_assoc 𝟙 (-b),add_comm (-b),← add_assoc 𝟙]
    have h1 := pow_le hw hw' (c109_mul_nonneg hu hv) hp (TreeR.le_refl (𝟘 : F))
        (by rw [add_zero,he]; exact add_nn _ (c109_mul_nonneg ha hb)) (twoPow i)
    have h2 := pow_le (c109_mul_nonneg hu hv) hp hw hw' (c109_mul_nonneg ha hb)
        (by rw [he]; exact TreeR.le_refl _) (twoPow i)
    have e : count (twoPow i)*(a*b) = x*y*E i := by
        unfold a b
        rw [← mul_assoc,exact_count,mul_assoc]
    rw [mul_zero,add_zero,pow_product] at h1
    rw [e,pow_product] at h2
    unfold euler
    rw [right_distrib x y]
    exact ⟨h1,h2⟩


theorem exp_add (x y u v : F) (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y)
        (hu : ExpNeg x u) (hv : ExpNeg y v) : ExpNeg (x+y) (u*v) := by
    obtain ⟨z,hz⟩ := exp_exists (x+y) (c109_add_nonneg hx hy)
    obtain ⟨m,hm⟩ := threshold (x+y) (c109_add_nonneg hx hy)
    have h1 := TreeR.converges_mul hu hv
    have h2 := eventually_order hz h1 m (fun i hi => (euler_product _ _ hx hy i (hm i hi)).1)
    have hc : ConvergesTo (fun i => E i) 𝟘 := by
        intro k
        refine ⟨k,?_⟩
        intro i hi
        rw [zero_add]
        exact ⟨ofQ_le_ofQ (eps_le_eps hi),c109_add_nonneg (eps_nonnegR _) (eps_nonnegR _)⟩
    have h3 := TreeR.converges_add hz (TreeR.converges_mul (omegaRealConverges_constant (x*y)) hc)
    rw [mul_zero,add_zero] at h3
    have h4 := eventually_order h1 h3 m (fun i hi => (euler_product _ _ hx hy i (hm i hi)).2)
    rw [TreeR.le_antisymm h4 h2]
    exact hz

theorem exp_zero : ExpNeg 𝟘 𝟙 := by
    have hp (n : TreeN) : P (𝟙 : F) n = 𝟙 := by
        induction n with
        | nil => rfl
        | cons j n ih =>
            cases j
            change (𝟙 : F)*P 𝟙 n = 𝟙
            rw [one_mul,ih]
    have he : euler 𝟘 = (fun _ => 𝟙) := by
        funext i
        rw [euler,zero_mul,neg_zero,add_zero,hp]
    unfold ExpNeg
    rw [he]
    exact omegaRealConverges_constant _

theorem scaled_zero (n : TreeN → TreeN)
        (hn : ConvergesTo (fun b => EarlyInlet.scaledTime b (n b)) 𝟘) :
        ConvergesTo (fun b => P (R b) (n b)) 𝟙 ∧
        ConvergesTo (fun b => gain b (n b)) 𝟘 := by
    have h : ExpNeg (ofQ sixteenQ * 𝟘) 𝟙 := by rw [mul_zero]; exact exp_zero
    have hg := scaled_gain n 𝟘 𝟙 hn h
    rw [add_neg_cancel] at hg
    exact ⟨scaled_survival n 𝟘 𝟙 hn h,hg⟩

theorem scaled_sum (τ σ u v : F) (ht : 𝟘 ≤ τ) (hs : 𝟘 ≤ σ)
        (hu : ExpNeg (ofQ sixteenQ * τ) u) (hv : ExpNeg (ofQ sixteenQ * σ) v) :
        ExpNeg (ofQ sixteenQ * (τ+σ)) (u*v) := by
    rw [left_distrib]
    exact exp_add _ _ _ _ (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) ht)
        (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hs) hu hv

end CNNA.NativeEuler
