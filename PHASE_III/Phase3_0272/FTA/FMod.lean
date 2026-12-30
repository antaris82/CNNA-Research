import Phase3_0272.FTA.FScale
import Phase3_0272.FTA.ApproximateSplit
import LocalStar.FiveNonSquare

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

theorem nz (x : C) : 𝟘 ≤ M x := r86D_complexModulus_nonneg _
theorem times (x y : C) : M (x*y) = M x * M y := NativePhaseMetric.mod_mul _ _
theorem triangle (x y : C) : M (x+y) ≤ M x + M y := NativePhaseMetric.mod_add _ _
theorem negM (x : C) : M (-x) = M x := NativePhaseMetric.mod_neg _
theorem zeroM : M (𝟘:C) = 𝟘 := NativePhaseMetric.mod_zero
theorem oneM : M (𝟙:C) = 𝟙 := by
    change M (real 𝟙) = _
    rw [real_modulus,absR_of_nonneg (weak z1)]
theorem unitM {x : C} (h : x*x = -𝟙) : M x = 𝟙 := by
    have H := congrArg r86D_complexModulus h
    rw [times,negM,oneM] at H
    exact TreeR.le_antisymm (r67C_le_of_sq_le _ _ (weak z1) (by rw [H,one_mul]; exact refl _))
        (r67C_le_of_sq_le _ _ (nz x) (by rw [H,one_mul]; exact refl _))

def I : C := (𝟘,𝟙)

theorem ii : I*I = -𝟙 := by
    change ((𝟘:F)*𝟘 + -(𝟙*𝟙), (𝟙:F)*𝟘+𝟘*𝟙) = (-(𝟙:F),-(𝟘:F))
    rw [zero_mul,one_mul,zero_add,one_mul,zero_mul,add_zero,neg_zero]

theorem norm_box (x : C) : M x ≤ absR x.1 + absR x.2 := by
    have hx : real x.1 + I*real x.2 = x := by
        apply Prod.ext
        · change x.1+(𝟘*x.2 + -(𝟙*𝟘)) = x.1
          rw [zero_mul,one_mul,neg_zero,add_zero,add_zero]
        · change 𝟘+(𝟙*x.2 + 𝟘*𝟘) = x.2
          rw [one_mul,zero_mul,add_zero,zero_add]
    have h := triangle (real x.1) (I*real x.2)
    rw [hx,times,unitM ii,one_mul,real_modulus,real_modulus] at h
    exact h

theorem negLT {x y : F} (h : x < y) : -y < -x := by
    apply sback (c := y+x)
    rw [← add_assoc,neg_add_cancel,zero_add,add_left_comm (-x),neg_add_cancel,add_zero]
    exact h

theorem signs {x d : F} (hd : 𝟘 < d) (h : d < absR x) : x < -d ∨ -x < -d := by
    have hm := negLT hd
    rw [neg_zero] at hm
    have neg (hx : x < 𝟘) : x < -d := by
        have hp := negLT hx
        rw [neg_zero] at hp
        rw [← absR_neg,absR_of_nonneg (weak hp)] at h
        have he := negLT h
        rw [neg_neg] at he
        exact he
    rcases lt_cotrans x hm with ha|hb
    · have h0 := TreeR.le_of_not_lt (fun hx => TreeR.not_lt_of_le (weak ha) (neg hx))
      rw [absR_of_nonneg h0] at h
      exact .inr (negLT h)
    · exact .inl (neg hb)

theorem split_sum {x y d : F} (h : d+d < x+y) : d < x ∨ d < y := by
    rcases lt_cotrans (x+d) h with hp|hp
    · exact .inl (sback hp)
    · rw [add_comm x,add_comm x] at hp
      exact .inr (sback hp)

def pw (x : C) : TreeN → C
    | [] => 𝟙
    | _::n => x * pw x n

theorem pq (x : C) (k l : TreeN) : pw x (k+l) = pw x k * pw x l := by
    induction k with
    | nil => exact (one_mul _).symm
    | cons j k ih =>
        cases j
        change pw x (s k+l) = _
        rw [TreeN.succ_add]
        change x*pw x (k+l) = (x*pw x k)*pw x l
        rw [ih,mul_assoc]

theorem power_mul (x y : C) (k : TreeN) : pw (x*y) k = pw x k * pw y k := by
    induction k with
    | nil => exact (one_mul _).symm
    | cons j k ih =>
        change x*y*pw (x*y) k = x*pw x k*(y*pw y k)
        rw [ih,mul_mul_mul_comm]

theorem powerOne (k : TreeN) : pw 𝟙 k = 𝟙 := by
    induction k with
    | nil => rfl
    | cons _ k ih => exact (one_mul _).trans ih

theorem powerReal (x : F) (k : TreeN) : pw (real x) k = real (powR x k) := by
    induction k with
    | nil => rfl
    | cons _ k ih =>
        change real x * pw (real x) k = real (x * powR x k)
        rw [ih,real_mul]

theorem powerMag (x : C) (k : TreeN) : M (pw x k) = powR (M x) k := by
    induction k with
    | nil => exact oneM
    | cons _ k ih =>
        change M (x * pw x k) = M x * powR (M x) k
        rw [times,ih]

theorem oddTurn (n : TreeN) : pw I (s (n+n)) = I ∨ pw I (s (n+n)) = -I := by
    induction n with
    | nil => exact .inl (mul_one _)
    | cons j n ih =>
        cases j
        change pw I (s (s n+s n)) = I ∨ pw I (s (s n+s n)) = -I
        rw [TreeN.succ_add,TreeN.add_succ]
        change I*(I*pw I (s (n+n))) = I ∨ I*(I*pw I (s (n+n))) = -I
        rw [← mul_assoc,ii,neg_mul,one_mul]
        rcases ih with H|H
        · exact .inr (congrArg _ H)
        · exact .inl (by rw [H,neg_neg])

theorem turn (k : TreeN) (hk : TreeN.PathLT o k) :
        ∃ g : C, 𝟘 ≤ g.2 ∧ M g = 𝟙 ∧ (pw g k = I ∨ pw g k = -I) := by
    suffices ∀ n j, TreeN.PathLT j n → TreeN.PathLT o j →
            ∃ g : C, 𝟘 ≤ g.2 ∧ M g = 𝟙 ∧ (pw g j = I ∨ pw g j = -I) from
        this (s k) k (TreeN.lt_succ_self k) hk
    intro n
    induction n with
    | nil => exact fun j h => False.elim (TreeN.not_lt_zero j h)
    | cons c n ih =>
        cases c
        intro j hj hp
        obtain ⟨m, hm|hm⟩ := LocalStar.FiveSq.tn_parity j
        · rw [hm] at hp hj
          have mp : TreeN.PathLT o m := TreeN.pos_of_ne_zero (fun e => by
              rw [e,TreeN.zero_add] at hp
              exact TreeN.lt_irrefl _ hp)
          obtain ⟨g,b,u,v⟩ := ih m (TreeN.lt_of_lt_of_le (TreeN.lt_add_of_pos mp)
              (TreeN.le_of_lt_succ hj)) mp
          let r := r86D_upperCandidate g
          have rr : r*r = g := r87C_upper_root _ b
          refine ⟨r,r86D_upperCandidate_im_nonneg _,?_,?_⟩
          · have a := congrArg r86D_complexModulus rr
            rw [times,u] at a
            exact TreeR.le_antisymm (r67C_le_of_sq_le _ _ (weak z1) (by rw [a,one_mul];exact refl _))
                (r67C_le_of_sq_le _ _ (nz r) (by rw [a,one_mul]; exact refl _))
          · rw [hm,pq,← power_mul,rr]
            exact v
        · rw [hm]
          exact ⟨I,weak z1,unitM ii,oddTurn m⟩

end CNNA.WordPolar.Track.FTA
