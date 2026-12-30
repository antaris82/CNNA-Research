import Deflation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.WordPolar

theorem variance_bound (x D M : R) (hl : -D ≤ x) (hu : x ≤ M) :
        x*x ≤ D*M + (M + -D)*x := by
    have h₁ := TreeR.add_le_add_right D hl
    have h₂ := TreeR.add_le_add_right (-x) hu
    rw [neg_add_cancel] at h₁
    rw [add_neg_cancel] at h₂
    have h := TreeR.mul_le_mul_of_nonneg_left h₁ h₂
    rw [mul_zero] at h
    have hi : (x+D)*(M+ -x) + x*x = D*M+(M+ -D)*x := by
        let X := PE.var TreeN.zero
        let Y := PE.var TreeN.one
        let Z := PE.var (TreeN.succ TreeN.one)
        exact polyCheck_sound (lookup [x,D,M]) (show polyCheck
            ((X+Y)*(Z+ -X)+X*X) (Y*Z+(Z+ -Y)*X) = true from by decide +kernel)
    have h' := TreeR.add_le_add_right (x*x) h
    rw [zero_add,hi] at h'
    exact h'

variable {I : Type}

def moment (f : I → R) : List I → R
    | [] => 𝟘
    | i::is => f i + moment f is

def select (good : I → Bool) : List I → Option I
    | [] => none
    | i::is => if good i then some i else select good is

theorem selected (good : I → Bool) (xs : List I) (i : I) (h : select good xs = some i) :
        good i = true := by
    induction xs with
    | nil => cases h
    | cons j xs ih =>
        rw [select] at h
        split at h
        · rename_i hg
          cases h
          exact hg
        · exact ih h

theorem no_hit (d : I → R) (good : I → Bool) (D M : R)
        (hl : ∀ i, good i = false → -D ≤ d i) (hu : ∀ i, d i ≤ M)
        (xs : List I) (h : select good xs = none) :
        moment (fun i => d i*d i) xs ≤
            moment (fun _ => D*M) xs + (M+ -D)*moment d xs := by
    induction xs with
    | nil =>
        change (𝟘:R) ≤ 𝟘 + (M+ -D)*𝟘
        rw [mul_zero,add_zero]
        exact TreeR.le_refl _
    | cons i xs ih =>
        cases hi : good i with
        | true =>
            rw [select,ite_eq_left hi] at h
            cases h
        | false =>
            rw [select,hi,ite_eq_right Bool.false_ne_true] at h
            rw [moment,moment,moment,left_distrib,add_add_add_comm]
            exact TreeR.add_le_add (variance_bound (d i) D M (hl i hi) (hu i)) (ih h)

theorem certified_step (d : I → R) (good : I → Bool) (D M : R)
        (hl : ∀ i, good i = false → -D ≤ d i) (hu : ∀ i, d i ≤ M)
        (xs : List I) (hm : moment d xs = 𝟘)
        (hv : moment (fun _ => D*M) xs < moment (fun i => d i*d i) xs) :
        ∃ i, select good xs = some i ∧ good i = true := by
    cases he : select good xs with
    | none =>
        have h := no_hit d good D M hl hu xs he
        rw [hm,mul_zero,add_zero] at h
        exact False.elim (TreeR.not_lt_of_le h hv)
    | some i => exact ⟨i,rfl,selected good xs i he⟩

end CNNA.WordPolar
