import H17SerialLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag
namespace CNNA.H17Statistics

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
set_option maxHeartbeats 90000
set_option maxRecDepth 8192

inductive Outcome where
    | none
    | aOnly
    | bOnly
    | both

def steady : Outcome → TreeN → F
    | .aOnly => lane false
    | .bOnly => lane true
    | .none => fun _ => 𝟘
    | .both => fun _ => 𝟘

def first : Outcome → F
    | .none => 𝟙
    | _ => 𝟘

def original (i : Outcome) : TreeN → F
    | [] => first i
    | _::n => steady i n

def pairSteady (i j : Outcome) (n : TreeN) : F := steady i n*steady j (s n)
def pairOriginal (i j : Outcome) (n : TreeN) : F := original i n*original j (s n)

def table : Outcome → Outcome → F
    | .aOnly,.aOnly => adjacentLaw false false
    | .aOnly,.bOnly => adjacentLaw false true
    | .bOnly,.aOnly => adjacentLaw true false
    | .bOnly,.bOnly => adjacentLaw true true
    | _,_ => 𝟘

theorem steady_bdd (i : Outcome) : Bdd (steady i) := by
    cases i
    · exact fun _ => ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
    · exact lane_bdd false
    · exact lane_bdd true
    · exact fun _ => ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩

theorem original_bdd (i : Outcome) : Bdd (original i) := by
    intro n
    cases n with
    | nil =>
        cases i
        · change 𝟘 ≤ (𝟙:F) ∧ (𝟙:F) ≤ 𝟙; exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩
        · change 𝟘 ≤ (𝟘:F) ∧ (𝟘:F) ≤ 𝟙; exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
        · change 𝟘 ≤ (𝟘:F) ∧ (𝟘:F) ≤ 𝟙; exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
        · change 𝟘 ≤ (𝟘:F) ∧ (𝟘:F) ≤ 𝟙; exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
    | cons h n => exact steady_bdd i n

theorem pair_bound (i j : Outcome) : Bdd (pairSteady i j) := by
    intro n
    have hi := steady_bdd i n
    have hj := steady_bdd j (s n)
    unfold pairSteady
    refine ⟨r84C_mul_nonneg hi.1 hj.1,?_⟩
    have h := TreeR.mul_le_mul_of_nonneg_left hi.1 hj.2
    rw [mul_one] at h
    exact TreeR.le_trans h hi.2

theorem original_pair_bound (i j : Outcome) : Bdd (pairOriginal i j) := by
    intro n
    have hi := original_bdd i n
    have hj := original_bdd j (s n)
    unfold pairOriginal
    refine ⟨r84C_mul_nonneg hi.1 hj.1,?_⟩
    have h := TreeR.mul_le_mul_of_nonneg_left hi.1 hj.2
    rw [mul_one] at h
    exact TreeR.le_trans h hi.2

theorem steady_mean (i j : Outcome) : Mean (pairSteady i j) (table i j) := by
    have zeroL (i j : Outcome) (h : ∀ n, steady i n = 𝟘) :
        Mean (pairSteady i j) 𝟘 := by
        apply (Mean.const 𝟘).congr
        intro n
        rw [pairSteady,h,zero_mul]
    have zeroR (i j : Outcome) (h : ∀ n, steady j n = 𝟘) :
        Mean (pairSteady i j) 𝟘 := by
        apply (Mean.const 𝟘).congr
        intro n
        rw [pairSteady,h,mul_zero]
    cases i
    · cases j <;> exact zeroL _ _ (fun _ => rfl)
    · cases j
      · exact zeroR _ _ (fun _ => rfl)
      · exact joint_mean false false
      · exact joint_mean false true
      · exact zeroR _ _ (fun _ => rfl)
    · cases j
      · exact zeroR _ _ (fun _ => rfl)
      · exact joint_mean true false
      · exact joint_mean true true
      · exact zeroR _ _ (fun _ => rfl)
    · cases j <;> exact zeroL _ _ (fun _ => rfl)

theorem original_total (i j : Outcome) (n : TreeN) :
    total (pairOriginal i j) (s n) = pairOriginal i j o+total (pairSteady i j) n := by
    induction n with
    | nil =>
        change 𝟘+pairOriginal i j o = pairOriginal i j o+𝟘
        rw [zero_add,add_zero]
    | cons h n ih =>
        cases h
        change total (pairOriginal i j) (s n)+pairSteady i j n =
            pairOriginal i j o+(total (pairSteady i j) n+pairSteady i j n)
        rw [ih,add_assoc]

theorem original_replace (i j : Outcome) (n : TreeN) :
    Tiny (total (pairOriginal i j) n + -total (pairSteady i j) n) 𝟙 := by
    cases n with
    | nil =>
        change Tiny (𝟘+ -𝟘) 𝟙
        rw [neg_zero,add_zero]
        exact band_diff ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
            ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
    | cons h n =>
        cases h
        change Tiny (total (pairOriginal i j) (s n) + -(total (pairSteady i j) n+pairSteady i j n)) 𝟙
        rw [original_total,neg_add,add_assoc,← add_assoc (total (pairSteady i j) n),add_neg_cancel,zero_add]
        exact band_diff (original_pair_bound i j o) (pair_bound i j n)

theorem original_mean (i j : Outcome) : Mean (pairOriginal i j) (table i j) :=
    (steady_mean i j).replace (original_replace i j)

theorem original_limit (i j : Outcome) : ConvergesTo (average (pairOriginal i j)) (table i j) :=
    (original_mean i j).converges

theorem original_partition (n : TreeN) :
    original .none n + original .aOnly n + (original .bOnly n + original .both n) = 𝟙 := by
    cases n with
    | nil => change 𝟙+𝟘+(𝟘+𝟘)=𝟙; rw [add_zero,add_zero,add_zero]
    | cons h n =>
        cases h
        change 𝟘+lane false n+(lane true n+𝟘)=𝟙
        rw [zero_add,add_zero,complement]

end CNNA.H17Statistics
