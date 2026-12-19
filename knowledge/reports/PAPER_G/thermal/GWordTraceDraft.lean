import GWordPartitionDraft
import Phase3_0095.HaarFullMatrix

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Rootless

open Energy

section

variable (b : TreeN) (L : List (Word (Child (TreeN.succ b)))) (r : QStar)
local notation "M" => p3csHaarMatrix b
local notation "I" => p3csHaarIndex b
local notation "S" => p3csHaarIndexList b L
local notation "op" => p3csHaarMul b L

def gWordWeight (i : I) : QStar := c34Pow r (Word.depth i.1)

def gWordTrace (A : M) : QStar :=
    sumL S (fun i => gWordWeight b r i * A i i)

def gWordTwist (A : M) : M :=
    fun i j => gWordWeight b r i * (A i j * inv (gWordWeight b r j))

theorem g_word_trace_pos (hr : 𝟘 ≤ r) (A : M) :
    𝟘 ≤ gWordTrace b L r (op (fun i j => A j i) A) := by
    apply sumL_nonneg
    intro i _
    apply mul_nonneg (c34_pow_nonneg hr _)
    apply sumL_nonneg
    intro j _
    exact mul_self_nonneg _

private theorem g_word_weight_pos (hr : 𝟘 < r) (i : I) : 𝟘 < gWordWeight b r i := by
    unfold gWordWeight
    induction Word.depth i.1 with
    | nil => exact zero_lt_one
    | cons h n ih => exact mul_pos ih hr

theorem g_word_twist_entry (hr : 𝟘 < r) (A : M) (i j : I) :
    gWordWeight b r j * gWordTwist b r A i j = gWordWeight b r i * A i j := by
    rw [gWordTwist, mul_left_comm, mul_left_comm (gWordWeight b r j),
      TField.mul_inv_cancel' (ne_zero_of_pos (g_word_weight_pos b r hr j)), mul_one]

theorem g_word_trace_balance (hr : 𝟘 < r) (A B : M) :
    gWordTrace b L r (op A B) = gWordTrace b L r (op B (gWordTwist b r A)) := by
    unfold gWordTrace p3csHaarMul
    calc
        _ = sumL S (fun i => sumL S (fun j => gWordWeight b r i * (A i j * B j i))) :=
            sumL_congr (fun i _ => (sumL_mul_left S _ _).symm)
        _ = sumL S (fun j => sumL S (fun i => gWordWeight b r i * (A i j * B j i))) :=
            sumL_swap S S _
        _ = _ := by
            apply sumL_congr
            intro j _
            rw [← sumL_mul_left]
            apply sumL_congr
            intro i _
            rw [mul_comm (B j i), ← mul_assoc, ← mul_assoc, g_word_twist_entry b r hr]

theorem g_word_trace_raise (hr : 𝟘 < r) (A B : M)
    (hs : ∀ i j, Word.depth i.1 ≠ TreeN.succ (Word.depth j.1) → A i j = 𝟘) :
    gWordTrace b L r (op A B) = r * gWordTrace b L r (op B A) := by
    have hσ (i j : I) : gWordTwist b r A i j = r * A i j := by
        by_cases h : Word.depth i.1 = TreeN.succ (Word.depth j.1)
        · apply TField.mul_left_cancel' (ne_zero_of_pos (g_word_weight_pos b r hr j))
          rw [g_word_twist_entry b r hr, gWordWeight, gWordWeight, h]
          exact mul_assoc _ _ _
        · rw [gWordTwist, hs i j h, zero_mul, mul_zero, mul_zero]
    rw [g_word_trace_balance b L r hr]
    unfold gWordTrace p3csHaarMul
    rw [← sumL_mul_left]
    apply sumL_congr
    intro i _
    rw [mul_left_comm r, ← sumL_mul_left S r]
    apply congrArg (fun y => gWordWeight b r i * y)
    apply sumL_congr
    intro k _
    rw [hσ, mul_left_comm]

def gWordRaise (c : Child (TreeN.succ b)) : M :=
    fun i j => pt (c :: j.1) i.1 * delta j.2 𝟙 i.2

theorem g_word_raise_hit (c : Child (TreeN.succ b)) (j : I) :
    gWordRaise b c (c :: j.1, j.2) j = 𝟙 := by
    rw [gWordRaise, pt_self, delta_self, one_mul]

theorem g_word_raise_balance (hr : 𝟘 < r) (c : Child (TreeN.succ b)) (B : M) :
    gWordTrace b L r (op (gWordRaise b c) B) = r * gWordTrace b L r (op B (gWordRaise b c)) := by
    apply g_word_trace_raise b L r hr
    intro i j h
    by_cases he : i.1 = c :: j.1
    · apply False.elim
      apply h
      rw [he]
      rfl
    · rw [gWordRaise, pt_ne he, zero_mul]

theorem g_word_twist_product (hr : 𝟘 < r) (A B : M) :
    gWordTwist b r (op A B) = op (gWordTwist b r A) (gWordTwist b r B) := by
    funext i j
    apply TField.mul_left_cancel' (ne_zero_of_pos (g_word_weight_pos b r hr j))
    rw [g_word_twist_entry b r hr]
    unfold p3csHaarMul
    rw [← sumL_mul_left, ← sumL_mul_left]
    apply sumL_congr
    intro k _
    rw [mul_left_comm (gWordWeight b r j), g_word_twist_entry b r hr,
        ← mul_assoc (gWordTwist b r A i k), mul_comm _ (gWordWeight b r k),
        g_word_twist_entry b r hr, mul_assoc]

private theorem g_word_level_match (q n : TreeN) (f : Word (Child q) → QStar) :
    sumL (Ground.levelL q n) f = omegaWordLevelSum q n f := by
    induction n generalizing f with
    | nil => exact add_zero _
    | cons c n ih =>
        cases c
        change sumL (bindL Ground.kids (Ground.levelL q n)) f = omegaWordLevelSum q (TreeN.succ n) f
        rw [sumL_bindL, sumL_congr (fun w _ => Ground.sumL_kids w f), ih,
            ← omegaWordLevelSum_succ_front]

theorem g_word_trace_identity (N : TreeN) :
    gWordTrace b (Ground.ballL (TreeN.succ b) N) r (p3csHaarId b) =
        gWordPartition b r (TreeN.succ N) := by
    unfold gWordTrace
    rw [p3cs_haar_index_sum]
    let f : Word (Child (TreeN.succ b)) → QStar :=
        fun u => sumC b (fun j => gWordWeight b r (u,j) * p3csHaarId b (u,j) (u,j))
    have hlev (n : TreeN) : sumL (Ground.levelL (TreeN.succ b) n) f =
        r181HaarMultiplicity b n * c34Pow r n := by
        rw [g_word_level_match]
        have he (u : Word (Child (TreeN.succ b))) : f u = natCast b * c34Pow r (Word.depth u) := by
            unfold f
            rw [sumC_congr (g := fun _ => c34Pow r (Word.depth u)) (fun j => by
                rw [p3csHaarId, pt_self, delta_self, one_mul, mul_one]
                rfl), LocalStar.sumC_const]
        rw [omegaWordLevelSum_congr _ _ _ _ he, omegaWordLevelSum_depth _ _ (fun k => natCast b * c34Pow r k),
            r181HaarMultiplicity_rate, omegaHaarEnergyRate, r181Arity_difference, mul_left_comm, mul_assoc]
    change sumL (Ground.ballL (TreeN.succ b) N) f = _
    induction N with
    | nil =>
        change sumL (Ground.levelL (TreeN.succ b) []) f = 𝟘 + r181HaarMultiplicity b [] * c34Pow r []
        rw [zero_add, hlev]
    | cons c n ih =>
        cases c
        change sumL (appL (Ground.ballL (TreeN.succ b) n)
            (Ground.levelL (TreeN.succ b) (TreeN.succ n))) f =
            gWordPartition b r (TreeN.succ n) + r181HaarMultiplicity b (TreeN.succ n) * c34Pow r (TreeN.succ n)
        rw [sumL_appL, ih, hlev]

theorem g_word_trace_normalized (hb : TreeN.PathLT TreeN.zero b) (N : TreeN) :
    gWordUnit b r * gWordTrace b (Ground.ballL (TreeN.succ b) N) r (p3csHaarId b) +
        c34Pow (gWordRatio b r) (TreeN.succ N) = 𝟙 := by
    rw [g_word_trace_identity, g_word_normalized_remainder b hb]

end

end LocalStar.Rootless
