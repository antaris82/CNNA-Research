import Phase3_0226.CL224JoinedSchur
import TreeAnalysis.DyadicPrecision
import TreeAnalysis.FoundationsClosure
import ConsolidatedR53.FiveEdgeOperatorLaws

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.JoinedSchurRate
open JoinedSchur

local notation "F" => QStar
local notation "mid" => (inv ((𝟙 : F) + 𝟙))
local notation "quarter" => (mid * mid)

def next (L R : Side) (x : F) : F := update L (update R x)

def gap (L R : Side) (x y : F) : F :=
    size L * sq (x + -left L R) + size R * sq (y + -right L R) +
        sq ((x + -left L R) + -(y + -right L R))

theorem gap_is_excess (L R : Side) (x y : F) :
    JoinedSchur.energy L R x y = JoinedSchur.energy L R (left L R) (right L R) + gap L R x y :=
    excess L R _ _ (solved L R) x y

theorem gap_nonneg (L R : Side) (x y : F) : 𝟘 ≤ gap L R x y := by
    have ha := mul_nonneg (le_of_lt (size_pos L)) (mul_self_nonneg (x + -left L R))
    have hb := mul_nonneg (le_of_lt (size_pos R)) (mul_self_nonneg (y + -right L R))
    have hc := mul_self_nonneg ((x + -left L R) + -(y + -right L R))
    have he := add_le_add (add_le_add ha hb) hc
    rw [zero_add, zero_add] at he
    exact he

private theorem scale_sq (f x : F) : sq (f*x) = sq f * sq x := by
    unfold sq
    rw [mul_mul_mul_comm]

private theorem scale_gap (n m g x y : F) :
    n * sq (g*x) + m * sq (g*y) + sq (g*x + -(g*y)) =
      sq g * (n * sq x + m * sq y + sq (x + -y)) := by
    rw [← mul_sub, scale_sq g x, scale_sq g y, scale_sq g (x + -y),
        left_distrib, left_distrib, mul_left_comm n (sq g), mul_left_comm m (sq g)]

theorem full_return (L R : Side) (x : F) :
    next L R x + -left L R = gain L R * (x + -left L R) ∧
    update R (next L R x) + -right L R = gain L R * (update R x + -right L R) := by
    have hx : next L R x + -left L R = _ := return_error L R x
    refine ⟨hx, ?_⟩
    have hy := update_error R x (left L R)
    have hz := update_error R (next L R x) (left L R)
    rw [(fixed L R).2] at hy hz
    rw [hx, mul_left_comm (inv (𝟙 + size R)) (gain L R), ← hy] at hz
    exact hz

theorem squared_return (L R : Side) (x : F) :
    gap L R (next L R x) (update R (next L R x)) =
        sq (gain L R) * gap L R x (update R x) := by
    obtain ⟨hx,hy⟩ := full_return L R x
    unfold gap
    rw [hx, hy, scale_gap]

def iterate (L R : Side) (x : F) : TreeN → F
    | [] => x
    | _::k => next L R (iterate L R x k)

def ratePower (g : F) : TreeN → F
    | [] => 𝟙
    | _::k => g * ratePower g k

theorem repeated_return (L R : Side) (x : F) (k : TreeN) :
    gap L R (iterate L R x k) (update R (iterate L R x k)) =
        ratePower (sq (gain L R)) k * gap L R x (update R x) := by
    induction k with
    | nil => rw [iterate,ratePower,one_mul]
    | cons a k ih => rw [iterate,squared_return,ih,ratePower,mul_assoc]

theorem size_ge_one (L : Side) : 𝟙 ≤ size L := by
    cases L with
    | mk ids value hn =>
        cases ids with
        | nil =>
            obtain ⟨c,hc⟩ := hn
            exact hc.elim
        | cons a xs =>
            change (𝟙 : F) ≤ 𝟙 + natCast (countL xs)
            exact le_add_of_nonneg_right (natCast_nonneg (countL xs))

private theorem two_pos : (𝟘 : F) < 𝟙 + 𝟙 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right zero_le_one)

private theorem factor_pos (L : Side) : 𝟘 < inv (𝟙 + size L) :=
    inv_pos (lt_trans zero_lt_one (lt_add_of_pos_right (size_pos L)))

private theorem factor_le (L : Side) : inv (𝟙 + size L) ≤ mid :=
    inv_le_inv two_pos (add_le_add_left 𝟙 (size_ge_one L))

theorem gain_le_quarter (L R : Side) : gain L R ≤ quarter :=
    mul_le_mul (le_of_lt (factor_pos L)) (factor_le L) (le_of_lt (factor_pos R)) (factor_le R)

private theorem strict_gain (L R : Side) (hn : size L ≠ 𝟙) : gain L R < quarter := by
    have hl := lt_of_le_of_ne (size_ge_one L) hn.symm
    have hi := inv_lt_inv two_pos (add_lt_add_left 𝟙 hl)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (factor_pos R) hi)
        (mul_le_mul_of_nonneg_left (le_of_lt (inv_pos two_pos)) (factor_le R))

theorem maximal_gain (L R : Side) : gain L R = quarter ↔ size L = 𝟙 ∧ size R = 𝟙 := by
    constructor
    · intro he
      constructor
      · apply le_antisymm _ (size_ge_one L)
        apply le_of_not_lt
        intro hl
        exact (ne_of_lt (strict_gain L R (ne_of_lt hl).symm)) he
      · apply le_antisymm _ (size_ge_one R)
        apply le_of_not_lt
        intro hl
        have hg := strict_gain R L (ne_of_lt hl).symm
        unfold gain at he hg
        rw [mul_comm (inv (𝟙 + size R)) (inv (𝟙 + size L)), he] at hg
        exact lt_irrefl _ hg
    · rintro ⟨ha,hb⟩
      unfold gain
      rw [ha,hb]

theorem energy_rate_bound (L R : Side) (x : F) :
    gap L R (next L R x) (update R (next L R x)) ≤ sq quarter * gap L R x (update R x) := by
    rw [squared_return]
    have hn := le_of_lt (gain_bounds L R).1
    have hm := gain_le_quarter L R
    exact mul_le_mul_of_nonneg_right (gap_nonneg L R x (update R x))
        (mul_le_mul hn hm hn hm)

private def singleton : Side :=
    ⟨[TreeN.zero], fun _ => 𝟘, ⟨TreeN.zero, by simp only [InL]; exact Or.inl True.intro⟩⟩

private theorem singleton_size : size singleton = 𝟙 := by
    change natCast (K := F) TreeN.one = 𝟙
    exact natCast_one

private theorem unit_error_pos (L R : Side) :
    𝟘 < gap L R (left L R + 𝟙) (update R (left L R + 𝟙)) := by
    let x := left L R + 𝟙
    let y := update R x
    have hx : x + -left L R = 𝟙 := by
        unfold x
        rw [add_comm (left L R) 𝟙, add_assoc, add_neg_cancel, add_zero]
    have h₁ : 𝟘 < size L * sq (x + -left L R) := by
        rw [hx,sq,mul_one,mul_one]
        exact size_pos L
    have h₂ := mul_nonneg (le_of_lt (size_pos R)) (mul_self_nonneg (y + -right L R))
    have h₃ := mul_self_nonneg ((x + -left L R) + -(y + -right L R))
    exact lt_of_lt_of_le h₁ (le_trans (le_add_of_nonneg_right h₂) (le_add_of_nonneg_right h₃))

theorem optimal_uniform_rate (c : F) :
    (∀ L R x, gap L R (next L R x) (update R (next L R x)) ≤ c * gap L R x (update R x)) ↔
      sq quarter ≤ c := by
    constructor
    · intro hc
      let x := left singleton singleton + 𝟙
      have he := hc singleton singleton x
      have hg := (maximal_gain singleton singleton).mpr ⟨singleton_size,singleton_size⟩
      rw [squared_return,hg] at he
      apply le_of_not_lt
      intro hlt
      exact (not_lt_of_le he) (mul_lt_mul_of_pos_right (unit_error_pos singleton singleton) hlt)
    · intro hc L R x
      exact le_trans (energy_rate_bound L R x)
        (mul_le_mul_of_nonneg_right (gap_nonneg L R x (update R x)) hc)

end LocalStar.Rootless.JoinedSchurRate
