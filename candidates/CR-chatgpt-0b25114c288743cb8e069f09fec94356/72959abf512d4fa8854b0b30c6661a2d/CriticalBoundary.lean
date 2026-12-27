import CriticalSplit
import Rootless_Global.G711HaarSectorMeasureCompatibility
import Rootless_Global.G601HaarCylinderDensityMatrix

open CSR CRing TField TOField LocalStar LocalStar.Rootless ListOps
open CNNA.CriticalSplit

namespace CNNA.CriticalBoundary

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
variable (b : TreeN)

theorem weight (n : TreeN) :
    c34Pow (rho b) n = omegaSectorCylinderWeight (s b) n := by
    induction n with
    | nil => exact inv_one.symm
    | cons h n ih =>
        cases h
        change c34Pow (rho b) n * rho b = omegaSectorCylinderWeight (s b) (s n)
        apply TField.mul_left_cancel' (LocalStar.ne_zero_of_pos (omegaNoteArity_positive b))
        change natCast (s b) * _ = natCast (s b) * _
        rw [omegaSectorCylinderWeight_step _ (omegaNoteArity_positive b),mul_comm _ (rho b),divides,ih]

theorem condition_on_alphabet (a n : TreeN) :
    r185SubalphabetMass (s a) (s b) n * c34Pow (rho a) n = c34Pow (rho b) n := by
    rw [weight,weight]
    unfold r185SubalphabetMass
    rw [mul_comm _ (omegaSectorCylinderWeight (s b) n),mul_assoc]
    have h := r185SubalphabetMass_self (s a) n (omegaNoteArity_positive a)
    unfold r185SubalphabetMass at h
    rw [h,mul_one]

local notation "W" => Word (Child (s b))

def matrix (r : QStar) (u v : W) :=
    r165WordSpike u (c34Pow r (Word.depth u)) v

theorem partial_trace (r : QStar) (u v : W) :
    FinSum.sumC (s b) (fun d => matrix b r (d::u) (d::v)) =
        gWordRatio b r * matrix b r u v := by
    by_cases h : v = u
    · subst v
      have e : FinSum.sumC (s b) (fun d => matrix b r (d::u) (d::u)) =
          FinSum.sumC (s b) (fun _ => c34Pow r (Word.depth u) * r) := by
          apply FinSum.sumC_congr
          intro d
          exact r165WordSpike_at (d::u) (d::u) _ rfl
      rw [e,sumC_const,matrix,r165WordSpike_at _ _ _ rfl,gWordRatio,
          mul_assoc,mul_comm r]
    · have e : FinSum.sumC (s b) (fun d => matrix b r (d::u) (d::v)) = 𝟘 := by
          apply LocalStar.sumC_eq_zero
          intro d
          exact r165WordSpike_off _ _ _ (fun h' => h (List.cons.inj h').2)
      rw [e,matrix,r165WordSpike_off _ _ _ h,mul_zero]

theorem compatible_iff (r : QStar) :
    (∀ u v : W, FinSum.sumC (s b) (fun d => matrix b r (d::u) (d::v)) =
        matrix b r u v) ↔ r = rho b := by
    constructor
    · intro h
      have e := h [] []
      rw [partial_trace,matrix,r165WordSpike_at _ _ _ rfl] at e
      change gWordRatio b r * 𝟙 = 𝟙 at e
      rw [mul_one] at e
      exact TField.mul_left_cancel' (LocalStar.ne_zero_of_pos (omegaNoteArity_positive b))
          (e.trans (critical b).symm)
    · intro h u v
      rw [h,partial_trace,critical,one_mul]

theorem no_bulk (hb : TreeN.PathLT o b) (r : QStar)
    (h : ∀ u v : W, FinSum.sumC (s b) (fun d => matrix b r (d::u) (d::v)) =
        matrix b r u v) :
    ¬ ∃ B : QStar, ∀ n, gWordPartition b r n ≤ B := by
    rw [(compatible_iff b r).mp h]
    exact g_word_critical_no_bound b hb _ (le_of_lt (positive b)) (critical b)

def cylinder (r : QStar) (d t : TreeN) := c34Pow r d * gWordPartition b r t

theorem cutoff (d t : TreeN) :
    cylinder b (rho b) d t + c34Pow (rho b) d * (natCast b * natCast d) =
        c34Pow (rho b) d * gWordPartition b (rho b) (d + t) := by
    rw [cylinder,g_word_critical_exact _ _ _ (critical b),
        g_word_critical_exact _ _ _ (critical b),natCast_add,left_distrib,left_distrib,add_comm]

theorem limit (hb : TreeN.PathLT o b) (d : TreeN) (e : QStar) (he : 𝟘 < e) :
    ∃ k : TreeN, ∀ t : TreeN, (natCast k : QStar) ≤ natCast t →
      ∃ δ : QStar, 𝟘 ≤ δ ∧ δ < e ∧
        cylinder b (rho b) d t * inv (gWordPartition b (rho b) (d+t)) + δ =
        c34Pow (rho b) d := by
    let a := c34Pow (rho b) d * natCast d
    have ha : 𝟘 ≤ a := mul_nonneg (c34_pow_nonneg (le_of_lt (positive b)) d) (natCast_nonneg d)
    let k := s (archBound (inv e * a))
    have hk : inv e * a < natCast k := by
        apply lt_of_le_of_lt (le_archBound _)
        change natCast _ < 𝟙 + natCast _
        rw [add_comm]
        exact lt_add_of_pos_right zero_lt_one
    refine ⟨k,?_⟩
    intro t ht
    let N := (natCast (d+t) : QStar)
    have hN : inv e * a < N := by
        unfold N
        rw [natCast_add,add_comm]
        exact lt_of_lt_of_le (lt_of_lt_of_le hk ht) (le_add_of_nonneg_right (natCast_nonneg d))
    have hp : 𝟘 < N := lt_of_le_of_lt (mul_nonneg (le_of_lt (inv_pos he)) ha) hN
    have hn := LocalStar.ne_zero_of_pos hp
    have hs := mul_lt_mul_of_pos_left he hN
    rw [← mul_assoc,LocalStar.mul_inv_self (LocalStar.ne_zero_of_pos he),one_mul] at hs
    have ht' := mul_lt_mul_of_pos_right (inv_pos hp) hs
    rw [mul_assoc e N,LocalStar.mul_inv_self hn,mul_one] at ht'
    refine ⟨a * inv N,mul_nonneg ha (le_of_lt (inv_pos hp)),ht',?_⟩
    have hz : 𝟘 < gWordPartition b (rho b) (d+t) := by
        rw [g_word_critical_exact _ _ _ (critical b)]
        exact mul_pos (natCast_pos hb) hp
    apply TField.mul_left_cancel' (LocalStar.ne_zero_of_pos hz)
    rw [left_distrib,mul_left_comm _ (cylinder _ _ _ _),LocalStar.mul_inv_self
        (LocalStar.ne_zero_of_pos hz),mul_one,mul_comm _ (c34Pow _ _),← cutoff]
    rw [g_word_critical_exact _ (d+t) _ (critical b)]
    change _ + (natCast b * N) * (a * inv N) = _
    rw [mul_assoc,mul_left_comm N,LocalStar.mul_inv_self hn,mul_one]
    unfold a
    rw [mul_left_comm (natCast b)]

end CNNA.CriticalBoundary
