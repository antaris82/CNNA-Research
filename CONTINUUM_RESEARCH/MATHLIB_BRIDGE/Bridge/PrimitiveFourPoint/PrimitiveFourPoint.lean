import LocalStar.AlgebraicTreeDistance
import Phase3_0211.A01FiniteWitness
import Bridge.RealEvaluation
import Mathlib.Tactic
-- CL-32 (claim 1cf515f93d4547e887741c8083d8e4eb): accepted candidate PrimitiveFourPoint.lean, body verbatim; integrated as comparison module Bridge.PrimitiveFourPoint.PrimitiveFourPoint.
-- No import line was renamed (single-file candidate); all other lines are unchanged.

open Filter Topology
open LocalStar LocalStar.FTree LocalStar.PrefixWord

namespace CNNAComparison.PrimitiveFourPoint

def Four (x y z : ℝ) : Prop := x ≤ max y z ∧ y ≤ max x z ∧ z ≤ max x y

private theorem matching_min_at {X : Type*} (h : X → X → ℝ)
    (hs : ∀ a b, h a b = h b a)
    (ht : ∀ a b c, min (h a b) (h b c) ≤ h a c)
    (a b c d : X)
    (h1 : h a c ≤ h a d) (h2 : h a c ≤ h b c) :
    min (h a c+h b d) (h a d+h b c) ≤ h a b+h c d := by
    have hab := (le_min (le_refl (h a c)) (by rw [hs c b]; exact h2)).trans (ht a c b)
    have hcd := (le_min (by rw [hs c a]) h1).trans (ht c a d)
    by_cases hj : h b d ≤ max (h a b) (h c d)
    · rcases le_max_iff.mp hj with k | k
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (by linarith)
    · have hba := lt_of_le_of_lt (le_max_left (h a b) (h c d)) (lt_of_not_ge hj)
      have hdc := lt_of_le_of_lt (le_max_right (h a b) (h c d)) (lt_of_not_ge hj)
      have ha := ht a d b
      have hb := ht c b d
      rw [hs d b] at ha
      rw [hs c b] at hb
      have ha' : h a d ≤ h a b := by
        by_contra! hh
        exact (not_lt_of_ge ha) (lt_min hh hba)
      have hb' : h b c ≤ h c d := by
        by_contra! hh
        exact (not_lt_of_ge hb) (lt_min hh hdc)
      exact (min_le_right _ _).trans (add_le_add ha' hb')

theorem matching_min {X : Type*} (h : X → X → ℝ)
    (hs : ∀ a b, h a b = h b a)
    (ht : ∀ a b c, min (h a b) (h b c) ≤ h a c) (a b c d : X) :
    min (h a c+h b d) (h a d+h b c) ≤ h a b+h c d := by
    rcases le_total (h a c) (h a d) with e | e
    · rcases le_total (h b c) (h b d) with f | f
      · rcases le_total (h a c) (h b c) with g | g
        · exact matching_min_at h hs ht a b c d e g
        · simpa only [add_comm (h b c) (h a d), add_comm (h b d) (h a c),
            hs b a, min_comm] using matching_min_at h hs ht b a c d f g
      · rcases le_total (h a c) (h b d) with g | g
        · exact matching_min_at h hs ht a b c d e (g.trans f)
        · simpa only [add_comm (h b d) (h a c), add_comm (h b c) (h a d), hs b a, hs d c]
            using matching_min_at h hs ht b a d c f (g.trans e)
    · rcases le_total (h b c) (h b d) with f | f
      · rcases le_total (h a d) (h b c) with g | g
        · simpa only [hs d c,min_comm] using matching_min_at h hs ht a b d c e (g.trans f)
        · simpa only [add_comm (h b c) (h a d), add_comm (h b d) (h a c),
            hs b a, min_comm] using matching_min_at h hs ht b a c d f (g.trans e)
      · rcases le_total (h a d) (h b d) with g | g
        · simpa only [hs d c,min_comm] using matching_min_at h hs ht a b d c e g
        · simpa only [add_comm (h b d) (h a c), add_comm (h b c) (h a d), hs b a, hs d c]
            using matching_min_at h hs ht b a d c f g

section Native

open CSR CRing TField TOField
variable {b : TreeN}

noncomputable def primitive (u v : Word (Child b)) : ℝ := rationalValue (globalR u v)

noncomputable def height (u : Word (Child b)) : ℝ := rationalValue (depthQ u)

noncomputable def common (u v : Word (Child b)) : ℝ := (height u+height v-primitive u v)/2

private theorem primitive_symm (u v : Word (Child b)) : primitive u v = primitive v u := by
    unfold primitive
    rw [globalR_symm]

private theorem common_symm (u v : Word (Child b)) : common u v = common v u := by
    unfold common
    rw [primitive_symm u v, _root_.add_comm (height u) (height v)]

private theorem common_lca {u v a a' m : Word (Child b)} (h : DivergeAt u v a a' m) :
    common u v = height m := by
    unfold common primitive height
    rw [globalR_depth h]
    simp only [rational_add,rational_neg,rational_mul,rational_one]
    ring

private theorem common_three (u v w : Word (Child b)) :
    min (common u v) (common v w) ≤ common u w := by
    obtain ⟨a,a',m,h⟩ := lca_exists u v
    obtain ⟨c,c',n,i⟩ := lca_exists v w
    obtain ⟨e,e',p,j⟩ := lca_exists u w
    rw [common_lca h,common_lca i,common_lca j]
    rcases lca_three h i j with k | k
    · exact (min_le_left _ _).trans ((rational_le _ _).mp k)
    · exact (min_le_right _ _).trans ((rational_le _ _).mp k)

theorem primitive_ineq (u v w z : Word (Child b)) :
    primitive u v+primitive w z ≤ max (primitive u w+primitive v z) (primitive u z+primitive v w) := by
    have hm := matching_min common common_symm common_three u v w z
    rcases min_choice (common u w+common v z) (common u z+common v w) with h | h
    · rw [h] at hm
      apply le_max_of_le_left
      unfold common at hm
      linarith
    · rw [h] at hm
      apply le_max_of_le_right
      unfold common at hm
      linarith

theorem primitive_four (u v w z : Word (Child b)) :
    Four (primitive u v+primitive w z) (primitive u w+primitive v z) (primitive u z+primitive v w) := by
    refine ⟨primitive_ineq u v w z,?_,?_⟩
    · simpa only [primitive_symm w v] using primitive_ineq u w v z
    · simpa only [primitive_symm z w,primitive_symm z v,max_comm] using primitive_ineq u z v w

theorem counted_primitive {u v : Word (Child b)} {n : TreeN}
    (h : LocalStar.RootedRel.RDist Word.IsParent u v n) :
    primitive u v = rationalValue (natCast n) :=
    congrArg rationalValue ((PrefixPartial.rdist_globalR u v n).mp h).symm

end Native

theorem four_scale {x y z c : ℝ} (h : Four x y z) (hc : 0 ≤ c) :
    Four (c*x) (c*y) (c*z) := by
    have hh (a b d : ℝ) (ha : a ≤ max b d) : c*a ≤ max (c*b) (c*d) := by
      rcases le_max_iff.mp ha with hb | hd
      · exact le_max_of_le_left (mul_le_mul_of_nonneg_left hb hc)
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hd hc)
    exact ⟨hh _ _ _ h.1,hh _ _ _ h.2.1,hh _ _ _ h.2.2⟩

theorem four_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {x y z : ι → ℝ} {a b c : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (hz : Tendsto z l (𝓝 c))
    (h : ∀ᶠ i in l, Four (x i) (y i) (z i)) : Four a b c := by
    exact ⟨le_of_tendsto_of_tendsto hx (hy.max hz) (h.mono (fun _ hi => hi.1)),
      le_of_tendsto_of_tendsto hy (hx.max hz) (h.mono (fun _ hi => hi.2.1)),
      le_of_tendsto_of_tendsto hz (hx.max hy) (h.mono (fun _ hi => hi.2.2))⟩


theorem primitive_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (arity : ι → TreeN) (u v w z : ∀ i, Word (Child (arity i))) (s : ι → ℝ)
    (hs : ∀ᶠ i in l, 0 ≤ s i) {a b c : ℝ}
    (hx : Tendsto (fun i => s i*(primitive (u i) (v i)+primitive (w i) (z i))) l (𝓝 a))
    (hy : Tendsto (fun i => s i*(primitive (u i) (w i)+primitive (v i) (z i))) l (𝓝 b))
    (hz : Tendsto (fun i => s i*(primitive (u i) (z i)+primitive (v i) (w i))) l (𝓝 c)) :
    Four a b c :=
    four_limit hx hy hz (hs.mono (fun i hi => four_scale (primitive_four (u i) (v i) (w i) (z i)) hi))

theorem witness_budget {x y z X Y Z ε : ℝ} (h : Four X Y Z)
    (hx : |x-X| ≤ 2*ε) (hy : |y-Y| ≤ 2*ε) (hz : |z-Z| ≤ 2*ε) :
    x-max y z ≤ 4*ε := by
    rcases le_max_iff.mp h.1 with hY | hZ
    · linarith [(abs_le.mp hx).2,(abs_le.mp hy).1,le_max_left y z]
    · linarith [(abs_le.mp hx).2,(abs_le.mp hz).1,le_max_right y z]


theorem pair_sum_budget {x y X Y ε : ℝ} (hx : |x-X| ≤ ε) (hy : |y-Y| ≤ ε) :
    |(x+y)-(X+Y)| ≤ 2*ε := by
    rw [show (x+y)-(X+Y) = (x-X)+(y-Y) by ring]
    exact (abs_add_le _ _).trans (by linarith)

section A01

open CSR CRing TField TOField
open LocalStar.Rootless

private theorem cast_count (n : TreeN) : rationalValue (natCast (K := QStar) n) = (count n : ℝ) := by
    induction n with
    | nil => rw [natCast_nil,rational_zero,show count ([] : TreeN) = 0 from rfl,Nat.cast_zero]
    | cons h n ih =>
      cases h
      rw [natCast_cons,rational_add,rational_one,ih]
      change 1 + (count n : ℝ) = ((count n+1 : ℕ) : ℝ)
      rw [Nat.cast_add,Nat.cast_one,_root_.add_comm]

private theorem inv_eval (a : QStar) (ha : rationalValue a ≠ 0) :
    rationalValue (inv a) = (rationalValue a)⁻¹ := by
    have ha' : a ≠ 𝟘 := by
      intro hz
      exact ha (hz ▸ rational_zero)
    have h := congrArg rationalValue (TField.inv_mul_cancel' ha')
    rw [rational_mul,rational_one] at h
    rw [← one_div]
    exact (eq_div_iff ha).2 h

private theorem two_pow_count (n : TreeN) : count (twoPow n) = 2^count n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
      cases h
      change count (twoPow (TreeN.succ n)) = 2^(count n+1)
      rw [twoPow_succ,count_add,ih,pow_succ]
      omega

set_option maxRecDepth 4096 in
private theorem normalizer_eval : rationalValue A01.normalizer = 305/512 := by
    unfold A01.normalizer A01.unit eps
    rw [rational_mul,inv_eval,cast_count,two_pow_count]
    · change ((2^10:ℕ):ℝ)⁻¹ * rationalValue (TreeQ.ofZ (TreeZ.ofN _)) = _
      rw [← TreeQ.natCast_eq_ofZ,cast_count]
      change ((2^10:ℕ):ℝ)⁻¹ * (610:ℝ) = _
      norm_num
    · rw [cast_count,two_pow_count]
      positivity

noncomputable def a01 (u v : A01.Vertex) : ℝ := rationalValue (A01.resistance u v)

set_option maxRecDepth 4096 in
theorem a01_values :
    a01 A01.A A01.B+a01 A01.C A01.D = 88064/305 ∧
    a01 A01.A A01.C+a01 A01.B A01.D = 79872/305 ∧
    a01 A01.A A01.D+a01 A01.B A01.C = 79872/305 := by
    obtain ⟨h1,h2,h3⟩ := A01.four_point_values
    have ha : rationalValue A01.normalizer ≠ 0 := by rw [normalizer_eval]; norm_num
    unfold a01
    simp only [← rational_add, h1,h2,h3,rational_mul,cast_count,inv_eval _ ha,normalizer_eval]
    change (305/512:ℝ)⁻¹*172 = 88064/305 ∧
      (305/512:ℝ)⁻¹*156 = 79872/305 ∧ (305/512:ℝ)⁻¹*156 = 79872/305
    norm_num

theorem a01_separation (v : A01.Vertex → A01.Vertex → ℝ) (ε : ℝ)
    (ht : Four (v A01.A A01.B+v A01.C A01.D) (v A01.A A01.C+v A01.B A01.D)
      (v A01.A A01.D+v A01.B A01.C))
    (h : ∀ a b, |a01 a b-v a b| ≤ ε) :
    2048/305 ≤ ε := by
    obtain ⟨h1,h2,h3⟩ := a01_values
    have hh := witness_budget ht
      (pair_sum_budget (h A01.A A01.B) (h A01.C A01.D))
      (pair_sum_budget (h A01.A A01.C) (h A01.B A01.D))
      (pair_sum_budget (h A01.A A01.D) (h A01.B A01.C))
    rw [h1,h2,h3,max_self] at hh
    linarith

end A01

#print axioms primitive_four
#print axioms counted_primitive
#print axioms four_scale
#print axioms four_limit
#print axioms primitive_limit
#print axioms witness_budget
#print axioms a01_values
#print axioms a01_separation

end CNNAComparison.PrimitiveFourPoint
