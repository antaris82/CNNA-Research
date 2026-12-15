import Rootless_Global.G704HaarPointFormBound
import Bridge.RealEvaluation
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
-- CL-33 (claim c06a852c8db84513925532460d9951cb): accepted candidate FixedRayCapacity.lean, body verbatim; integrated as comparison module Bridge.FixedRayCapacity.FixedRayCapacity.
-- No import line was renamed; all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy FTree Ground
open Filter Topology MeasureTheory

namespace CNNAComparison.FixedRayCapacity

open CSR CRing TField TOField

abbrev Ray (q : TreeN) := ℕ → Child q

def address {q : TreeN} (r : Ray q) : ℕ → Word (Child q)
    | 0 => []
    | n+1 => r n :: address r n

theorem address_depth {q : TreeN} (r : Ray q) (n : ℕ) :
    Word.depth (address r n) = path n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change TreeN.succ (Word.depth (address r n)) = TreeN.succ (path n)
      rw [ih]

def cylinder {q : TreeN} (r : Ray q) (n : ℕ) : Set (Ray q) :=
    {v | address v n = address r n}

theorem mem_cylinder {q : TreeN} (r : Ray q) (n : ℕ) : r ∈ cylinder r n := rfl

theorem cylinder_open {q : TreeN} [TopologicalSpace (Child q)] [DiscreteTopology (Child q)]
    (r : Ray q) (n : ℕ) : IsOpen (cylinder r n) := by
    induction n with
    | zero =>
      have he : cylinder r 0 = Set.univ := by ext v; simp [cylinder,address]
      rw [he]
      exact isOpen_univ
    | succ n ih =>
      have he : cylinder r (n+1) = ((fun v : Ray q => v n) ⁻¹' {r n}) ∩ cylinder r n := by
        ext v
        simp only [cylinder,Set.mem_ofPred_eq,address, List.cons.injEq, Set.mem_inter_iff,
          Set.mem_preimage,Set.mem_singleton_iff]
      rw [he]
      exact ((isOpen_discrete _).preimage (continuous_apply n)).inter ih

def test {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (r : Ray q) (n : ℕ) :
    OmegaCylinderLevelData q (path (n+1)) :=
    r184PointCylinder q _ hq (address r (n+1))

theorem test_one {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hb : (𝟙 : QStar) ≤ natCast q + -𝟙) (r : Ray q) (n : ℕ)
    (v : Ray q) (hv : v ∈ cylinder r (n+1)) :
    test hq r n ⟨address v (n+1),address_depth v (n+1)⟩ = 𝟙 := by
    have hc : address v (n+1) = address r (n+1) := hv
    have h := (r184PointCylinder_variational q (path (n+1)) hq
      (lt_of_lt_of_le zero_lt_one hb) (TreeN.zero_lt_succ _) _ (address_depth r (n+1))).2.1
    change test hq r n ⟨address r (n+1),address_depth r (n+1)⟩ = 𝟙 at h
    rw [show (⟨address v (n+1),address_depth v (n+1)⟩ : {w : Word (Child q) // Word.depth w = path (n+1)}) =
       ⟨address r (n+1),address_depth r (n+1)⟩ from Subtype.ext hc]
    exact h

def nativeCost {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (n : TreeN)
    (f : OmegaCylinderLevelData q n) : QStar :=
    let u := omegaCylinderCodePot hq ⟨n,f⟩
    omegaHaarWeightedPair u u + omegaHaarFiniteEnergyPair u u

theorem native_cost_bound {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hq1 : (𝟙 : QStar) ≤ natCast q) (hb : (𝟙 : QStar) ≤ natCast q + -𝟙)
    (r : Ray q) (n : ℕ) :
    nativeCost hq (path (n+1)) (test hq r n) ≤
      inv (natCast (path (n+1))) + inv (natCast (path (n+1))) := by
    unfold nativeCost test
    dsimp only
    rw [omegaHaarWeightedPair_congr (r184PointCylinder_exact q _ hq _) (r184PointCylinder_exact q _ hq _),
        omegaHaarFiniteEnergyPair_congr (r184PointCylinder_exact q _ hq _) (r184PointCylinder_exact q _ hq _)]
    exact r184PointTest_form_bound q _ hq hq1 hb (TreeN.zero_lt_succ _) _ (address_depth r (n+1))

private theorem rational_cast_path (n : ℕ) : rationalValue (natCast (K := QStar) (path n)) = (n : ℝ) := by
    induction n with
    | zero => rw [path, TreeN.zero, UnaryPath.zeroPath, natCast_nil, rational_zero, Nat.cast_zero]
    | succ n ih =>
      change rationalValue (natCast (K := QStar) (TreeN.succ (path n))) = _
      rw [← TreeN.add_one,natCast_add,natCast_one,rational_add,rational_one,ih,Nat.cast_succ]

private theorem rational_inv_path (n : ℕ) :
    rationalValue (inv (natCast (K := QStar) (path (n+1)))) = ((n:ℝ)+1)⁻¹ := by
    have hpos : (𝟘 : QStar) < natCast (path (n+1)) := natCast_lt (TreeN.zero_lt_succ _)
    have h := congrArg rationalValue (TField.inv_mul_cancel' (ne_zero_of_pos hpos))
    rw [rational_mul,rational_one,rational_cast_path,Nat.cast_succ] at h
    rw [← one_div]; exact (eq_div_iff (by positivity)).2 h

theorem real_cost_bound {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hq1 : (𝟙 : QStar) ≤ natCast q) (hb : (𝟙 : QStar) ≤ natCast q + -𝟙)
    (r : Ray q) (n : ℕ) :
    rationalValue (nativeCost hq (path (n+1)) (test hq r n)) ≤ 2/((n:ℝ)+1) := by
    have h := (rational_le _ _).mp (native_cost_bound hq hq1 hb r n)
    rw [rational_add,rational_inv_path] at h
    convert h using 1
    rw [div_eq_mul_inv]
    ring

private theorem rate_small (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 2/((n:ℝ)+1) < ε := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
    refine ⟨n,(div_lt_iff₀ (by positivity)).2 ?_⟩
    have h := (div_lt_iff₀ hε).1 hn
    nlinarith only [h,hε]

theorem cost_tends_zero (F : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ F n) (hF : ∀ n, F n ≤ 2/((n:ℝ)+1)) :
    Tendsto F atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall (fun n => lt_of_lt_of_le ha (h0 n)),?_⟩
    intro ε hε
    obtain ⟨n,hn⟩ := rate_small ε hε
    filter_upwards [eventually_ge_atTop n] with m hm
    have hm' : (n : ℝ)+1 ≤ (m : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hm
    exact (hF m).trans_lt ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hm').trans_lt hn)

noncomputable def singletonCosts {X D : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (eval : D → X → ℝ) (E1 : D → ℝ) (x : X) : Set ℝ :=
    {a | ∃ u : D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        (∀ᵐ y ∂μ, y ∈ U → 1 ≤ eval u y) ∧ a = E1 u}

theorem inf_zero_of_tests (A : Set ℝ) (h0 : ∀ a ∈ A, 0 ≤ a)
    (F : ℕ → ℝ) (hF : ∀ n, F n ∈ A ∧ F n ≤ 2/((n:ℝ)+1)) :
    sInf A = 0 := by
    have hlow : BddBelow A := ⟨0,h0⟩
    refine le_antisymm ?_ (le_csInf ⟨F 0,(hF 0).1⟩ h0)
    by_contra! h
    obtain ⟨n,hn⟩ := rate_small _ h
    exact (not_lt_of_ge (csInf_le hlow (hF n).1)) ((hF n).2.trans_lt hn)

theorem no_bounded_point_read {D : Type*} (F E1 : D → ℝ) (u : ℕ → D)
    (hu : ∀ n, F (u n) = 1) (h0 : ∀ n, 0 ≤ E1 (u n))
    (hB : ∀ n, E1 (u n) ≤ 2/((n:ℝ)+1)) :
    ¬ ∃ C : ℝ, ∀ w, (F w)^2 ≤ C*E1 w := by
    rintro ⟨C,hC⟩
    let B := max C 1
    have hpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    obtain ⟨n,hn⟩ := rate_small (1/B) (by positivity)
    have hlt : E1 (u n) < 1/B := (hB n).trans_lt hn
    have hprod : B*E1 (u n) < 1 := by
      have hh := (lt_div_iff₀ hpos).1 hlt
      rwa [_root_.mul_comm] at hh
    have hg := hC (u n)
    rw [hu,one_pow] at hg
    exact (not_lt_of_ge (hg.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (h0 n)))) hprod

theorem compatible_ray {q : TreeN} [TopologicalSpace (Child q)] [DiscreteTopology (Child q)]
    [MeasurableSpace (Ray q)] (μ : Measure (Ray q)) (hq : (𝟘 : QStar) < natCast q)
    (hq1 : (𝟙 : QStar) ≤ natCast q) (hb : (𝟙 : QStar) ≤ natCast q + -𝟙)
    {D : Type*} (eval : D → Ray q → ℝ) (E1 : D → ℝ) (h0 : ∀ u, 0 ≤ E1 u)
    (lift : ∀ n, OmegaCylinderLevelData q n → D)
    (hV : ∀ n f v, eval (lift (path n) f) v =
        rationalValue (f ⟨address v n,address_depth v n⟩))
    (hE : ∀ n f, E1 (lift n f) = rationalValue (nativeCost hq n f)) (r : Ray q) :
    let u := fun n => lift (path (n+1)) (test hq r n)
    (∀ n v, v ∈ cylinder r (n+1) → eval (u n) v = 1) ∧
    Tendsto (fun n => E1 (u n)) atTop (𝓝 0) ∧
    (¬ ∃ C : ℝ, ∀ w, (eval w r)^2 ≤ C*E1 w) ∧
    sInf (singletonCosts μ eval E1 r) = 0 := by
    dsimp only
    let u := fun n => lift (path (n+1)) (test hq r n)
    have hv (n v) (hm : v ∈ cylinder r (n+1)) : eval (u n) v = 1 := by
      dsimp only [u]
      rw [hV,test_one hq hb r n v hm,rational_one]
    have hB (n) : E1 (u n) ≤ 2/((n:ℝ)+1) := by
      dsimp only [u]
      rw [hE]
      exact real_cost_bound hq hq1 hb r n
    refine ⟨hv,cost_tends_zero _ (fun n => h0 (u n)) hB,
      no_bounded_point_read (fun w => eval w r) E1 u (fun n => hv n r (mem_cylinder r _))
        (fun n => h0 (u n)) hB,?_⟩
    refine inf_zero_of_tests _ ?_ (fun n => E1 (u n)) ?_
    · rintro a ⟨w,U,hU,hr,hae,rfl⟩
      exact h0 w
    · intro n
      refine ⟨⟨u n,cylinder r (n+1),cylinder_open r _,mem_cylinder r _,?_,rfl⟩,hB n⟩
      exact Filter.Eventually.of_forall (fun v hm => (hv n v hm).ge)


#print axioms address_depth
#print axioms test_one
#print axioms native_cost_bound
#print axioms real_cost_bound
#print axioms compatible_ray
#print axioms no_bounded_point_read

end CNNAComparison.FixedRayCapacity
