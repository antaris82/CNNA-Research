import Phase3_0269.ReducedScores

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.ReducedScores

namespace CNNA.TruncatedScores

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "D" => omegaHaarCompletion_difference
local notation "W" => omegaHaarCompletion_energy
local notation "R" => r173RotationNorm

theorem bank_difference (p : N) (c : SixArm.Site) (x y : V p) :
        SixArm.bank p c (D p x y) = c106Diff (SixArm.bank p c x) (SixArm.bank p c y) := by
    unfold SixArm.bank c106Diff
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]

theorem inlet_difference (p : N) (c : SixArm.Site) (x y : V p) (j : TreeN) :
        SixArm.inlet p c (D p x y) j =
            c106Diff (SixArm.inlet p c x j) (SixArm.inlet p c y j) := by
    rw [SixArm.incoming_coords,SixArm.incoming_coords,SixArm.incoming_coords,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
    rfl

theorem front_zero (a : Stream) (L : TreeN) (ha : ∀ j, TreeN.PathLT j L → a j = czero) :
        inputPrefix a L = 𝟘 := by
    induction L with
    | nil => rfl
    | cons h L ih =>
        cases h
        change R (a L) + inputPrefix a L = _
        rw [ha L (TreeN.lt_succ_self _),ih (fun j hj => ha j (TreeN.lt_trans hj (TreeN.lt_succ_self _)))]
        unfold r173RotationNorm czero
        rw [zero_mul,zero_add,zero_add]

theorem residual_input (p : N) (c : SixArm.Site) (x y : V p) (L : TreeN)
        (hy : y = preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x) L) (n : TreeN) :
        R (SixArm.bank p c (D p x y)) + inputPrefix (SixArm.inlet p c (D p x y)) (L+n) =
            inputPrefix (fun j => SixArm.inlet p c x (L+j)) n := by
    subst y
    let a := SixArm.inlet p c x
    let y := preparePrefix p c (SixArm.bank p c x) a L
    obtain ⟨hb,_,hf,ht⟩ := omega_prefix_realization p c (SixArm.bank p c x) a L
    have hz (z : C) : c106Diff z z = czero := Prod.ext (add_neg_cancel _) (add_neg_cancel _)
    have h0 : R czero = 𝟘 := by unfold r173RotationNorm czero; rw [zero_mul,zero_add]
    have he : inputPrefix (SixArm.inlet p c (D p x y)) L = 𝟘 := by
        apply front_zero
        intro j hj
        rw [inlet_difference,hf j hj]
        exact hz _
    have hs : (fun j => SixArm.inlet p c (D p x y) (L+j)) =
            (fun j => SixArm.inlet p c x (L+j)) := by
        funext j
        rw [inlet_difference,ht _ (TreeN.le_add L j)]
        unfold c106Diff czero
        rw [neg_zero,add_zero,add_zero]
    change R (SixArm.bank p c (D p x y)) + inputPrefix (SixArm.inlet p c (D p x y)) (L+n) = _
    rw [bank_difference,hb,hz,h0,zero_add,prefix_concat,he,add_zero,hs]

theorem residual_score (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : V p) (L : TreeN)
        (hy : y = preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x) L)
        (n : TreeN) (d : Bool) :
        SixArm.score p c b u (weight d) (D p x y) n ≤
            inputPrefix (fun j => SixArm.inlet p c x (L+j)) n := by
    rw [← residual_input p c x y L hy n,SixArm.score_eq p c b u hu]
    have hn : n ≤ₚ L+n := by rw [TreeN.add_comm]; exact TreeN.le_add _ _
    apply TreeR.le_trans _ (TreeR.add_le_add_left _ (prefix_mono _ hn))
    cases d
    · exact prefix_plus_bound b u hu (SixArm.read p c (D p x y)) n
    · exact prefix_minus_bound b u hu (SixArm.read p c (D p x y)) n

theorem tally_eq (d : Bool) (n : TreeN) (x y : Stream)
        (h : ∀ j, weight d (x j) = weight d (y j)) :
        tally (weight d) n x = tally (weight d) n y := by
    induction n generalizing x y with
    | nil => rfl
    | cons j n ih =>
        cases j
        change weight d (x o)+tally (weight d) n (tailS x) =
            weight d (y o)+tally (weight d) n (tailS y)
        rw [h,ih (tailS x) (tailS y) (fun l => h (s l))]

theorem score_swap (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : V p) (n : TreeN) (d : Bool) :
        SixArm.score p c b u (weight d) (D p y x) n =
            SixArm.score p c b u (weight d) (D p x y) n := by
    unfold SixArm.score
    rw [path_difference p c b u hu,path_difference p c b u hu]
    apply tally_eq
    intro j
    have he (r t : F) : r + -t = -(t + -r) := by rw [neg_add,neg_neg,add_comm]
    unfold weight
    rw [tape_axis,tape_axis,he,neg_mul_neg]

theorem quantitative_visible (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : V p) (d : Bool) (n : TreeN) (t i : F) (h : 𝟘 ≤ t) (hi : 𝟘 ≤ i) (ht : t*i=𝟙)
        (r : F) (hr : SixArm.score p c b u (weight d) (D p x y) n ≤ r) :
        SixArm.score p c b u (weight d) y n ≤ SixArm.score p c b u (weight d) x n +
            (t*W p x+(𝟙+i)*r) := by
    have hl : SixArm.score p c b u (weight d) y n ≤ SixArm.score p c b u (weight d) x n +
            (t*SixArm.score p c b u (weight d) x n+
            (𝟙+i)*SixArm.score p c b u (weight d) (D p x y) n) := by
        unfold SixArm.score
        rw [path_difference p c b u hu]
        exact tally_compare d n _ _ _ (tape_axis p c d _ _) t i hi ht
    exact TreeR.le_trans hl (TreeR.add_le_add_left _ (TreeR.add_le_add
        (TreeR.mul_le_mul_of_nonneg_left h (score_bound p c b u hu x n d))
        (TreeR.mul_le_mul_of_nonneg_left (c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) hi)
            hr)))

theorem input_uniform (p : N) (x : V p) (l : TreeN) :
        ∃ m : TreeN, ∀ L, m ≤ₚ L → ∀ (c : SixArm.Site) (n : TreeN),
            inputPrefix (fun j => SixArm.inlet p c x (L+j)) n ≤ E l := by
    obtain ⟨m,hm⟩ := FixedOmega.single_source p x l
    refine ⟨m,?_⟩
    intro L hL c n
    obtain ⟨q,hq⟩ := TreeN.exists_of_le hL
    have hh := (hm c).1 q n
    have he : (fun j => SixArm.inlet p c x (L+j)) =
            (fun j => SixArm.inlet p c x (q+(m+j))) := by
        funext j
        rw [hq,TreeN.add_comm m q,TreeN.add_assoc]
    rw [he]
    exact hh

theorem all_scores (p : N) (x : V p) (k : TreeN) :
        ∃ m : TreeN, ∀ L, m ≤ₚ L →
        ∀ (c : SixArm.Site) (b : TreeN) (u : C), r173RotationUnit u →
        ∀ (n : TreeN) (d : Bool), Near k
            (SixArm.score p c b u (weight d)
                (preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x) L) n)
            (SixArm.score p c b u (weight d) x n) := by
    obtain ⟨j,hj⟩ := dyadic (W p x) (s k)
    rw [mul_comm] at hj
    have hp : 𝟘 < E j := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    have hi0 : 𝟘 ≤ i := TreeR.le_of_lt (c109_pos_of_mul_pos hp
        (by rw [mul_comm,hi]; exact TreeR.zero_lt_one : 𝟘 < i*E j))
    obtain ⟨l,hl⟩ := dyadic (𝟙+i) (s k)
    obtain ⟨m,hm⟩ := input_uniform p x l
    refine ⟨m,?_⟩
    intro L hL c b u hu n d
    let y := preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x) L
    have hy : W p y ≤ W p x := by
        unfold y
        rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,prefix_prepare_energy]
        exact ReadBudget.joint_budget p c x L
    have hf := TreeR.le_trans (residual_score p c b u hu x y L rfl n d) (hm L hL c n)
    have hb : SixArm.score p c b u (weight d) (D p y x) n ≤ E l := by
        rw [score_swap p c b u hu x y n d]
        exact hf
    have ht := TreeR.le_of_lt hp
    have le₁ := TreeR.add_le_add hj hl
    have le₂ := TreeR.add_le_add (TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left ht hy) hj) hl
    rw [half] at le₁ le₂
    exact ⟨TreeR.le_trans (quantitative_visible p c b u hu x y d n _ _ ht hi0 hi _ hf)
        (TreeR.add_le_add_left _ le₁),
        TreeR.le_trans (quantitative_visible p c b u hu y x d n _ _ ht hi0 hi _ hb)
        (TreeR.add_le_add_left _ le₂)⟩

end CNNA.TruncatedScores
