import Phase3_0269.ReadBudget
import Rootless_Global.G707HaarDirectedResponseConvergence

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain

namespace CNNA.ReducedScores

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "D" => omegaHaarCompletion_difference
local notation "W" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "A" => OmegaHaarAnchorIndex

def axis (d : Bool) (z : C) : F := if d then z.1+ -z.2 else z.1+z.2

def weight (d : Bool) (z : C) : F := (axis d z * axis d z) * c109Half

theorem positive_weight (d : Bool) (z : C) : 𝟘 ≤ weight d z :=
    c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)

theorem score_bound (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (n : TreeN) (d : Bool) :
        SixArm.score p c b u (weight d) x n ≤ W p x := by
    rw [SixArm.score_eq p c b u hu,← omegaHaarCompletion_pair_self]
    apply TreeR.le_trans _ (ReadBudget.joint_budget p c x n)
    cases d
    · exact prefix_plus_bound b u hu (SixArm.read p c x) n
    · exact prefix_minus_bound b u hu (SixArm.read p c x) n

theorem step_difference (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : V p) :
        SixArm.step p c b u (D p x y) = D p (SixArm.step p c b u x) (SixArm.step p c b u y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    have e := (SixArm.reversible p c b u hu z).2
    have h (w : V p) : B p z (SixArm.step p c b u w) =
            B p (SixArm.back p c b u z) w := by
        exact (congrArg (fun v => B p v (SixArm.step p c b u w)) e.symm).trans
            (SixArm.pair p c b u hu _ _)
    rw [omegaHaarCompletion_pair_difference_right,h,h,h,omegaHaarCompletion_pair_difference_right]

theorem path_difference (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : V p) (n : TreeN) :
        SixArm.path p c b u (D p x y) n = D p (SixArm.path p c b u x n) (SixArm.path p c b u y n) := by
    induction n with
    | nil => rfl
    | cons j n ih =>
        cases j
        simp only [SixArm.path,ih,step_difference p c b u hu]

theorem scalar (x y t i : F) (hi : 𝟘 ≤ i) (ht : t*i = 𝟙) :
        y*y ≤ x*x + (t*(x*x)+(𝟙+i)*((x+ -y)*(x+ -y))) := by
    let d := x+ -y
    have h : x*x+(t*(x*x)+(𝟙+i)*(d*d)) =
            y*y+i*((t*x+d)*(t*x+d))+
            -((t*i+ -𝟙)*(t*(x*x)+(x*d+x*d))) := by
        let a := PE.var o
        let q := PE.var (s o)
        let r := PE.var (s (s o))
        let v := PE.var (s (s (s o)))
        let m := a+ -q
        let j := PE.one
        exact polyCheck_sound (lookup [x,y,t,i]) (show polyCheck
            (a*a+(r*(a*a)+(j+v)*(m*m)))
            (q*q+v*((r*a+m)*(r*a+m))+ -((r*v+ -j)*(r*(a*a)+(a*m+a*m)))) = true from by decide +kernel)
    rw [ht,add_neg_cancel,zero_mul,neg_zero,add_zero] at h
    rw [h]
    have hl := TreeR.add_le_add_left (y*y) (c109_mul_nonneg hi (c109_mul_self_nonneg (t*x+d)))
    rw [add_zero] at hl
    exact hl

theorem point (d : Bool) (x y z : C) (hz : axis d z = axis d x + -axis d y)
        (t i : F) (hi : 𝟘 ≤ i) (ht : t*i=𝟙) :
        weight d y ≤ weight d x + (t*weight d x+(𝟙+i)*weight d z) := by
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
        (scalar (axis d x) (axis d y) t i hi ht)
    rw [mul_comm,mul_comm c109Half,← hz,right_distrib,right_distrib,mul_assoc t,mul_assoc (𝟙+i)] at h
    exact h

theorem tally_compare (d : Bool) (n : TreeN) (x y z : Stream)
        (hz : ∀ j, axis d (z j) = axis d (x j) + -axis d (y j))
        (t i : F) (hi : 𝟘 ≤ i) (ht : t*i=𝟙) :
        tally (weight d) n y ≤ tally (weight d) n x +
            (t*tally (weight d) n x+(𝟙+i)*tally (weight d) n z) := by
    induction n generalizing x y z with
    | nil =>
        change (𝟘 : F) ≤ 𝟘+(t*𝟘+(𝟙+i)*𝟘)
        rw [mul_zero,mul_zero,add_zero,add_zero]
        exact TreeR.le_refl _
    | cons j n ih =>
        cases j
        have h := TreeR.add_le_add (point d _ _ _ (hz o) t i hi ht)
            (ih (tailS x) (tailS y) (tailS z) (fun l => hz (s l)))
        rw [add_add_add_comm,add_add_add_comm (t*_),← left_distrib,← left_distrib] at h
        exact h

theorem tape_axis (p : N) (c : SixArm.Site) (d : Bool) (x y : V p) (j : TreeN) :
        axis d (SixArm.tape p c (D p x y) j) =
        axis d (SixArm.tape p c x j) + -axis d (SixArm.tape p c y j) := by
    cases d <;> simp only [axis,SixArm.tape,omegaHaarCompletion_pair_difference_right,
        Bool.false_eq_true,ite_true,ite_false,neg_add,neg_neg] <;> rw [add_add_add_comm]

theorem quantitative (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : V p) (d : Bool) (n : TreeN) (t i : F) (h : 𝟘 ≤ t) (hi : 𝟘 ≤ i) (ht : t*i=𝟙) :
        SixArm.score p c b u (weight d) y n ≤ SixArm.score p c b u (weight d) x n +
            (t*W p x+(𝟙+i)*W p (D p x y)) := by
    have hl : SixArm.score p c b u (weight d) y n ≤ SixArm.score p c b u (weight d) x n +
            (t*SixArm.score p c b u (weight d) x n+
            (𝟙+i)*SixArm.score p c b u (weight d) (D p x y) n) := by
        unfold SixArm.score
        rw [path_difference p c b u hu]
        exact tally_compare d n _ _ _ (tape_axis p c d _ _) t i hi ht
    exact TreeR.le_trans hl (TreeR.add_le_add_left _ (TreeR.add_le_add
        (TreeR.mul_le_mul_of_nonneg_left h (score_bound p c b u hu x n d))
        (TreeR.mul_le_mul_of_nonneg_left (c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) hi)
            (score_bound p c b u hu _ n d))))

theorem half (k : TreeN) : E (s k)+E (s k) = E k := by
    change ofQ (eps (s k))+(ofQ (eps (s k)) : F) = ofQ (eps k)
    rw [← ofQ_add,eps_succ_add]

theorem dyadic (w : F) (k : TreeN) : ∃ l, w*E l ≤ E k := by
    have hc : ConvergesTo (fun j => E j) 𝟘 := by
        intro j
        refine ⟨j,?_⟩
        intro n hn
        rw [zero_add]
        have h (m : TreeN) : 𝟘 ≤ E m := by
            rw [← ofQ_zero]
            exact ofQ_le_ofQ (eps_nonneg m)
        exact ⟨ofQ_le_ofQ (eps_le_eps hn),c109_add_nonneg (h n) (h j)⟩
    have h := TreeR.converges_mul (omegaRealConverges_constant w) hc
    rw [mul_zero] at h
    obtain ⟨l,hl⟩ := h k
    have hx := (hl l (TreeN.le_refl l)).1
    rw [zero_add] at hx
    exact ⟨l,hx⟩

theorem swap (p : N) (x y : V p) : W p (D p y x) = W p (D p x y) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        r87C_difference_swap p x y,omegaHaarCompletion_pair_neg_left,
        omegaHaarCompletion_pair_neg_right,neg_neg]

def Near (k : TreeN) (x y : F) : Prop := x ≤ y+E k ∧ y ≤ x+E k

theorem all_scores (p : N) (x : V p) (k : TreeN) :
        ∃ a : A, ∀ e : A, OmegaHaarAnchorLE a e →
        ∀ (c : SixArm.Site) (b : TreeN) (u : C), r173RotationUnit u →
        ∀ (n : TreeN) (d : Bool), Near k
            (SixArm.score p c b u (weight d) (P p e x) n)
            (SixArm.score p c b u (weight d) x n) := by
    obtain ⟨j,hj⟩ := dyadic (W p x) (s k)
    rw [mul_comm] at hj
    have hp : 𝟘 < E j := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    have hi0 : 𝟘 ≤ i := TreeR.le_of_lt (c109_pos_of_mul_pos hp
        (by rw [mul_comm,hi]; exact TreeR.zero_lt_one : 𝟘 < i*E j))
    have hr := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) hi0
    obtain ⟨l,hl⟩ := dyadic (𝟙+i) (s k)
    obtain ⟨a,ha⟩ := r185Directed_response_energy p x l
    refine ⟨a,?_⟩
    intro e he c b u hu n d
    let y := P p e x
    have hs : (𝟙+i)*W p (D p x y) ≤ E (s k) :=
        TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hr (ha e he)) hl
    have ht := TreeR.le_of_lt hp
    have hf := TreeR.add_le_add hj hs
    have hb := TreeR.add_le_add (TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left ht
        (omegaHaarCompletion_reminimize_energy_le p e x)) hj) hs
    rw [half] at hf hb
    have hy := quantitative p c b u hu y x d n _ _ ht hi0 hi
    rw [swap p x y] at hy
    exact ⟨TreeR.le_trans (quantitative p c b u hu x y d n _ _ ht hi0 hi)
        (TreeR.add_le_add_left _ hf),TreeR.le_trans hy (TreeR.add_le_add_left _ hb)⟩

end CNNA.ReducedScores
