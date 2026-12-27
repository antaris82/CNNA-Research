import Phase3_0269.ReducedScores

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling
open CNNA.JointStep CNNA.SixArmBudget CNNA.ReducedScores
namespace CNNA.BornEffect

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => r173RotationNorm
local notation "R" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 180000
set_option maxRecDepth 8192

section Output
variable (p : N) (c : SixArm.Site)
local notation "Q" => SixArm.project p c
local notation "K" => SixArm.packet p c

def slots (d : Bool) : TreeN → V p → V p
    | [], _ => Z p
    | _::n, x => A p (Q x n d) (slots d n x)

theorem slots_succ (d : Bool) (n : TreeN) (x : V p) :
        slots p c d (UnitChild.only :: n) x = A p (Q x n d) (slots p c d n x) := rfl

theorem packet_axis (j : TreeN) (d : Bool) (x : V p) :
        B p (K j d) x = axis d (SixArm.tape p c x j) := by
    cases d <;> simp only [SixArm.packet,r169Frame_pair_left,axis,SixArm.tape,
        ite_true,Bool.false_eq_true,ite_false,neg_mul,one_mul]

theorem slot_pair (j : TreeN) (d : Bool) (x y : V p) :
        B p (Q x j d) y = B p x (Q y j d) := by
    rw [SixArm.project,SixArm.project,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p x,
        mul_comm _ c109Half,mul_comm (B p (K j d) y),mul_assoc,mul_assoc,
        mul_comm (B p (K j d) x)]

theorem slots_pair (d : Bool) (n : TreeN) (x y : V p) :
        B p (slots p c d n x) y = B p x (slots p c d n y) := by
    induction n with
    | nil => exact (omegaHaarCompletion_pair_zero_left p y).trans (omegaHaarCompletion_pair_zero_right p x).symm
    | cons h n ih =>
        cases h
        rw [slots_succ,slots_succ,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_right,slot_pair,ih]

theorem off_slot (i j : TreeN) (h : i ≠ j) (d e : Bool) (x : V p) :
        B p (K i d) (Q x j e) = 𝟘 := by
    rw [SixArm.project,omegaHaarCompletion_pair_scale_right,SixArm.packet_disjoint p c h,mul_zero]

theorem later_zero (d : Bool) (n j : TreeN) (x : V p) (h : n ≤ₚ j) :
        B p (K j d) (slots p c d n x) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons v n ih =>
        cases v
        have hn : n <ₚ j := TreeN.lt_of_succ_le h
        rw [slots_succ,omegaHaarCompletion_pair_add_right,
            off_slot p c j n (Ne.symm (TreeN.ne_of_lt hn)),ih (TreeN.le_of_lt hn),zero_add]

theorem matching (d : Bool) (n j : TreeN) (x : V p) (h : j <ₚ n) :
        B p (K j d) (slots p c d n x) = B p (K j d) x := by
    induction n with
    | nil => exact (TreeN.not_lt_zero j h).elim
    | cons v n ih =>
        cases v
        rw [slots_succ,omegaHaarCompletion_pair_add_right]
        rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h) with e|e
        · subst j
          rw [SixArm.matching,later_zero p c d n n x (TreeN.le_refl n),add_zero]
        · rw [off_slot p c j n (TreeN.ne_of_lt e),ih e,zero_add]

theorem other_axis (d : Bool) (n j : TreeN) (x : V p) :
        B p (K j d) (slots p c (!d) n x) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons v n ih =>
        cases v
        rw [slots_succ,omegaHaarCompletion_pair_add_right,ih,add_zero]
        rcases TreeN.lt_or_eq_or_gt j n with h|h|h
        · exact off_slot p c j n (TreeN.ne_of_lt h) _ _ x
        · subst j
          have he : B p (K n d) (K n (!d)) = 𝟘 := by
              cases d
              · exact SixArm.packet_opposite p c n
              · exact (omegaHaarCompletion_pair_comm p _ _).trans (SixArm.packet_opposite p c n)
          rw [SixArm.project,omegaHaarCompletion_pair_scale_right,he,mul_zero]
        · exact off_slot p c j n (Ne.symm (TreeN.ne_of_lt h)) _ _ x

theorem slots_agree (d : Bool) (n : TreeN) (x y : V p)
        (h : ∀ j, j <ₚ n → B p (K j d) x = B p (K j d) y) :
        slots p c d n x = slots p c d n y := by
    induction n with
    | nil => rfl
    | cons v n ih =>
        cases v
        rw [slots_succ,slots_succ,SixArm.project,SixArm.project,h n (TreeN.lt_succ_self _),
            ih (fun j hj => h j (TreeN.lt_trans hj (TreeN.lt_succ_self _)))]

theorem slots_nested (d : Bool) (n m : TreeN) (x : V p) (hm : m ≤ₚ n) :
        slots p c d m (slots p c d n x) = slots p c d m x :=
    slots_agree p c d m _ _ (fun j hj => matching p c d n j x (TreeN.lt_of_lt_of_le hj hm))

theorem slots_cross (d : Bool) (n m : TreeN) (x : V p) :
        slots p c d m (slots p c (!d) n x) = Z p := by
    induction m with
    | nil => rfl
    | cons v m ih =>
        cases v
        rw [slots_succ,ih,omegaHaarCompletion_add_zero,SixArm.project,
            other_axis,zero_mul,omegaHaarCompletion_scale_zero]

theorem tally_last (f : C → F) (n : TreeN) (a : Stream) :
        tally f (UnitChild.only :: n) a = f (a n) + tally f n a := by
    induction n generalizing a with
    | nil => rfl
    | cons v n ih =>
        cases v
        change f (a o)+tally f (UnitChild.only :: n) (tailS a) = f (a (s n))+(f (a o)+tally f n (tailS a))
        rw [ih,← add_assoc,add_comm (f (a o)),add_assoc]
        rfl

theorem slots_score (d : Bool) (n : TreeN) (x : V p) :
        B p (slots p c d n x) x = tally (weight d) n (SixArm.tape p c x) := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_left p _
    | cons v n ih =>
        cases v
        rw [slots_succ,omegaHaarCompletion_pair_add_left,ih,tally_last,
            SixArm.project,omegaHaarCompletion_pair_scale_left,packet_axis,
            mul_assoc,mul_comm c109Half,← mul_assoc]
        rfl

end Output

section Dynamics
variable (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
local notation "T" => SixArm.path p c b u
local notation "U" => SixArm.step p c b u
local notation "I" => SixArm.back p c b u

def pull (n : TreeN) (x : V p) : V p := n.foldl (fun w _ => I w) x

def effect (d : Bool) (n : TreeN) (x : V p) : V p :=
    pull p c b u n (slots p c d n (T x n))

local notation "P" => effect p c b u
local notation "L" => pull p c b u

theorem path_pull (hu : r173RotationUnit u) (n : TreeN) (x : V p) : T (L n x) n = x := by
    induction n generalizing x with
    | nil => rfl
    | cons v n ih =>
        cases v
        change U (T (L n (I x)) n) = _
        rw [ih,(SixArm.reversible p c b u hu x).2]

theorem path_pair (hu : r173RotationUnit u) (n : TreeN) (x y : V p) :
        B p (T x n) (T y n) = B p x y := by
    induction n with
    | nil => rfl
    | cons v n ih =>
        cases v
        exact (SixArm.pair p c b u hu (T x n) (T y n)).trans ih

theorem path_effect (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        T (P d n x) n = slots p c d n (T x n) := by
    rw [effect,path_pull p c b u hu]

theorem dual (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x y : V p) :
        B p (P d n x) y = B p (slots p c d n (T x n)) (T y n) := by
    rw [← path_pair p c b u hu n,path_effect p c b u hu]

theorem self (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x y : V p) :
        B p (P d n x) y = B p x (P d n y) := by
    rw [dual p c b u hu,slots_pair,← path_effect p c b u hu,path_pair p c b u hu]

theorem idem (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        P d n (P d n x) = P d n x := by
    rw [effect,path_effect p c b u hu,slots_nested p c d n n _ (TreeN.le_refl n)]
    rfl

theorem diagonal (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        B p (P d n x) x = SixArm.score p c b u (weight d) x n :=
    (dual p c b u hu d n x x).trans (slots_score p c d n _)

theorem energy (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        W p (P d n x) = SixArm.score p c b u (weight d) x n := by
    rw [← omegaHaarCompletion_pair_self,← self p c b u hu,idem p c b u hu,diagonal p c b u hu]

theorem cross (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        P d n (P (!d) n x) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_comm,dual p c b u hu,path_effect p c b u hu,slots_cross,
        omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]

theorem orthogonal (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x y : V p) :
        B p (P d n x) (P (!d) n y) = 𝟘 := by
    rw [self p c b u hu,cross p c b u hu,omegaHaarCompletion_pair_zero_right]

theorem additive (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x y : V p) :
        P d n (A p x y) = A p (P d n x) (P d n y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← self p c b u hu,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        self p c b u hu,self p c b u hu]

theorem scalar (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) (a : F) :
        P d n (S p a x) = S p a (P d n x) :=
    r165SelfAdjoint_scale p (P d n) (self p c b u hu d n) a x

theorem diff (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x y : V p) :
        P d n (R p x y) = R p (P d n x) (P d n y) :=
    r165SelfAdjoint_difference p (P d n) (self p c b u hu d n) x y

theorem pythagoras (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        W p (P d n x) + W p (R p x (P d n x)) = W p x := by
    have hh : B p (P d n x) (R p x (P d n x)) = 𝟘 := by
        rw [omegaHaarCompletion_pair_difference_right,← self p c b u hu,idem p c b u hu,add_neg_cancel]
    rw [← omegaHaarCompletion_pair_self p (R p x (P d n x)),omegaHaarCompletion_pair_difference_left,
        hh,neg_zero,add_zero,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p x (P d n x),← omegaHaarCompletion_pair_self p (P d n x),
        ← self p c b u hu,idem p c b u hu,← add_assoc,add_comm _ (B p x x),add_assoc,
        add_neg_cancel,add_zero,omegaHaarCompletion_pair_self]

theorem support (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        W p (P d n x) = D (SixArm.bank p c (P d n x)) +
                            inputPrefix (SixArm.inlet p c (P d n x)) n := by
    let y := P d n x
    apply TreeR.le_antisymm
    · have h := energy p c b u hu d n y
      unfold y at h
      rw [idem p c b u hu,SixArm.score_eq p c b u hu] at h
      rw [h]
      cases d
      · exact prefix_plus_bound b u hu (SixArm.read p c y) n
      · exact prefix_minus_bound b u hu (SixArm.read p c y) n
    · rw [← omegaHaarCompletion_pair_self]
      exact ReadBudget.joint_budget p c y n

end Dynamics
end CNNA.BornEffect
