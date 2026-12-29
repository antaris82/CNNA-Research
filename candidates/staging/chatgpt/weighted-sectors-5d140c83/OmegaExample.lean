import BoundaryPair

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.ResponseConductance
open JoinedSchur
local notation "F" => QStar
set_option maxHeartbeats 600000

local notation "O" => TreeN.zero
local notation "I" => TreeN.one
local notation "C" => TreeN.two
local notation "N" => OmegaNode O
local notation "st" => omegaStep O
local notation "two" => ((𝟙 : F) + 𝟙)
local notation "three" => ((𝟙 : F) + two)
local notation "five" => (two + three)
local notation "eight" => (five + three)

def ids : List TreeN := [O,I]

theorem nonempty : ∃ c, InL c ids := ⟨O,Or.inl rfl⟩

theorem distinct : NodupL (C::ids) ∧ NodupL ids := by
    have d : C ≠ O := by decide +kernel
    have e : C ≠ I := by decide +kernel
    have f : O ≠ I := by decide +kernel
    have n : NodupL ids :=
        ⟨fun h => Or.elim h f (fun w => False.elim w),⟨fun h => h,True.intro⟩⟩
    exact ⟨⟨fun h => Or.elim h d (fun w => Or.elim w e (fun z => False.elim z)),n⟩,n⟩

def probe (p x : N) : F :=
    if omegaParent O x = p then 𝟘 else if omegaIncoming O x = O then 𝟙 else 𝟘

variable (p : N)
def outer := trace p ids nonempty (probe p)
def inner := trace (st p C) ids nonempty (probe p)

theorem one_edge (U : N → F) :
    (omegaParent O (st p C),omegaIncoming O (st p C)) = (p,C) ∧
    omegaMarkedStarEnergy p (C::ids) U + omegaMarkedStarEnergy (st p C) ids U =
        energy (trace p ids nonempty U) (trace (st p C) ids nonempty U) (U p) (U (st p C)) :=
    ⟨omegaChildStar_parentEdge _ _ _,primitive p C ids ids nonempty nonempty U⟩

theorem outer_zero (j : TreeN) : (outer p).values j = 𝟘 := by
    change probe p (st p j) = _
    rw [probe,omegaParent_step,ite_eq_left rfl]

theorem inner_entry (j : TreeN) : (inner p).values j = if j = O then 𝟙 else 𝟘 := by
    have h : st p C ≠ p := fun e => omegaHeight_step_ne O p C (congrArg (omegaHeight O) e)
    change probe p (st (st p C) j) = _
    rw [probe,omegaParent_step,omegaIncoming_step,ite_eq_right h]

theorem input :
        drive (outer p) = 𝟘 ∧ drive (inner p) = 𝟙 ∧
        (inner p).values O = 𝟙 ∧ (inner p).values I = 𝟘 := by
    have a : (inner p).values O = 𝟙 := by rw [inner_entry,ite_eq_left rfl]
    have b : (inner p).values I = 𝟘 := by rw [inner_entry,ite_eq_right (show I ≠ O by decide +kernel)]
    refine ⟨?_,?_,a,b⟩
    · change (outer p).values O + ((outer p).values I + 𝟘) = 𝟘
      rw [outer_zero,outer_zero,add_zero,add_zero]
    · change (inner p).values O + ((inner p).values I + 𝟘) = 𝟙
      rw [a,b,add_zero,add_zero]

theorem sizes : size (outer p) = two ∧ size (inner p) = two := by
    have h : natCast (K := F) (I + I) = two := by rw [natCast_add,natCast_one]
    exact ⟨h,h⟩

theorem determinant : det (outer p) (inner p) = eight := by
    rw [det_split]
    unfold degree
    rw [(sizes p).1,(sizes p).2,left_distrib _ 𝟙 𝟙,mul_one,←add_assoc]

theorem cos_ratio {w a b : F} (h : w < 𝟙) (e : a*w = b) :
        (a + -b) * cosine w = -b := by
    have f : a + -b = a*(𝟙 + -w) := by rw [mul_sub,mul_one,e]
    rw [f,mul_assoc]
    unfold cosine
    rw [mul_left_comm (𝟙 + -w),mul_inv_self (ne_of_lt (gap h)).symm,mul_one,mul_neg,e]

theorem exact_example :
        three * first (inner p) = 𝟙 ∧ eight * joint (outer p) (inner p) = three ∧
        two * cosine (first (inner p)) = -𝟙 ∧
        five * cosine (joint (outer p) (inner p)) = -three := by
    obtain ⟨n,m⟩ := sizes p
    have hw := joint_below (outer p) (inner p) (le_of_eq m.symm)
    have a := first_eq (inner p)
    have b := joint_eq (outer p) (inner p)
    rw [determinant] at b
    unfold degree at a b
    rw [m] at a
    rw [n] at b
    refine ⟨a,b,?_,?_⟩
    · have h := cos_ratio (lt_trans (strict_change _ _) hw) a
      rwa [add_comm 𝟙 two,add_sub_cancel_right] at h
    · have h := cos_ratio hw b
      rwa [add_sub_cancel_right] at h

theorem measured :
        (terminal (inner p) O (update (inner p) 𝟘),terminal (inner p) I (update (inner p) 𝟘)) =
            (𝟙 + -first (inner p),-first (inner p)) ∧
        (terminal (inner p) O (right (outer p) (inner p)),terminal (inner p) I (right (outer p) (inner p))) =
            (𝟙 + -joint (outer p) (inner p),-joint (outer p) (inner p)) := by
    obtain ⟨a,b,c,d⟩ := input p
    exact pair_column _ _ a b O I c d

theorem repeated (k : TreeN) :
        let a := observed (outer p) (inner p) k
        let b := sweep (outer p) (inner p) a
        𝟘 < a ∧ a < b ∧ b < joint (outer p) (inner p) ∧
        cosine (joint (outer p) (inner p)) < cosine b ∧ cosine b < cosine a :=
    alternating_change _ _ (input p).1 (input p).2.1 (le_of_eq (sizes p).2.symm) k

def opposite (p x : N) : F :=
    if omegaParent O x = p then (if omegaIncoming O x = O then 𝟙 else 𝟘) else 𝟘

def outerLeft := trace p ids nonempty (opposite p)
def innerLeft := trace (st p C) ids nonempty (opposite p)

theorem triangle_example :
        let L := outerLeft p
        let R := innerLeft p
        let t := right L R
        eight * terminal R O t = -𝟙 ∧ eight * terminal R I t = -𝟙 ∧
        eight * terminal (inner p) I (right (outer p) (inner p)) = -(three) := by
    intro L R t
    have z (j : TreeN) : R.values j = 𝟘 := by
        have h : st p C ≠ p := fun e => omegaHeight_step_ne O p C (congrArg (omegaHeight O) e)
        change opposite p (st (st p C) j) = _
        rw [opposite,omegaParent_step,ite_eq_right h]
    have a : drive L = 𝟙 := by
        change opposite p (st p O) + (opposite p (st p I) + 𝟘) = 𝟙
        unfold opposite
        rw [omegaParent_step,omegaParent_step,omegaIncoming_step,omegaIncoming_step,
            ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,ite_eq_right (show I ≠ O by decide +kernel),
            add_zero,add_zero]
    have b : drive R = 𝟘 := by
        change R.values O + (R.values I + 𝟘) = 𝟘
        rw [z,z,add_zero,add_zero]
    obtain ⟨i,j,_⟩ := triangle L R a b O I (z O) (z I)
    have h : eight * cross L R = 𝟙 := by
        have hd : det L R = eight := determinant p
        rw [←hd]
        exact mul_inv_self (ne_of_lt (det_pos L R)).symm
    have e := congrArg Prod.snd (measured p).2
    change terminal (inner p) I (right (outer p) (inner p)) = -joint (outer p) (inner p) at e
    unfold t
    rw [i,j,e,mul_neg,h,mul_neg,(exact_example p).2.1]
    exact ⟨rfl,rfl,rfl⟩

theorem different_order :
        update (outer p) 𝟘 = 𝟘 ∧ 𝟘 < update (outer p) (update (inner p) 𝟘) := by
    obtain ⟨a,b,_⟩ := input p
    rw [local_step,local_step,local_step,a,b,zero_add,mul_zero,zero_add,mul_one,add_zero]
    exact ⟨rfl,mul_pos (first_pos _) (first_pos _)⟩

end LocalStar.Rootless.ResponseConductance
