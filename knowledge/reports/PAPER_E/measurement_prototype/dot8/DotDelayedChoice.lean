import OneStepVisibility

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
open CNNA.PaperFOutletLimit ListOps
open CNNA.TwinMirror CNNA.MirrorReadout CNNA.Recombination CNNA.MirrorVisibility
open CNNA.Aperture CNNA.Orientation CNNA.Peak CNNA.MirrorOverlap
namespace CNNA.DotDelayedChoice

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair

variable (p : N)
def inMode : H p := probe p (Slot.bank (n := o)) ce
def emptyMode : H p := probe p (Slot.bank (n := o)) ck

def split (x : H p) := r174AmbientRotation p (inMode p) (emptyMode p) otherMixer x

theorem splitter_pair (x y : H p) :
        B p (split p x) (split p y) = B p x y :=
    r174AmbientRotation_pair p _ _ x y (frame p (Slot.bank (n := o)) (lr₁ (Slot.bank (n := o)))) otherMixer otherMixer_unit

theorem in_unit : B p (inMode p) (inMode p) = 𝟙 := probe_self p (Slot.bank (n := o)) ce

theorem split_balanced : split p (inMode p) = preparation p half := by
    have h : r170OrthonormalFrame p (inMode p) (emptyMode p) := frame p (Slot.bank (n := o)) (lr₁ (Slot.bank (n := o)))
    unfold split
    calc
        _ = r174AmbientRotation p (inMode p) (emptyMode p) otherMixer
            (r169Frame p (inMode p) (emptyMode p) 𝟙 𝟘) :=
                congrArg (r174AmbientRotation p (inMode p) (emptyMode p) otherMixer)
                    (r169Frame_first p (inMode p) (emptyMode p)).symm
        _ = _ := by
            rw [r174AmbientRotation_onFrame p _ _ h,r173RotationAction_coordinates p _ _ otherMixer h]
            change r169Frame p (inMode p) (emptyMode p)
                (half*𝟙+ -(half*𝟘)) (half*𝟙+half*𝟘) = preparation p half
            simp only [mul_one,mul_zero,neg_zero,add_zero]
            unfold preparation SixArm.prepare r169Frame
            rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
                omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
            rfl

variable (b : TreeN) (z : C)

def upstream (n : TreeN) : H p := TwinMirror.orbit p b z (split p (inMode p)) n

theorem upstream_state (n : TreeN) : upstream p b z n = state p b z n := by
    unfold upstream state
    rw [split_balanced]

theorem upstream_energy (hz : r173RotationUnit z) (n : TreeN) :
        B p (upstream p b z n) (upstream p b z n) = 𝟙 := by
    unfold upstream
    rw [orbit_pair p b z hz,splitter_pair,in_unit]

def output {n : TreeN} (closed : Bool) (q : C) (x : H p) (L : List (Slot n)) : H p :=
    if closed then maskGate p q x L else x

def outcome (closed : Bool) (q : C) {n : TreeN} (L : List (Slot n)) : H p :=
    output p closed q (upstream p b z n) L

def readL {n : TreeN} (L : List (Slot n)) (x : H p) : F :=
    sumRL L (fun j => D (left p j x))

def readR {n : TreeN} (L : List (Slot n)) (x : H p) : F :=
    sumRL L (fun j => D (right p j x))

theorem output_pair {n : TreeN} (closed : Bool) (q : C) (hq : r173RotationUnit q)
        (x y : H p) (L : List (Slot n)) :
        B p (output p closed q x L) (output p closed q y L) = B p x y := by
    cases closed
    · rfl
    · exact mask_pair p q hq x y L

theorem unread_slots {n : TreeN} (closed : Bool) (q : C) (hq : r173RotationUnit q)
        (x : H p) (L : List (Slot n)) (j : Slot n) (hd : ∀ i, i ∈ L → age j ≠ age i) :
        left p j (output p closed q x L) = left p j x ∧
        right p j (output p closed q x L) = right p j x := by
    cases closed
    · exact ⟨rfl,rfl⟩
    · exact mask_off p q hq x j L hd

theorem terminal_energy (hz : r173RotationUnit z) {n : TreeN} (closed : Bool)
        (q : C) (hq : r173RotationUnit q) (L : List (Slot n)) :
        B p (outcome p b z closed q L) (outcome p b z closed q L) = 𝟙 := by
    unfold outcome
    rw [output_pair p closed q hq,upstream_energy p b z hz]

theorem open_slot (hz : r173RotationUnit z) {n : TreeN} (q : C) (L : List (Slot n)) (j : Slot n) :
        D (left p j (outcome p b z false q L)) = weight b j*c109Half ∧
        D (right p j (outcome p b z false q L)) = weight b j*c109Half := by
    unfold outcome output
    change D (left p j (upstream p b z n)) = _ ∧ D (right p j (upstream p b z n)) = _
    rw [upstream_state,left_read,right_read]
    change D (leftRead p b z half j) = _ ∧ D (rightRead p b z half j) = _
    have h := actual_norms p b z half hz j
    rw [half_sq] at h
    exact h

theorem sum_right_mul {α : Type} (L : List α) (f : α → F) (a : F) :
        sumRL L (fun j => f j*a) = sumRL L f*a := by
    induction L with
    | nil => exact (zero_mul a).symm
    | cons j js ih =>
        rw [sumRL_cons,sumRL_cons,ih,right_distrib]

theorem open_read (hz : r173RotationUnit z) {n : TreeN} (q : C) (L : List (Slot n)) :
        readL p L (outcome p b z false q L) = totalMass b L*c109Half ∧
        readR p L (outcome p b z false q L) = totalMass b L*c109Half := by
    unfold readL readR totalMass
    constructor
    · rw [← sum_right_mul]
      exact sumRL_congr L (fun j hj => (open_slot p b z hz q L j).1)
    · rw [← sum_right_mul]
      exact sumRL_congr L (fun j hj => (open_slot p b z hz q L j).2)

theorem open_full (hz : r173RotationUnit z) (n : TreeN) (q : C) :
        readL p (full n) (outcome p b z false q (full n)) = c109Half ∧
        readR p (full n) (outcome p b z false q (full n)) = c109Half := by
    have h := open_read p b z hz q (full n)
    rw [full_mass,one_mul] at h
    exact h

theorem both_open_positive (hz : r173RotationUnit z) (n : TreeN) (q : C) :
        𝟘 < readL p (full n) (outcome p b z false q (full n)) ∧
        𝟘 < readR p (full n) (outcome p b z false q (full n)) := by
    rw [(open_full p b z hz n q).1,(open_full p b z hz n q).2]
    exact ⟨c109_half_pos,c109_half_pos⟩

theorem closed_read (hz : r173RotationUnit z) {n : TreeN} (q : C) (hq : r173RotationUnit q)
        (L : List (Slot n)) (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        readL p L (outcome p b z true q L)+readR p L (outcome p b z true q L) = totalMass b L ∧
        readL p L (outcome p b z true q L)+ -(readR p L (outcome p b z true q L)) =
            (M q (overlapRead b z L)).1 := by
    unfold outcome output
    change readL p L (maskGate p q (upstream p b z n) L)+readR p L (maskGate p q (upstream p b z n) L) = _
        ∧ _ 
    rw [upstream_state]
    exact ⟨mask_total p b z q hz hq L hd,mask_contrast p b z q hz hq L hd⟩

theorem closed_full (hz : r173RotationUnit z) (n : TreeN) (q : C) (hq : r173RotationUnit q) :
        readL p (full n) (outcome p b z true q (full n))+
            readR p (full n) (outcome p b z true q (full n)) = 𝟙 ∧
        readL p (full n) (outcome p b z true q (full n))+
            -(readR p (full n) (outcome p b z true q (full n))) =
            (M q (overlapRead b z (full n))).1 := by
    have h := closed_read p b z hz q hq (full n) (full_distinct n)
    rw [full_mass] at h
    exact h

theorem half_sum (a d : F) (x y : F) (ht : x+y = a) (hc : x+ -y = d) :
        x = (a+d)*c109Half ∧ y = (a+ -d)*c109Half := by
    have H₁ : (x+y)+(x+ -y) = x+x := by
        exact polyCheck_sound (lookup [x,y]) (show polyCheck
            ((PE.var o+PE.var (s o))+(PE.var o+ -(PE.var (s o))))
            (PE.var o+PE.var o) = true from by decide +kernel)
    have H₂ : (x+y)+ -(x+ -y) = y+y := by
        exact polyCheck_sound (lookup [x,y]) (show polyCheck
            ((PE.var o+PE.var (s o))+ -(PE.var o+ -(PE.var (s o))))
            (PE.var (s o)+PE.var (s o)) = true from by decide +kernel)
    rw [ht,hc] at H₁ H₂
    constructor
    · rw [H₁,right_distrib,← left_distrib,c109_half_double,mul_one]
    · rw [H₂,right_distrib,← left_distrib,c109_half_double,mul_one]

theorem closed_formula (hz : r173RotationUnit z) {n : TreeN} (q : C) (hq : r173RotationUnit q)
        (L : List (Slot n)) (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        readL p L (outcome p b z true q L) =
          (totalMass b L+(M q (overlapRead b z L)).1)*c109Half ∧
        readR p L (outcome p b z true q L) =
          (totalMass b L+ -((M q (overlapRead b z L)).1))*c109Half := by
    obtain ⟨ht,hc⟩ := closed_read p b z hz q hq L hd
    exact half_sum _ _ _ _ ht hc

theorem unit_power (k : TreeN) : r240Powers U k = U := by
    induction k with
    | nil => rfl
    | cons h k ih =>
        cases h
        change r240Powers U (s k) = U
        rw [r240_power_succ,ih,r173Rotation_mul_one]

theorem unit_phase (k : TreeN) : csq (outletPhase U U k) = U := by
    unfold outletPhase csq
    rw [unit_power,r173Rotation_mul_one,r173Rotation_mul_one]

theorem balanced_overlap {n : TreeN} (L : List (Slot n)) :
        overlapRead b U L = creal (totalMass b L) := by
    unfold overlapRead
    calc
        _ = csum L (fun j => creal (weight b j)) :=
            csum_congr _ _ _ (fun j => by rw [unit_phase,r173Rotation_mul_one])
        _ = _ := by
            unfold totalMass csum creal
            apply Prod.ext
            · rfl
            · change sumRL L (fun _ => (𝟘 : F)) = 𝟘
              induction L with
              | nil => rfl
              | cons j js ih =>
                  rw [sumRL_cons,zero_add]
                  exact ih

theorem full_balanced_overlap (n : TreeN) : overlapRead b U (full n) = U := by
    rw [balanced_overlap,full_mass]
    rfl

def opposite : C := creal (-𝟙)

theorem opposite_unit : r173RotationUnit opposite := by
    change (-𝟙)*(-𝟙)+𝟘*𝟘 = (𝟙 : F)
    rw [r67C_id7,one_mul,zero_mul,add_zero]

theorem closed_bright (n : TreeN) :
        readL p (full n) (outcome p b U true U (full n)) = 𝟙 ∧
        readR p (full n) (outcome p b U true U (full n)) = 𝟘 := by
    have h := closed_formula p b U r173Rotation_one_unit U r173Rotation_one_unit (full n) (full_distinct n)
    rw [full_mass,full_balanced_overlap,r173Rotation_mul_one] at h
    change _ = (𝟙+𝟙)*c109Half ∧ _ = (𝟙+ -𝟙)*c109Half at h
    rw [right_distrib,one_mul,c109_half_double,add_neg_cancel,zero_mul] at h
    exact h

theorem closed_dark (n : TreeN) :
        readL p (full n) (outcome p b U true opposite (full n)) = 𝟘 ∧
        readR p (full n) (outcome p b U true opposite (full n)) = 𝟙 := by
    have h := closed_formula p b U r173Rotation_one_unit opposite opposite_unit (full n) (full_distinct n)
    rw [full_mass,full_balanced_overlap,r173Rotation_mul_one] at h
    change _ = (𝟙+ -𝟙)*c109Half ∧ _ = (𝟙+ -(-𝟙))*c109Half at h
    rw [add_neg_cancel,zero_mul,neg_neg,right_distrib,one_mul,c109_half_double] at h
    exact h

theorem no_open_exclusive_positive (hz : r173RotationUnit z) (n : TreeN) (q : C) :
        ¬ (readL p (full n) (outcome p b z false q (full n)) = 𝟘 ∨
          readR p (full n) (outcome p b z false q (full n)) = 𝟘) := by
    intro h
    have hpos := both_open_positive p b z hz n q
    rcases h with h | h
    · rw [h] at hpos
      exact TreeR.lt_irrefl _ hpos.1
    · rw [h] at hpos
      exact TreeR.lt_irrefl _ hpos.2

theorem one_path_no_fringe {n : TreeN} (L : List (Slot n)) (x : H p) (q : C)
        (hq : r173RotationUnit q) (hd : L.Pairwise (fun i j => age i ≠ age j))
        (hl : ∀ j, j ∈ L → left p j x = czero ∨ right p j x = czero) :
        readL p L (output p true q x L) = (readL p L x+readR p L x)*c109Half ∧
        readR p L (output p true q x L) = (readL p L x+readR p L x)*c109Half := by
    have hzero (j : Slot n) (hj : InL j L) :
            mirror (left p j x) (right p j x) = czero := by
        rcases hl j (mem_of_InL hj) with h | h
        · rw [h,mirror,cmul_zero]
        · rw [h,mirror]
          change M czero (left p j x) = czero
          rw [r173Rotation_mul_comm,cmul_zero]
    have contrast (j : Slot n) (hj : InL j L) :
            D (left p j (maskGate p q x L))+ -(D (right p j (maskGate p q x L))) = 𝟘 := by
        obtain ⟨hl,hr⟩ := mask_on p q hq x j L hd (mem_of_InL hj)
        rw [hl,hr,mix_contrast,mirror_rotate,hzero j hj,cmul_zero]
        exact add_zero _
    have total (j : Slot n) (hj : InL j L) :
            D (left p j (maskGate p q x L))+ D (right p j (maskGate p q x L)) =
                D (left p j x)+ D (right p j x) := by
        obtain ⟨hl,hr⟩ := mask_on p q hq x j L hd (mem_of_InL hj)
        rw [hl,hr,unit_sum _ _ _ hq]
    have result (j : Slot n) (hj : InL j L) :
            D (left p j (maskGate p q x L)) = (D (left p j x)+D (right p j x))*c109Half ∧
            D (right p j (maskGate p q x L)) = (D (left p j x)+D (right p j x))*c109Half := by
        have h := half_sum _ _ _ _ (total j hj) (contrast j hj)
        rw [neg_zero,add_zero] at h
        exact h
    change sumRL L _ = (sumRL L _+sumRL L _)*c109Half ∧
           sumRL L _ = (sumRL L _+sumRL L _)*c109Half
    rw [← sumRL_add,← sum_right_mul]
    exact ⟨sumRL_congr L (fun j hj => (result j hj).1),sumRL_congr L (fun j hj => (result j hj).2)⟩

theorem bright_not_path_tagged (n : TreeN) :
        ¬ (∀ j, j ∈ full n →
          left p j (upstream p b U n) = czero ∨ right p j (upstream p b U n) = czero) := by
    intro h
    obtain ⟨hl,hr⟩ := one_path_no_fringe p (full n) (upstream p b U n) U
        r173Rotation_one_unit (full_distinct n) h
    have hh := hl.trans hr.symm
    change readL p (full n) (outcome p b U true U (full n)) =
        readR p (full n) (outcome p b U true U (full n)) at hh
    rw [(closed_bright p b n).1,(closed_bright p b n).2] at hh
    have hp : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
    rw [hh] at hp
    exact TreeR.lt_irrefl _ hp

end CNNA.DotDelayedChoice
