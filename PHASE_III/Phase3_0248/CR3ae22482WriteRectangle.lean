import Phase3_0247.CR56640a52MemoryTrain

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.WriteRectangle
open Energy LocalStar.PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize

variable (p : N)

def gap (x y : H p) := E p (D p x y)

def sides (w x y z : H p) :=
    (gap p w x + gap p w y) + (gap p z x + gap p z y)

def diagonals (w x y z : H p) := gap p w z + gap p x y

def defect (w x y z : H p) := D p (A p w z) (A p x y)

private def q (x y z : PE) := (x + -y) + -(y + -z)

private def a0 := PE.var o
private def a1 := PE.var (s o)
private def a2 := PE.var (s (s o))
private def a3 := PE.var (s (s (s o)))
private def a4 := PE.var (s (s (s (s o))))
private def a5 := PE.var (s (s (s (s (s o)))))
private def a6 := PE.var (s (s (s (s (s (s o))))))
private def a7 := PE.var (s (s (s (s (s (s (s o)))))))
private def a8 := PE.var (s (s (s (s (s (s (s (s o))))))))
private def a9 := PE.var (s (s (s (s (s (s (s (s (s o)))))))))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
private theorem four_check : polyCheck
    ((q a0 a4 a1 + q a0 a5 a2) + (q a3 a6 a1 + q a3 a7 a2))
    ((((a0+a8 + -(a4+a5)) + (a8+a3 + -(a6+a7))) +
       -((a4+a6 + -(a1+a9)) + (a5+a7 + -(a9+a2)))) +
        (q a0 a8 a3 + q a1 a9 a2)) = true := by decide +kernel

theorem gap_expansion (x y : H p) : gap p x y =
    (B p x x + -B p x y) + -(B p x y + -B p y y) := by
    rw [gap,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p y x]

set_option maxHeartbeats 1300000 in
theorem rectangle (w x y z : H p) :
    sides p w x y z = E p (defect p w x y z) + diagonals p w x y z := by
    unfold sides diagonals defect
    simp only [gap_expansion,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right]
    rw [omegaHaarCompletion_pair_comm p z w,omegaHaarCompletion_pair_comm p y x,
        omegaHaarCompletion_pair_comm p x w,omegaHaarCompletion_pair_comm p y w,
        omegaHaarCompletion_pair_comm p x z,omegaHaarCompletion_pair_comm p y z]
    exact polyCheck_sound (ρ := lookup [B p w w,B p x x,B p y y,B p z z,
        B p w x,B p w y,B p z x,B p z y,B p w z,B p x y]) four_check

theorem zero_iff (w x y z : H p) :
    sides p w x y z = diagonals p w x y z ↔ A p w z = A p x y := by
    rw [rectangle]
    constructor
    · intro he
      have hh := CRing.add_right_cancel (he.trans (zero_add _).symm)
      have hd := (omegaHaarCompletion_energy_zero_iff p _).mp hh
      apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
      exact omegaHaarNamedEnergyCompletion_pinned_injective p
        (hd.trans (omegaHaarCompletion_zero_pinned p).symm)
    · intro he
      have hd : defect p w x y z = Z p := (omegaHaarCompletion_difference_zero_iff p _ _).mpr he
      rw [hd,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left,zero_add]

theorem flat_input (w a m : H p) :
    sides p w (A p w a) (A p w m) (A p (A p w a) m) =
    diagonals p w (A p w a) (A p w m) (A p (A p w a) m) := by
    apply (zero_iff p _ _ _ _).mpr
    rw [← omegaHaarCompletion_add_assoc p w,omegaHaarCompletion_add_comm p w (A p w a),
        omegaHaarCompletion_add_assoc p (A p w a)]

def SameGaps (U : H p → H p) (w x y z : H p) : Prop :=
    gap p (U w) (U x) = gap p w x ∧ gap p (U w) (U y) = gap p w y ∧
    gap p (U z) (U x) = gap p z x ∧ gap p (U z) (U y) = gap p z y ∧
    gap p (U w) (U z) = gap p w z ∧ gap p (U x) (U y) = gap p x y

theorem affine_rectangle (U : H p → H p) (w a m : H p)
    (hu : SameGaps p U w (A p w a) (A p w m) (A p (A p w a) m)) :
    A p (U w) (U (A p (A p w a) m)) = A p (U (A p w a)) (U (A p w m)) := by
    apply (zero_iff p _ _ _ _).mp
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hu
    unfold sides diagonals
    rw [h1,h2,h3,h4,h5,h6]
    exact flat_input p w a m

theorem probe_unchanged (U : H p → H p) (w a m : H p)
    (hu : SameGaps p U w (A p w a) (A p w m) (A p (A p w a) m))
    (probe : H p → R) (lin : ∀ x y, probe (A p x y) = probe x + probe y)
    (quiet : probe (U (A p w m)) = probe (U w)) :
    probe (U (A p (A p w a) m)) = probe (U (A p w a)) := by
    have hh := congrArg probe (affine_rectangle p U w a m hu)
    rw [lin,lin,quiet,add_comm (probe (U (A p w a)))] at hh
    exact CRing.add_left_cancel hh

theorem fresh_equal (g : FFLateralSite) (U : H p → H p) (w a m : H p)
    (hu : SameGaps p U w (A p w a) (A p w m) (A p (A p w a) m))
    (b : Bool) (k : TreeN)
    (quiet : ffDRPRecordCoordinates p g (U (A p w m)) b k = ffDRPRecordCoordinates p g (U w) b k) :
    ffDRPRecordCoordinates p g (U (A p (A p w a) m)) b k =
      ffDRPRecordCoordinates p g (U (A p w a)) b k := by
    apply probe_unchanged p U w a m hu (fun x => ffDRPRecordCoordinates p g x b k) _ quiet
    intro x y
    rw [ffDRPRecordCoordinates,omegaHaarCompletion_pair_add_right,left_distrib]
    rfl

theorem veto_price (c : OmegaHaarAnchorIndex) (w x y z : H p)
    (veto : P p c z = P p c y) :
    gap p (P p c w) (P p c x) + diagonals p w x y z ≤ sides p w x y z := by
    have he : P p c (defect p w x y z) = D p (P p c w) (P p c x) := by
        rw [defect,omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,
            omegaHaarCompletion_reminimize_add,veto]
        apply omegaHaarCompletion_pair_ext p
        intro u
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,neg_add,
            add_add_add_comm,add_neg_cancel,add_zero]
    rw [rectangle,gap,← he]
    exact TreeR.add_le_add_right _ (omegaHaarCompletion_reminimize_energy_le p _ _)

end LocalStar.Rootless.WriteRectangle
