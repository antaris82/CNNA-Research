import Twin
import Phase3_0189.GenesisDRPExclusiveRecord
import Phase3_0269.RealProtectedDecision
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.RecordCheck
open CNNA.Lab CNNA.Cascade CNNA.Contact CNNA.Propagation CNNA.Twin
open CNNA.AutoPhase (site)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "i" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
variable (p : N)

/-! ## The exterior -/

/-- The update reads only three regions. Two states that agree there have the same successor. -/
theorem blind (w z : H p) (a : P p feed w = P p feed z) (b : P p wide w = P p wide z)
    (c : P p region w = P p region z) : Twin.step p w = Twin.step p z := by
  unfold Twin.step
  rw [a,b,c]

theorem stepZero : Twin.step p (Z p) = Z p := by
  have e : joint p [𝟘] 𝟘 𝟘 [] [] = Z p := by
    simp only [joint,localState,Wave.train,ffDRPTrain,ffDRPBank,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_add_zero]
  have f := law p 𝟘 [] 𝟘 𝟘 [] []
  rw [e] at f
  rw [f]
  simp only [joint,localState,Wave.train,ffDRPTrain,ffDRPBank,ffDRPNext,ffDRPEmit,zero_mul,
    add_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

/-- An excitation outside the three regions neither acts on them nor survives one update. -/
theorem exterior (w e : H p) (a : P p feed e = Z p) (b : P p wide e = Z p)
    (c : P p region e = Z p) :
    Twin.step p (A p w e) = Twin.step p w ∧ Twin.step p e = Z p := by
  constructor
  · apply blind <;> rw [omegaHaarCompletion_reminimize_add]
    · rw [a,omegaHaarCompletion_add_zero]
    · rw [b,omegaHaarCompletion_add_zero]
    · rw [c,omegaHaarCompletion_add_zero]
  · rw [← stepZero p]
    apply blind
    · rw [a,omegaHaarCompletion_reminimize_zero]
    · rw [b,omegaHaarCompletion_reminimize_zero]
    · rw [c,omegaHaarCompletion_reminimize_zero]

/-- A mode inside the laboratory for which this happens: unit energy before, none after. -/
theorem lostMode :
    let e := ffLateralOut p rail o
    P p lab e = e ∧ E p e = 𝟙 ∧ Twin.step p e = Z p ∧ E p (Twin.step p e) = 𝟘 := by
  dsimp only
  have h : P p drain (ffLateralOut p rail o) = ffLateralOut p rail o :=
    ff_buffer_read_same p rail.node rail.arity rail.out o
  have l := inside p drain covers.2.2.1 (ffLateralOut p rail o)
  rw [h] at l
  have f := zeroAcross p feed drain _ h split
  have a : P p wide (ffLateralOut p rail o) = Z p := by
    apply zeroAcross p wide drain _ h
    apply r188SeparatedCones_disjoint
    exact omega_distinct_child_cones o site.node _ _ (by decide)
  have b : P p region (ffLateralOut p rail o) = Z p := by
    apply zeroAcross p region drain _ h
    apply r188SeparatedCones_disjoint
    exact omega_distinct_child_cones o site.node _ _ (by decide)
  have k := (exterior p (Z p) _ f a b).2
  refine ⟨l,?_,k,?_⟩
  · rw [← omegaHaarCompletion_pair_self]
    exact (ff_buffer_arm_gram p rail.node rail.arity rail.out).1 o
  · rw [k,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]

/-! ## A fixed environment does not make an additive law exclusive -/

theorem double (x : R) (h : x + x = 𝟘) : x = 𝟘 := by
  have e := (recovers x x).1
  have f : half*(x+x) + half*(x + -x) = x := e
  rw [h,mul_zero,add_neg_cancel,mul_zero,add_zero] at f
  exact f.symm

theorem doubleVec (x : H p) (h : A p x x = Z p) : x = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  have k := congrArg (fun y => omegaHaarCompletion_pair p z y) h
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_zero_right] at k
  rw [double _ k,omegaHaarCompletion_pair_zero_right]

/-- Same environment `e`, three sources with w + v = u + u. If u gives only the left record and v only
the right one, then w gives both. -/
theorem environment (T : H p → H p) (hT : ∀ x y, T (A p x y) = A p (T x) (T y))
    (a b : OmegaHaarAnchorIndex) (e u v w : H p) (line : A p w v = A p u u)
    (hu : P p a (T (A p e u)) ≠ Z p ∧ P p b (T (A p e u)) = Z p)
    (hv : P p a (T (A p e v)) = Z p ∧ P p b (T (A p e v)) ≠ Z p) :
    P p a (T (A p e w)) ≠ Z p ∧ P p b (T (A p e w)) ≠ Z p := by
  have k : A p (A p e w) (A p e v) = A p (A p e u) (A p e u) := by
    have sw (x y : H p) : A p (A p e x) (A p e y) = A p (A p e e) (A p x y) := by
      rw [omegaHaarCompletion_add_assoc,← omegaHaarCompletion_add_assoc p x e y,
        omegaHaarCompletion_add_comm p x e,omegaHaarCompletion_add_assoc p e x y,
        ← omegaHaarCompletion_add_assoc]
    rw [sw,sw,line]
  have q (c : OmegaHaarAnchorIndex) :
      A p (P p c (T (A p e w))) (P p c (T (A p e v))) =
      A p (P p c (T (A p e u))) (P p c (T (A p e u))) := by
    rw [← omegaHaarCompletion_reminimize_add,← omegaHaarCompletion_reminimize_add,← hT,← hT,k]
  have l := q a
  have r := q b
  rw [hv.1,omegaHaarCompletion_add_zero] at l
  rw [hu.2,omegaHaarCompletion_add_zero] at r
  constructor
  · intro z
    rw [z] at l
    exact hu.1 (doubleVec p _ l.symm)
  · intro z
    rw [z,omegaHaarCompletion_zero_add] at r
    exact hv.2 r

/-- The protected round used before is additive on all of Ω, so the statement applies to it. -/
theorem roundAdditive (n : Nat) (x y : H p) :
    Relative.orbit p n (A p x y) = A p (Relative.orbit p n x) (Relative.orbit p n y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have e : Relative.move p (A p x y) = A p (Relative.move p x) (Relative.move p y) :=
      ff_drp_protected_round_add p site _ x y
    rw [Relative.orbit,Relative.orbit,Relative.orbit,e,ih]

/-! ## A majority of the energy is final -/

theorem more (l bs : List R) : ffDRPSquareSum bs ≤ ffDRPSquareSum (l++bs) := by
  induction l with
  | nil => exact TreeR.le_refl _
  | cons a l ih =>
    have h := TreeR.add_le_add (omegaReal_square_nonneg a) ih
    rw [zero_add] at h
    exact h

/-- Once one register holds more than half of the total energy it does so at every later time. -/
theorem majority (t : Nat) (xs : List R) (m n : R) (bs ds : List R) :
    let w := joint p xs m n bs ds
    let y := Twin.run p t w
    E p y = E p w ∧
    (E p w < E p (P p vis w) + E p (P p vis w) → E p y < E p (P p vis y) + E p (P p vis y)) ∧
    (E p w < E p (P p portR w) + E p (P p portR w) →
      E p y < E p (P p portR y) + E p (P p portR y)) := by
  obtain ⟨h,us,a,b,l,r,k,_,_⟩ := history p t xs m n bs ds
  dsimp only
  refine ⟨h,?_,?_⟩
  · rw [h,k,(recordEnergy p xs m n bs ds).1,(recordEnergy p us a b _ _).1]
    exact fun q => TreeR.lt_of_lt_of_le q (TreeR.add_le_add (more l bs) (more l bs))
  · rw [h,k,(recordEnergy p xs m n bs ds).2,(recordEnergy p us a b _ _).2]
    exact fun q => TreeR.lt_of_lt_of_le q (TreeR.add_le_add (more r ds) (more r ds))
end CNNA.RecordCheck
