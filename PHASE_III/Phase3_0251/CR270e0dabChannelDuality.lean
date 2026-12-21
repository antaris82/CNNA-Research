import Phase3_0251.CR270e0dabChannelIdentification

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.ClosedReturn
namespace CNNA.MaxwellChannel

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "Y" => ffLateralOut p h
local notation "W" => ffLateralIn p h
local notation "T" => round p c b

local notation "R" => outgoing p c
local notation "I" => incoming p c
local notation "E" => electric p c
local notation "M" => magnetic p c
local notation "A" => linearRead p c

def preservesShifts (x y u v : F) : Prop :=
    ∀ (z : V p) (j : TreeN),
    A x y (T z) (s j) = A x y z j ∧ A u v (T z) j = A u v z (s j)

theorem shift_maps (x y u v : F) :
    preservesShifts p c b x y u v ↔ y = 𝟘 ∧ u = 𝟘 := by
    constructor
    · intro hc
      have hw := (hc (W o) o).1
      have hy := (hc (Y (s o)) (s o)).2
      unfold linearRead at hw hy
      rw [shift_in,shift_out] at hw hy
      unfold outgoing incoming at hw hy
      have hn : s (s o) ≠ o := TreeN.succ_ne_zero _
      have hn' : s (s (s o)) ≠ s o := fun he => hn (TreeN.succ_injective he)
      simp only [cl104_gVW,cl104_gWWne p h _ _ hn,cl104_gWW,mul_zero,
          mul_one,zero_add] at hw
      simp only [cl104_gWV,cl104_gVVne p h _ _ hn',cl104_gVV,mul_zero,
          mul_one,add_zero] at hy
      exact ⟨hw.symm,hy⟩
    · rintro ⟨rfl,rfl⟩ z j
      unfold linearRead
      rw [zero_mul,zero_mul,zero_mul,zero_mul,shift_out,shift_in]
      exact ⟨rfl,rfl⟩

def squareMinusId (x y u v : F) : Prop :=
    ∀ r l : F,
    x*(x*r+y*l)+y*(u*r+v*l) = -r ∧ u*(x*r+y*l)+v*(u*r+v*l) = -l

theorem no_local_duality (x y u v : F) (hp : preservesShifts p c b x y u v) :
    ¬ squareMinusId x y u v := by
    intro hs
    have hh := (hs 𝟙 𝟘).1
    rw [((shift_maps p c b x y u v).mp hp).1,mul_one,zero_mul,add_zero,zero_mul,add_zero] at hh
    have he := TreeR.add_le_add_right (𝟙 : F) (omegaReal_square_nonneg x)
    rw [zero_add,hh,add_comm,add_neg_cancel] at he
    exact TreeR.not_lt_of_le he TreeR.zero_lt_one

theorem old_not_travelling :
    ¬ ∀ (z : V p) (j : TreeN),
    PersistentRecordFeedback.tailRead p c (s j) (T z) =
        PersistentRecordFeedback.tailRead p c j z := by
    intro ht
    have hh := ht (ffLateralOut p g (s (s o))) o
    rw [PersistentRecordFeedback.tail_read] at hh
    unfold PersistentRecordFeedback.tailRead at hh
    have hn : s (s (s o)) ≠ s (s o) := fun he =>
        TreeN.succ_ne_zero o (TreeN.succ_injective (TreeN.succ_injective he))
    rw [cl104_gVVne p g _ _ hn,cl104_gVV] at hh
    exact TreeR.zero_ne_one hh

structure PairSample where
    ry : F
    rz : F
    ly : F
    lz : F

def sample (z w : V p) (j : TreeN) : PairSample := ⟨R z j,R w j,I z j,I w j⟩
def turn (a : PairSample) : PairSample := ⟨-a.rz,a.ry,a.lz,-a.ly⟩
def fieldE (a : PairSample) := (a.ry+a.ly,a.rz+a.lz)
def fieldB (a : PairSample) := (-(a.rz+ -a.lz),a.ry+ -a.ly)

theorem turn_fields (a : PairSample) :
    fieldE (turn a) = fieldB a ∧ fieldB (turn a) = (-(fieldE a).1,-(fieldE a).2) := by
    unfold fieldE fieldB turn
    dsimp only
    rw [neg_add,neg_neg,neg_neg,neg_add,neg_add]
    exact ⟨rfl,rfl⟩

theorem turn_twice (a : PairSample) :
    turn (turn a) = ⟨-a.ry,-a.rz,-a.ly,-a.lz⟩ := rfl

theorem turn_transport (z w : V p) (j : TreeN) :
    let a := fun i => turn (sample p c z w i)
    let d := fun i => turn (sample p c (T z) (T w) i)
    (d (s j)).ry = (a j).ry ∧ (d (s j)).rz = (a j).rz ∧
    (d j).ly = (a (s j)).ly ∧ (d j).lz = (a (s j)).lz := by
    dsimp only [turn,sample]
    rw [shift_out,shift_out,shift_in,shift_in]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem clean_null (z w : V p) (hz : ClosedReturn.clean p c z)
    (hw : ClosedReturn.clean p c w) (j : TreeN) :
    let a := sample p c z w j
    let e := fieldE a
    let m := fieldB a
    e.1*m.1 + e.2*m.2 = 𝟘 ∧ e.1*e.1 + e.2*e.2 = m.1*m.1 + m.2*m.2 ∧
    e.1*m.2 + -(e.2*m.1) = e.1*e.1 + e.2*e.2 := by
    have hl : I z j = 𝟘 := hz.2 j
    have hr : I w j = 𝟘 := hw.2 j
    dsimp only [sample,fieldE,fieldB]
    rw [hl,hr,neg_zero,add_zero,add_zero,mul_neg,mul_comm (R w j) (R z j),
        add_comm (-(R z j*R w j)),add_neg_cancel,neg_mul_neg,mul_neg,neg_neg,
        add_comm (R w j*R w j)]
    exact ⟨rfl,rfl,rfl⟩

end CNNA.MaxwellChannel
