import Phase3_0270.Preload
import Phase3_0270.RunningMeter
import Phase3_0267.FiniteLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_pair
local notation "I" => omegaHaarCompletion_responseIterate
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

open LocalGate CNNA.IntrinsicCounter
def credit (q : C) (i : Bool) (k : TreeN) := acc i q k + -(num (pick i k)*capacity q)

def Stable (q : C) (i : Bool) (k : TreeN) : Prop :=
  Spec (capacity q) (acc i q k) (pick i k) (credit q i k)

theorem identity (q : C) (i : Bool) (k : TreeN) :
    num (pick i k)*capacity q + credit q i k = acc i q k := by
  rw [credit,add_left_comm,add_neg_cancel,add_zero]

theorem ideal_credit (i : Bool) (k : TreeN) :
    credit ideal i (s k) = eval (book i false k).2 := by
  have hh : num (pick i (s k)) + eval (book i false k).2 = acc i ideal (s k) := by
    rw [ideal_history,pick_run]
    exact ledger i false k
  rw [credit,ideal_unit,mul_one,← hh,add_right_comm,add_neg_cancel,zero_add]

theorem positive_eventually {x : TreeN → F} {a : F} (h : ConvergesTo x a) (ha : 𝟘 < a) :
    ∃ k, ∀ j, L k j → 𝟘 < x j := by
  obtain ⟨q,hq,hx⟩ := TreeR.exists_rat_between ha
  rw [← ofQ_zero] at hq
  obtain ⟨m,hm⟩ := TOField.exists_eps_lt (TreeR.lt_of_ofQ_lt hq)
  obtain ⟨k,hk⟩ := h m
  refine ⟨k,?_⟩
  intro j hj
  have hl := TreeR.lt_of_lt_of_le (TreeR.lt_trans (ofQ_lt_ofQ hm) hx) (hk j hj).2
  have hu := TreeR.add_lt_add_right (-(ofQ (eps m))) hl
  rwa [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at hu

theorem credit_limit {x : TreeN → C} (h : tends x ideal) (i : Bool) (n : TreeN) :
    ConvergesTo (fun j => credit (x j) i n) (credit ideal i n) :=
  TreeR.converges_add (acc_limit h i n) (TreeR.converges_neg
    (TreeR.converges_mul (omegaRealConverges_constant (num (pick i n))) (cap_limit h)))

theorem stable_cell {x : TreeN → C} (h : tends x ideal) (i : Bool) (n : TreeN) :
    ∃ k, ∀ j, L k j → Stable (x j) i (s n) ∧ 𝟘 < credit (x j) i (s n) := by
  have hr := credit_limit h i (s n)
  have ht := TreeR.converges_add (cap_limit h) (TreeR.converges_neg hr)
  have hs := contact_interior apparatus.out i false n
  rw [← ideal_credit] at hs
  obtain ⟨a,ha⟩ := positive_eventually hr hs.1
  have hd := TreeR.add_lt_add_right (-(credit ideal i (s n))) hs.2
  rw [add_neg_cancel,← ideal_unit] at hd
  obtain ⟨b,hb⟩ := positive_eventually ht hd
  refine ⟨TreeN.maxN a b,?_⟩
  intro j hj
  have hl := ha j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj)
  have hu := TreeR.add_lt_add_right (credit (x j) i (s n))
    (hb j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj))
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hu
  exact ⟨⟨identity _ _ _,TreeR.le_of_lt hl,hu⟩,hl⟩

theorem blank (q : C) (i : Bool) (hp : 𝟘 < capacity q) : Stable q i o := by
  refine ⟨identity _ _ _,?_⟩
  have hh : credit q i o = 𝟘 := by
    rw [credit,(no_initial_offset i).1,show num o = 𝟘 from rfl,zero_mul,neg_zero,add_zero]
    rfl
  rw [hh]
  exact ⟨TreeR.le_refl _,hp⟩

def Reliable (q : C) (n : TreeN) : Prop :=
  𝟘 < capacity q ∧ ∀ k, L k n → ∀ i, Stable q i (s k) ∧ 𝟘 < credit q i (s k)

theorem reliable_limit {x : TreeN → C} (h : tends x ideal) (n : TreeN) :
    ∃ K, ∀ j, L K j → Reliable (x j) n := by
  let f := fun (i _ : Bool) (k K : TreeN) => ∀ j, L K j →
    Stable (x j) i (s k) ∧ 𝟘 < credit (x j) i (s k)
  obtain ⟨K,hK⟩ := common_precision f
    (fun _ _ _ _ _ hl hw j hj => hw j (TreeN.le_trans hl hj))
    (fun i _ k => stable_cell h i k) n
  refine ⟨K,?_⟩
  intro j hj
  have hh := hK o (TreeN.zero_le n) false false j hj
  exact ⟨TreeR.lt_trans hh.2 hh.1.2.2,fun k hk i => hK k hk i false j hj⟩

end CNNA.PaperEPrototype
