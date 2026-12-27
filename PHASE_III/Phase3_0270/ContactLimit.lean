import Phase3_0270.Prototype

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

open CNNA.PaperFOutletLimit LocalGate

def earlyInput (q : C) (i : Bool) (k : TreeN) :=
  acc i q k + ofQ earlyQ * deposit i (turn q k)

def Mid (q : C) (i : Bool) (k : TreeN) : Prop :=
  ∃ r, Spec (capacity q) (earlyInput q i k) (book i true k).1 r

def midRest (q : C) (i : Bool) (k : TreeN) :=
  earlyInput q i k + -(num (book i true k).1*capacity q)

theorem ideal_mid (i : Bool) (k : TreeN) :
    midRest ideal i k = eval (book i true k).2 := by
  have hh : num (book i true k).1 + eval (book i true k).2 = earlyInput ideal i k := by
    rw [earlyInput,ideal_history,calibrated_deposit,← portion_eval,← eval_add]
    exact ledger i true k
  rw [midRest,ideal_unit,mul_one,← hh,add_right_comm,add_neg_cancel,zero_add]

theorem mid_limit {x : TreeN → C} (h : tends x ideal) (i : Bool) (n : TreeN) :
    ConvergesTo (fun j => midRest (x j) i n) (midRest ideal i n) :=
  TreeR.converges_add (TreeR.converges_add (acc_limit h i n)
    (TreeR.converges_mul (omegaRealConverges_constant (ofQ earlyQ)) (deposit_limit h i n)))
    (TreeR.converges_neg (TreeR.converges_mul
      (omegaRealConverges_constant (num (book i true n).1)) (cap_limit h)))

theorem mid_cell {x : TreeN → C} (h : tends x ideal) (i : Bool) (n : TreeN) :
    ∃ k, ∀ j, L k j → Mid (x j) i n := by
  have hr := mid_limit h i n
  have ht := TreeR.converges_add (cap_limit h) (TreeR.converges_neg hr)
  have hs := contact_interior apparatus.out i true n
  rw [← ideal_mid] at hs
  obtain ⟨a,ha⟩ := positive_eventually hr hs.1
  have hd := TreeR.add_lt_add_right (-(midRest ideal i n)) hs.2
  rw [add_neg_cancel,← ideal_unit] at hd
  obtain ⟨b,hb⟩ := positive_eventually ht hd
  refine ⟨TreeN.maxN a b,?_⟩
  intro j hj
  have hl := ha j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj)
  have hu := TreeR.add_lt_add_right (midRest (x j) i n)
    (hb j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj))
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hu
  refine ⟨midRest (x j) i n,?_,TreeR.le_of_lt hl,hu⟩
  rw [midRest,add_left_comm,add_neg_cancel,add_zero]

theorem all_contacts_stable (p : N) (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ j, L K j → Trace p (launch p w j) n ∧
      ∀ k, L k (s n) → ∀ i, Mid (launch p w j) i k := by
  let f := fun (i _ : Bool) (k K : TreeN) => ∀ j, L K j → Mid (launch p w j) i k
  obtain ⟨a,ha⟩ := common_precision f
    (fun _ _ _ _ _ hl hw j hj => hw j (TreeN.le_trans hl hj))
    (fun i _ k => mid_cell (launch_limit p w hw) i k) (s n)
  obtain ⟨b,hb⟩ := prototype p w hw n
  exact ⟨TreeN.maxN a b,fun j hj => ⟨hb j (TreeN.le_trans (TreeN.le_maxN_right a b) hj),
    fun k hk i => ha k hk i false j (TreeN.le_trans (TreeN.le_maxN_left a b) hj)⟩⟩

theorem credit_read (p : N) (q : C) (i : Bool) (k : TreeN) (hp : 𝟘 < capacity q)
    (hs : Stable q i k) (r : F) :
    r = credit q i k ↔
      ∃ l h, Small l h ∧ Fits (capacity q) (offsetRead p q i k) l h ∧
        r = offsetRead p q i k + num l * capacity q + -(num h * capacity q) := by
  obtain ⟨_,t,_,ht,_⟩ := parity_step k
  have hh := split_meter p i q k t ht
  constructor
  · intro he
    obtain ⟨l,h,ha,hb⟩ := small_cut p i q k hp hs
    exact ⟨l,h,ha,hb,he.trans (local_balance hp hs hh hb).2⟩
  · rintro ⟨l,h,_,hb,he⟩
    exact he.trans (local_balance hp hs hh hb).2.symm

end CNNA.PaperEPrototype
