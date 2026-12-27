import Phase3_0270.Instrument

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

open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit LocalGate

def crossing (q : C) (i e : Bool) (k : TreeN) :=
  if e then earlyInput q i k else acc i q (s k)

def balance (q : C) (i e : Bool) (k : TreeN) := crossing q i e k + -num (book i e k).1

theorem crossing_input (i e : Bool) (n : TreeN) :
    crossing ideal i e n = eval (input i e n) := by
  cases e
  · exact ideal_history i (s n)
  · change earlyInput ideal i n = eval (qadd _ _)
    rw [earlyInput,ideal_history,calibrated_deposit,eval_add,portion_eval]

theorem balance_limit {x : TreeN → C} (h : tends x ideal) (i e : Bool) (n : TreeN) :
    ConvergesTo (fun j => balance (x j) i e n) (eval (book i e n).2) := by
  have ha : ConvergesTo (fun j => crossing (x j) i e n) (crossing ideal i e n) := by
    cases e
    · exact acc_limit h i (s n)
    · exact TreeR.converges_add (acc_limit h i n) (TreeR.converges_mul
        (omegaRealConverges_constant (ofQ earlyQ)) (deposit_limit h i n))
  have hr := TreeR.converges_add ha (omegaRealConverges_constant (-num (book i e n).1))
  have hb : num (book i e n).1 + eval (book i e n).2 = crossing ideal i e n := by
    rw [crossing_input]
    exact ledger i e n
  rw [← hb,add_right_comm,add_neg_cancel,zero_add] at hr
  exact hr

theorem unit_cell {x : TreeN → C} (h : tends x ideal) (i e : Bool) (n : TreeN) :
    ∃ k, ∀ j, L k j → Spec 𝟙 (crossing (x j) i e n) (book i e n).1 (balance (x j) i e n) := by
  have hr := balance_limit h i e n
  have ht := TreeR.converges_add (omegaRealConverges_constant 𝟙) (TreeR.converges_neg hr)
  have hs := contact_interior apparatus.out i e n
  obtain ⟨a,ha⟩ := positive_eventually hr hs.1
  have hd := TreeR.add_lt_add_right (-(eval (book i e n).2)) hs.2
  rw [add_neg_cancel] at hd
  obtain ⟨b,hb⟩ := positive_eventually ht hd
  refine ⟨TreeN.maxN a b,?_⟩
  intro j hj
  have hl := ha j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj)
  have hu := TreeR.add_lt_add_right (balance (x j) i e n)
    (hb j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj))
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hu
  refine ⟨?_,TreeR.le_of_lt hl,hu⟩
  rw [balance,mul_one,add_left_comm,add_neg_cancel,add_zero]

theorem fixed_threshold (p : N) (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ j, L K j → Instrument p (launch p w j) n ∧
      ∀ k, L k (s n) → ∀ i e, Spec 𝟙 (crossing (launch p w j) i e k)
        (book i e k).1 (balance (launch p w j) i e k) := by
  let f := fun (i e : Bool) (k K : TreeN) => ∀ j, L K j →
    Spec 𝟙 (crossing (launch p w j) i e k) (book i e k).1 (balance (launch p w j) i e k)
  obtain ⟨a,ha⟩ := common_precision f
    (fun _ _ _ _ _ hl hw j hj => hw j (TreeN.le_trans hl hj))
    (fun i e k => unit_cell (launch_limit p w hw) i e k) (s n)
  obtain ⟨b,hb⟩ := long_instrument p w hw n
  exact ⟨TreeN.maxN a b,fun j hj => ⟨hb j (TreeN.le_trans (TreeN.le_maxN_right a b) hj),
    fun k hk i e => ha k hk i e j (TreeN.le_trans (TreeN.le_maxN_left a b) hj)⟩⟩

theorem total_input (q : C) (n : TreeN) :
    acc false q n + acc true q n = num n * capacity q := by
  induction n with
  | nil =>
    change (𝟘 : F)+𝟘 = 𝟘 * capacity q
    rw [zero_mul,zero_add]
  | cons d n ih =>
    cases d
    change acc false q n + deposit false (turn q n) +
      (acc true q n + deposit true (turn q n)) = num (s n)*capacity q
    rw [add_add_add_comm,ih,sum_deposit,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,
      right_distrib,one_mul]

theorem mismatch (q : C) (T : F) (n a b : TreeN) (r t : F)
    (ha : Spec T (acc false q (s n)) a r) (hb : Spec T (acc true q (s n)) b t)
    (hc : a+b = n) :
    num (s n)*(capacity q + -T) = r+t+ -T ∧
    num (s n)*(capacity q + -T) < T ∧ num (s n)*(T + -capacity q) ≤ T := by
  have h := total_input q (s n)
  rw [← ha.1,← hb.1,add_add_add_comm,← right_distrib,← TreeR.natR_add,hc] at h
  have he : num (s n)*(capacity q + -T) = r+t+ -T := by
    rw [left_distrib,← h,mul_neg,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,
      right_distrib (num n) 𝟙 T,one_mul,neg_add,← add_assoc,add_right_comm (num n*T),
      add_neg_cancel,zero_add]
  have hl := TreeR.add_le_add ha.2.1 hb.2.1
  rw [zero_add] at hl
  have hu := TreeR.lt_trans (TreeR.add_lt_add_right t ha.2.2)
    (show T+t < T+T from by rw [add_comm T t]; exact TreeR.add_lt_add_right T hb.2.2)
  have hh := TreeR.add_lt_add_right (-T) hu
  rw [add_assoc T T,add_neg_cancel,add_zero] at hh
  have hv := TreeR.add_le_add_right (-(r+t)) hl
  rw [zero_add,add_neg_cancel] at hv
  have hz : num (s n)*(T + -capacity q) = -(num (s n)*(capacity q + -T)) := by
    rw [← mul_neg,neg_add,neg_neg,add_comm T]
  rw [hz,he,neg_add,neg_neg]
  have hm := TreeR.add_le_add_right T hv
  rw [zero_add] at hm
  exact ⟨rfl,hh,hm⟩

private theorem fixed_slope (T x : F) (h : ∀ n : TreeN, num (s n)*x ≤ T) : x ≤ 𝟘 := by
  apply TreeR.le_of_not_lt
  intro hp
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart x 𝟘)
  obtain ⟨n,hn⟩ := TreeR.archimedean (d*T)
  have hs := TreeR.mul_lt_mul_of_pos_left hp hn
  rw [← mul_assoc,hd,one_mul,mul_comm x] at hs
  have hj := TreeR.add_le_add_left (num n*x) (TreeR.le_of_lt hp)
  rw [add_zero] at hj
  have hh := h n
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul] at hh
  exact TreeR.not_lt_of_le (TreeR.le_trans hj hh) hs

theorem necessary_scale (q : C) (T : F)
    (h : ∀ n : TreeN, ∃ a b r t, Spec T (acc false q (s n)) a r ∧
      Spec T (acc true q (s n)) b t ∧ a+b=n) : T = capacity q := by
  have hz (n : TreeN) : num (s n)*(capacity q + -T) ≤ T ∧ num (s n)*(T + -capacity q) ≤ T := by
    obtain ⟨a,b,r,t,ha,hb,hc⟩ := h n
    have hh := mismatch q T n a b r t ha hb hc
    exact ⟨TreeR.le_of_lt hh.2.1,hh.2.2⟩
  have ha := TreeR.add_le_add_right T (fixed_slope T _ (fun n => (hz n).1))
  have hb := TreeR.add_le_add_right (capacity q) (fixed_slope T _ (fun n => (hz n).2))
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at ha hb
  exact TreeR.le_antisymm hb ha

end CNNA.PaperEPrototype
