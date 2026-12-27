import Phase3_0270.Drift

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


local notation "C" => r173RotationCoord

def Paid (q : C) (i : Bool) (n m : TreeN) (r : F) : Prop :=
  num m*capacity q + r = acc i q n ∧ 𝟘 ≤ r

private theorem cap {q : C} {i : Bool} {n m : TreeN} {r : F}
    (hp : 𝟘<capacity q) (h : Stable q i n) (g : Paid q i n m r) :
    L m (pick i n) := by
  apply TreeN.le_of_not_lt
  intro hl
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp)
    (cast_le (TreeN.succ_le_of_lt hl))
  rw [mul_comm,mul_comm (capacity q)] at hh
  have hg := TreeR.add_le_add_left (num m*capacity q) g.2
  rw [g.1,add_zero] at hg
  exact TreeR.not_lt_of_le (TreeR.le_trans hh hg) (of_spec h).2

private theorem total {q : C} {k a b : TreeN} {x y : F}
    (ha : Paid q false (s k) a x) (hb : Paid q true (s k) b y) :
    num (a+b)*capacity q+(x+y) = num (s k)*capacity q := by
  rw [TreeR.natR_add,right_distrib,add_add_add_comm,ha.1,hb.1,total_input]

private theorem sum_picks (k : TreeN) : pick false (s k)+pick true (s k)=k := by
  rw [pick_run,pick_run]
  exact total_after_zero apparatus.out k

theorem pooled {q : C} {k a b : TreeN} {x y : F}
    (hp : 𝟘<capacity q) (hs : ∀ i, Stable q i (s k))
    (ha : Paid q false (s k) a x) (hb : Paid q true (s k) b y) :
    x+y < capacity q+capacity q ↔
      a=pick false (s k) ∧ b=pick true (s k) ∧ x+y=capacity q := by
  have he := total ha hb
  have hl := cap hp (hs false) ha
  have hr := cap hp (hs true) hb
  constructor
  · intro hm
    have hh : L k (a+b) := by
      apply TreeN.le_of_not_lt
      intro hk
      have hv := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp)
        (cast_le (show L (s (s (a+b))) (s k) from TreeN.PathLE.succ_le _ _ (TreeN.succ_le_of_lt hk)))
      rw [mul_comm,mul_comm (capacity q),← he,successor,successor,
        right_distrib,one_mul,right_distrib,one_mul,add_assoc] at hv
      have hn := TreeR.add_lt_add_right (num (a+b)*capacity q) hm
      rw [add_comm,add_comm (capacity q+capacity q)] at hn
      exact TreeR.not_lt_of_le hv hn
    have hea : a=pick false (s k) := by
      apply TreeN.le_antisymm hl
      apply TreeN.le_of_not_lt
      intro hc
      have hu := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_right b hc)
        (TreeN.add_le_add_left _ hr)
      rw [sum_picks] at hu
      exact TreeN.not_lt_of_le hh hu
    have heb : b=pick true (s k) := by
      apply TreeN.le_antisymm hr
      rw [← sum_picks k,hea] at hh
      exact TreeN.le_of_add_le_add_left hh
    rw [hea,heb,sum_picks,successor,right_distrib,one_mul] at he
    exact ⟨hea,heb,add_left_cancel he⟩
  · intro h
    rw [h.2.2]
    have hh := TreeR.add_lt_add_right (capacity q) hp
    rwa [zero_add] at hh

def Forced (q : C) (k : TreeN) : Prop :=
  ∀ a b x y, Paid q false (s k) a x → Paid q true (s k) b y →
    (x+y < capacity q+capacity q ↔
      a=pick false (s k) ∧ b=pick true (s k) ∧ x+y=capacity q)

theorem finite_forced (p : OmegaNode o) (w : TreeN → TreeN) (hw : LongWindow w)
    (n : TreeN) : ∃ K, ∀ j, L K j →
      ∀ k, L k n → Forced (launch p w j) k := by
  obtain ⟨K,hK⟩ := long_instrument p w hw n
  refine ⟨K,fun j hj k hk a b x y ha hb => ?_⟩
  have tr := (hK j hj).1
  exact pooled tr.1 (fun i => ((tr.2.2 k hk).2 i).2.1) ha hb

theorem ideal_forced (k : TreeN) : Forced ideal k := by
  have ht (i : Bool) : Stable ideal i (s k) := by
    rw [Stable,credit,ideal_unit,mul_one,ideal_history]
    have h := IntrinsicCounter.calibrated i (s k)
    rw [← h.1,add_right_comm,add_neg_cancel,zero_add]
    unfold Spec
    rw [mul_one]
    exact ⟨rfl,h.2⟩
  exact fun _ _ _ _ => pooled (by rw [ideal_unit]; exact TreeR.zero_lt_one) ht

end CNNA.PaperECalibration
