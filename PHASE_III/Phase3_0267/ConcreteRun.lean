import Phase3_0267.FullLedger

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "two" => omegaRealTwo

def apparatus : FFLateralSite where
    z := TreeZ.zeroZ
    height := u
    side := by decide
    address := []
    arity := o
    out := ⟨o, by decide⟩
    inlet := ⟨u, by decide⟩
    separate := by decide

def basePoint : N := apparatus.node

def halfPower (n : TreeN) : QStar := eps (K := QStar) n

def qc : QStar := ((𝟙 : QStar)+𝟙)*halfPower (s (s u)) + -𝟙

theorem site_angle : ffRecordAngle apparatus u = ofQ (halfPower (s (s u))) := by
    change ofQ (r248CEnergy o (s o)) = _
    rw [r248C_energy_binary o,r244C_lambda_q3]
    rfl

theorem site_c : ffRecordSelfAmplitude apparatus u = ofQ qc := by
    unfold ffRecordSelfAmplitude qc
    rw [site_angle,ofQ_add,ofQ_mul,ofQ_add,ofQ_neg,ofQ_one]
    rfl

theorem site_bounds :
    let k := ffRecordSelfAmplitude apparatus u
    (-𝟙 : R) < k ∧ k < 𝟘 ∧ 𝟘 < mu apparatus u := by
    dsimp only [mu]
    rw [site_angle,site_c,← ofQ_one,← ofQ_zero,← ofQ_neg,
        ← ofQ_neg,← ofQ_add,← ofQ_mul]
    exact ⟨ofQ_lt_ofQ (by decide +kernel),ofQ_lt_ofQ (by decide +kernel),
        ofQ_lt_ofQ (by decide +kernel)⟩

def qGain : QStar :=
    let t := (𝟙 : QStar)+𝟙
    qc*qc*t+(qc*qc*qc)*(qc*qc*qc)*t

theorem site_gain : ffDRPRecordGain apparatus u = ofQ qGain ∧
    𝟘 < ffDRPRecordGain apparatus u := by
    have e : ffDRPRecordGain apparatus u = ofQ qGain := by
        unfold ffDRPRecordGain qGain
        rw [site_c]
        simp only [ofQ_add,ofQ_mul,ofQ_one]
        rfl
    refine ⟨e,?_⟩
    rw [e,← ofQ_zero]
    apply ofQ_lt_ofQ
    have hc : qc ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)
    have ht : (𝟘 : QStar) < 𝟙+𝟙 := lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)
    have hh := TOField.add_lt_add_of_lt_of_le (TOField.mul_pos (mul_self_pos hc) ht)
        (TOField.mul_nonneg (mul_self_nonneg (qc*qc*qc)) (le_of_lt ht))
    rw [add_zero] at hh
    exact hh

theorem one_run (n : TreeN) :
    let A := trace basePoint apparatus u 𝟙 (-𝟙) false
    let B := trace basePoint apparatus u 𝟙 (-𝟙) true
    let E := ffDRPRecordE basePoint apparatus u 𝟙 (-𝟙) n
    A = B ∧ E false = ofQ qGain ∧ E true = ofQ qGain ∧
      𝟘 < E false ∧ ∀ test : (TreeN → TreeN → R) → Prop,
      ¬ FFDRPExactlyOne (test A) (test B) := by
    have hf : TreeN.PathLE apparatus.arity u := TreeN.zero_le u
    have e := ff_drp_source_calibrated_register_energy basePoint apparatus rfl u hf 𝟙 (-𝟙) n
    have l : ffDRPRecordE basePoint apparatus u 𝟙 (-𝟙) n false = ffDRPRecordGain apparatus u := by
        unfold ffDRPRecordE
        rw [e.1,mul_one,mul_one]
        rfl
    have r := (nontrivial_pair basePoint apparatus rfl n).1
    exact ⟨same_trace basePoint apparatus u rfl hf 𝟙,l.trans site_gain.1,
        r.symm.trans (l.trans site_gain.1),l.symm ▸ site_gain.2,
        no_exclusive_trace basePoint apparatus u rfl hf 𝟙⟩

end LocalStar.Rootless.PortBridge
