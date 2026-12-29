import NamedSurvival
import Rootless_Global.G510CertifiedBooleanSearch

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.SurvivalInverse
namespace CNNA.OutletFirstHit
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival
local notation "T" => CNNA.EarlyInlet.scaledTime
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "E" => (fun k => (ofQ (eps (K := Q) k) : F))

def rationalSurvival (b n : TreeN) : Q := cl104PowQ (cl104AQ b*cl104AQ b) n

theorem survival_read (b n : TreeN) : ofQ (rationalSurvival b n)=P (R b) n := by
  rw [rationalSurvival,cl104_powQ_ofQ,← native_outlet_survival_value]

def guard (b : TreeN) (q : Q) (n : TreeN) : Bool := decide (rationalSurvival b n ≤ q)

theorem guard_true_iff (b : TreeN) (q : Q) (n : TreeN) :
    guard b q n=true ↔ P (R b) n≤ofQ q := by
  rw [← survival_read]
  unfold guard
  constructor
  · intro h
    exact ofQ_le_ofQ (of_decide_eq_true h)
  · intro h
    exact decide_eq_true (TreeR.le_of_ofQ_le h)

theorem guard_false_iff (b : TreeN) (q : Q) (n : TreeN) :
    guard b q n=false ↔ ofQ q<P (R b) n := by
  rw [← survival_read]
  constructor
  · intro h
    have hn : ¬ rationalSurvival b n ≤ q := by
      intro hh
      have h' := decide_eq_true hh
      change guard b q n=true at h'
      rw [h] at h'
      exact Bool.noConfusion h'
    exact ofQ_lt_ofQ ((TOField.lt_or_le q (rationalSurvival b n)).resolve_right hn)
  · intro h
    have hn := TreeR.lt_of_ofQ_lt h
    exact decide_eq_false (TOField.not_lt_of_le · hn)

theorem guard_exists (b : TreeN) (q : Q) (hq : 𝟘<q) :
    ∃ n, guard b q n=true := by
  obtain ⟨k,hk⟩ := exists_eps_lt_rat hq
  obtain ⟨m,hm⟩ := fixed_tail_limit b k
  refine ⟨m,(guard_true_iff b q m).mpr ?_⟩
  have h := (hm m (TreeN.le_refl _)).1
  rw [zero_add] at h
  exact TreeR.le_trans h (ofQ_le_ofQ (TOField.le_of_lt hk))

def stop (b : TreeN) (q : Q) (hq : 𝟘<q) : TreeN :=
  omegaBooleanSearch_first (guard b q) (guard_exists b q hq)

theorem stop_hit (b : TreeN) (q : Q) (hq : 𝟘<q) :
    P (R b) (stop b q hq)≤ofQ q :=
  (guard_true_iff _ _ _).mp (omegaBooleanSearch_first_true _ _)

theorem stop_before (b : TreeN) (q : Q) (hq : 𝟘<q) (j : TreeN) (hj : Lt j (stop b q hq)) :
    ofQ q<P (R b) j :=
  (guard_false_iff _ _ _).mp (omegaBooleanSearch_first_minimal _ _ j hj)

theorem stop_positive (b : TreeN) (q : Q) (hq : 𝟘<q) (h1 : q<𝟙) :
    Lt o (stop b q hq) := by
  have h := stop_hit b q hq
  cases hr : stop b q hq with
  | nil =>
    rw [hr] at h
    change P (R b) o≤ofQ q at h
    rw [cl104_pow_zero] at h
    have hq' := ofQ_lt_ofQ h1
    rw [ofQ_one] at hq'
    exact False.elim (TreeR.not_lt_of_le h hq')
  | cons j n =>
    cases j
    exact TreeN.zero_lt_succ _

theorem stop_bracket (b : TreeN) (q : Q) (hq : 𝟘<q) (h1 : q<𝟙) :
    R b * ofQ q≤P (R b) (stop b q hq) ∧ P (R b) (stop b q hq)≤ofQ q := by
  refine ⟨?_,stop_hit b q hq⟩
  have h := stop_positive b q hq h1
  cases he : stop b q hq with
  | nil =>
    rw [he] at h
    exact False.elim (TreeN.lt_irrefl _ h)
  | cons d n =>
    cases d
    have hpre : Lt n (stop b q hq) := by rw [he]; exact TreeN.lt_succ_self _
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_survival_interval b).1)
      (TreeR.le_of_lt (stop_before b q hq n hpre))
    exact hh

theorem stop_overshoot (b : TreeN) (q : Q) (hq : 𝟘<q) (h1 : q<𝟙) :
    𝟘 ≤ ofQ q+ -P (R b) (stop b q hq) ∧
      ofQ q+ -P (R b) (stop b q hq)≤𝟙+ -R b := by
  have h := stop_bracket b q hq h1
  refine ⟨c109_sub_nonneg_of_le h.2,?_⟩
  have hh := TreeR.add_le_add_left (ofQ q) (TreeR.neg_le_neg h.1)
  have heq : ofQ q + -(R b*ofQ q)=ofQ q*(𝟙+ -R b) := by
    rw [left_distrib,mul_one,mul_neg,mul_comm (ofQ q) (R b)]
  rw [heq] at hh
  have hq' := ofQ_le_ofQ (TOField.le_of_lt h1)
  rw [ofQ_one] at hq'
  have hthird := TreeR.mul_le_mul_of_nonneg_left
    (c109_sub_nonneg_of_le (TreeR.le_of_lt (native_outlet_survival_interval b).2)) hq'
  rw [mul_one,mul_comm (𝟙+ -R b)] at hthird
  exact TreeR.le_trans hh hthird

def target (c : CSeq Q) (b : TreeN) : Q :=
  if 𝟘<approxAt c b ∧ approxAt c b<𝟙 then approxAt c b else eps (s o)

theorem target_interval (c : CSeq Q) (b : TreeN) :
    𝟘<target c b ∧ target c b<𝟙 := by
  unfold target
  split
  · next h => exact h
  · have h := eps_succ_lt (K := Q) o
    rw [eps_zero] at h
    exact ⟨eps_pos _,h⟩

theorem approx_converges (c : CSeq Q) :
    ConvergesTo (fun b => ofQ (approxAt c b)) (mkR c) := by
  intro k
  refine ⟨k,fun b hb => ?_⟩
  exact rclose_mono (rclose_symm (approxAt_close c b)) (eps_le_eps hb)

theorem target_converges (c : CSeq Q) (hc : 𝟘<mkR c) (h1 : mkR c<𝟙) :
    ConvergesTo (fun b => ofQ (target c b)) (mkR c) := by
  obtain ⟨m,hm⟩ := eventually_strict (omegaRealConverges_constant (𝟘:F)) (approx_converges c) hc
  obtain ⟨n,hn⟩ := eventually_strict (approx_converges c) (omegaRealConverges_constant (𝟙:F)) h1
  intro k
  refine ⟨TreeN.maxN k (TreeN.maxN m n),fun b hb => ?_⟩
  have hj := TreeN.le_of_maxN_le_right hb
  have hp : (𝟘:Q)<approxAt c b := TreeR.lt_of_ofQ_lt (by rw [ofQ_zero]; exact hm b (TreeN.le_of_maxN_le_left hj))
  have hq : approxAt c b<(𝟙:Q) := TreeR.lt_of_ofQ_lt (by rw [ofQ_one]; exact hn b (TreeN.le_of_maxN_le_right hj))
  change ofQ (target c b)≤mkR c+E k ∧ mkR c≤ofQ (target c b)+E k
  rw [target,ite_eq_left ⟨hp,hq⟩]
  exact rclose_mono (rclose_symm (approxAt_close c b))
    (eps_le_eps (TreeN.le_of_maxN_le_left hb))

def nameStop (c : CSeq Q) (b : TreeN) : TreeN :=
  stop b (target c b) (target_interval c b).1

theorem name_stop_positive (c : CSeq Q) (b : TreeN) : Lt o (nameStop c b) :=
  stop_positive _ _ _ (target_interval c b).2

theorem name_stop_before (c : CSeq Q) (b j : TreeN) (hj : Lt j (nameStop c b)) :
    ofQ (target c b)<P (R b) j :=
  stop_before _ _ _ _ hj

theorem name_stop_hit (c : CSeq Q) (b : TreeN) :
    P (R b) (nameStop c b)≤ofQ (target c b) :=
  stop_hit _ _ _

theorem name_stop_survival (c : CSeq Q) (hc : 𝟘<mkR c) (h1 : mkR c<𝟙) :
    ConvergesTo (fun b => P (R b) (nameStop c b)) (mkR c) := by
  have h := target_converges c hc h1
  intro k
  obtain ⟨m,hm⟩ := h (s k)
  obtain ⟨n,hn⟩ := emission_zero (s k)
  refine ⟨TreeN.maxN m n,fun b hb => ?_⟩
  have ht := hm b (TreeN.le_of_maxN_le_left hb)
  have he := (hn b (TreeN.le_of_maxN_le_right hb)).1
  rw [zero_add] at he
  have hov := (stop_overshoot b (target c b) (target_interval c b).1 (target_interval c b).2).2
  have hh := TreeR.add_le_add_right (P (R b) (nameStop c b)) (TreeR.le_trans hov he)
  change ofQ (target c b)+ -P (R b) (nameStop c b) + P (R b) (nameStop c b)≤_ at hh
  rw [add_assoc,neg_add_cancel,add_zero,add_comm] at hh
  have ha := TreeR.le_trans (name_stop_hit c b) ht.1
  have hb' := TreeR.le_trans ht.2 (TreeR.add_le_add_right (E (s k)) hh)
  rw [add_assoc,eps_half] at hb'
  exact ⟨TreeR.le_trans ha (TreeR.add_le_add_left _ (ofQ_le_ofQ (eps_le_eps (TreeN.le_succ k)))),hb'⟩

theorem name_stop_duration (c : CSeq Q) (hc : 𝟘<mkR c) (h1 : mkR c<𝟙) (τ : F)
    (hτ : 𝟘≤τ) (he : ExpNeg (ofQ sixteenQ*τ) (mkR c)) :
    ConvergesTo (fun b => T b (nameStop c b)) τ :=
  actual_survival_recovers_duration _ _ _ hτ he (name_stop_survival c hc h1)

end CNNA.OutletFirstHit
