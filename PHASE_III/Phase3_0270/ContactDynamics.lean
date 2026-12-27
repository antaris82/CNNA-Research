import Phase3_0270.SeedBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
open CNNA.PaperEPrototype CNNA.IntrinsicCounter
namespace CNNA.PaperEContact

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)
local notation "three" => (s TreeN.two)

local notation "G" => ffDRPRecordGain apparatus u
local notation "row" => ffDRPRecordCoordinates

private theorem shifted_total (x : Bool → TreeN → F) (z : Bool → F) (i : Bool)
    (n : TreeN) :
    tally (ffDRPRecordPush z x i) (s n) = tally (x i) n + square (z i) := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change tally (ffDRPRecordPush z x i) (s n) + square (x i n) =
      tally (x i) n + square (x i n) + square (z i)
    rw [ih,add_right_comm]

theorem protected_total (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (x : V p) (i : Bool) (n : TreeN) :
    tally (row p g (ffDRPProtectedRound p g f x) i) (s n) =
      tally (row p g x i) n + square (ffDRPSourceCoordinate p g x i) := by
  rw [ff_drp_exact_regional_update p g hg,shifted_total]

theorem no_register_debit (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (x : V p) (i : Bool) (n count : TreeN) (price : F)
    (hp : 𝟘 < price)
    (h : num count * price + omegaRealTwo * tally (row p g (ffDRPProtectedRound p g f x) i) (s n) =
      omegaRealTwo * tally (row p g x i) n + omegaRealTwo * square (ffDRPSourceCoordinate p g x i)) :
    count = o := by
  rw [protected_total p g hg,left_distrib] at h
  have he : num count * price = 𝟘 := add_right_cancel (h.trans (zero_add _).symm)
  rw [mul_comm] at he
  exact TreeR.natR_injective (K := QStar)
    (TreeR.mul_left_cancel_of_apart (Or.inr hp) (he.trans (mul_zero price).symm))

def energy (p : N) (q : C) (i early : Bool) (k : TreeN) :=
  let v := recover p (journey p q k)
  let stream := fresh p apparatus u v.1 (-v.2) i
  omegaRealTwo * square (stream (if early then TreeN.two else three))

def part (q : C) (i early : Bool) (k : TreeN) :=
  ofQ (if early then earlyQ else lateQ) * deposit i (turn q k)

theorem binding (p : N) (q : C) (i early : Bool) (k : TreeN) :
    energy p q i early k = (G+G)*part q i early k := by
  obtain ⟨hl,hr⟩ := write_split p (turn q k).1 (-(turn q k).2) i
  unfold energy part
  rw [read_journey]
  rw [hardware p q k o i,mul_left_comm (ofQ earlyQ)] at hl
  rw [hardware p q k o i,mul_left_comm (ofQ lateQ)] at hr
  cases early
  · exact hr
  · exact hl

theorem sum (q : C) (i : Bool) (k : TreeN) :
    part q i true k + part q i false k = deposit i (turn q k) := by
  change ofQ earlyQ * _ + ofQ lateQ * _ = _
  rw [← right_distrib,← ofQ_add,splitQ,ofQ_one,one_mul]

theorem part_nonnegative (q : C) (i e : Bool) (k : TreeN) :
    𝟘 ≤ part q i e k := by
  apply r84C_mul_nonneg _ (bounds i q k).1
  rw [← ofQ_zero]
  apply ofQ_le_ofQ
  cases e
  · exact TOField.le_of_lt splitQ_pos.2
  · exact TOField.le_of_lt splitQ_pos.1

def Ledger (p : N) (q : C) (i : Bool) (k a : TreeN) (r : F) : Prop :=
  (G+G)*(num a * capacity q + r) = (G+G)*acc i q k + energy p q i true k ∧
  (G+G)*(num (pick i (s k)) * capacity q + credit q i (s k)) =
    (G+G)*(num a * capacity q + r) + energy p q i false k ∧
  𝟘 ≤ r ∧ r < capacity q + capacity q ∧
  (a = pick i k ∨ a = pick i k + u) ∧ (pick i (s k) = a ∨ pick i (s k) = a + u)

def holding (q : C) (i : Bool) (k : TreeN) := credit q i k + part q i true k

theorem whole (q : C) (i : Bool) (k : TreeN) :
    acc i q (s k) = earlyInput q i k + part q i false k := by
  change acc i q k + deposit i (turn q k) =
    acc i q k + part q i true k + part q i false k
  rw [add_assoc,sum]

private theorem arm_le (q : C) (i e : Bool) (k : TreeN) : part q i e k ≤ capacity q := by
  apply TreeR.le_trans _ (bounds i q k).2
  rw [← sum q i k]
  cases e
  · have hh := TreeR.add_le_add_right (part q i false k) (part_nonnegative q i true k)
    rwa [zero_add] at hh
  · have hh := TreeR.add_le_add_left (part q i true k) (part_nonnegative q i false k)
    rwa [add_zero] at hh

theorem solvent (p : N) (q : C) (i : Bool) (k a : TreeN) (r : F)
    (hm : num a*capacity q + r = earlyInput q i k)
    (hb : 𝟘 ≤ r ∧ r < capacity q + capacity q)
    (h₁ : a = pick i k ∨ a = pick i k+u)
    (h₂ : pick i (s k) = a ∨ pick i (s k) = a+u) :
    Ledger p q i k a r := by
  refine ⟨?_,?_,hb.1,hb.2,h₁,h₂⟩
  · rw [binding,hm,earlyInput,left_distrib]
    rfl
  · rw [binding,identity,hm,whole,left_distrib]

theorem delayed (p : N) (q : C) (i : Bool) (k : TreeN)
    (hp : 𝟘 < capacity q) (ha : Stable q i k) (hb : Stable q i (s k)) :
    Ledger p q i k (pick i k) (holding q i k) := by
  apply solvent
  · rw [holding,← add_assoc,identity]
    rfl
  · have hl := TreeR.add_le_add ha.2.1 (part_nonnegative q i true k)
    rw [zero_add] at hl
    exact ⟨hl,TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right _ ha.2.2)
      (TreeR.add_le_add_left _ (arm_le q i true k))⟩
  · exact Or.inl rfl
  · exact LocalGate.increments hp rfl (bounds i q k) ha hb

theorem immediate (p : N) (q : C) (i : Bool) (k : TreeN)
    (hp : 𝟘 < capacity q) (ha : Stable q i k) (hb : Stable q i (s k)) (hm : Mid q i k) :
    ∃ a r, Ledger p q i k a r ∧ r < capacity q := by
  obtain ⟨r,h⟩ := hm
  have ht := TreeR.add_lt_add_right (capacity q) hp
  rw [zero_add] at ht
  refine ⟨_,r,solvent p q i k _ r h.1 ⟨h.2.1,TreeR.lt_trans h.2.2 ht⟩ ?_ ?_,h.2.2⟩
  · exact LocalGate.increments hp rfl ⟨part_nonnegative q i true k,arm_le q i true k⟩ ha h
  · exact LocalGate.increments hp (whole q i k)
      ⟨part_nonnegative q i false k,arm_le q i false k⟩ h hb

open CNNA.PaperECalibration.SeedBounds

local notation "twoQ" => ((𝟙 : QStar)+𝟙)
local notation "fourQ" => (twoQ+twoQ)
local notation "tri" => (twoQ+𝟙)
local notation "fiveQ" => (fourQ+𝟙)
local notation "sixQ" => (tri+tri)
local notation "eightQ" => (fourQ+fourQ)
local notation "rt" => r162SqrtSevenReal
local notation "rad" => (quarterQ*quarterQ*quarterQ)
local notation "den" => (fourQ*fourQ*fourQ)

private theorem c_value : phaseC = -tri*quarterQ := by
  rw [phaseC,threeQuarterQ,neg_mul,right_distrib,right_distrib,one_mul,quarter_double,add_comm halfQ]

private theorem ratio_poly (t : QStar) :
    let c := -tri*t
    let x := c*c + -(t*r162SevenQ*t)
    let y := t*c + c*t
    c*x + -(t*r162SevenQ*y) = c*(twoQ*y) := by
  rw [show r162SevenQ = tri*tri + -twoQ from of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)]
  let T := PE.var o
  let D := PE.one + PE.one
  let C₁ := D + PE.one
  let L₁ := C₁*C₁ + -D
  let U₁ := -C₁*T
  let X := U₁*U₁ + -(T*L₁*T)
  let Y := T*U₁ + U₁*T
  exact polyCheck_sound (lookup [t]) (show polyCheck
    (U₁*X + -(T*L₁*Y)) (U₁*(D*Y)) = true from by decide +kernel)

private theorem ratio :
    (phaseOrbit three).1 = phaseC * (twoQ * (phaseOrbit TreeN.two).2) := by
  have hh : phaseOrbit u = (phaseC,quarterQ) := by
    change (phaseC*𝟙 + -(quarterQ*r162SevenQ*𝟘),quarterQ*𝟙+phaseC*𝟘) = _
    rw [mul_one,mul_zero,neg_zero,add_zero,mul_zero,add_zero,mul_one]
  change (phaseStep (phaseStep (phaseOrbit u))).1 = phaseC * (twoQ * (phaseStep (phaseOrbit u)).2)
  rw [hh]
  unfold phaseStep
  dsimp only
  rw [c_value]
  exact ratio_poly quarterQ

theorem w3 :
    deposit false (turn ideal three) = ofQ halfQ + ofQ phaseC * shift three := by
  rw [calibrated_deposit,shift_prefix]
  change ofQ halfQ + ofQ ((phaseOrbit three).1*(phaseOrbit three).2)*rt = _
  rw [ratio,mul_assoc phaseC,mul_assoc twoQ,ofQ_mul,mul_assoc]

private theorem lower_w :
    ofQ threeQuarterQ ≤ deposit false (turn ideal three) := by
  have hl : 𝟘 ≤ ofQ threeQuarterQ := ofQ_le_ofQ (of_decide_eq_true
    (inst := TOField.decLE 𝟘 threeQuarterQ) (by decide +kernel))
  have hg := TreeR.neg_le_neg (TreeR.le_of_lt third_lt)
  rw [neg_neg] at hg
  have ht := TreeR.add_le_add_left (ofQ halfQ) (TreeR.mul_le_mul_of_nonneg_left hl hg)
  rw [← ofQ_mul,← ofQ_add,mul_neg,← neg_mul,← ofQ_neg] at ht
  rw [w3,phaseC]
  apply TreeR.le_trans _ ht
  apply ofQ_le_ofQ
  exact of_decide_eq_true (inst := TOField.decLE _ _) (by decide +kernel)

private theorem high : ofQ tri*rt ≤ ofQ eightQ := by
  have he : 𝟘 ≤ eval (eightQ,-tri) :=
    of_decide_eq_true (inst := decideNonneg _) (by decide +kernel)
  change 𝟘 ≤ ofQ eightQ + ofQ (-tri) * rt at he
  rw [ofQ_neg,neg_mul] at he
  have hg := TreeR.add_le_add_right (ofQ tri*rt) he
  rwa [zero_add,add_assoc (ofQ eightQ),neg_add_cancel,add_zero] at hg

private theorem lower_shift :
    -ofQ (rad*(fiveQ*eightQ)) ≤ shift three := by
  have hl : 𝟘 ≤ ofQ rad := ofQ_le_ofQ (TOField.le_of_lt
    (TOField.mul_pos (TOField.mul_pos quarter_pos quarter_pos) quarter_pos))
  have hf : 𝟘 ≤ ofQ fiveQ := ofQ_le_ofQ (of_decide_eq_true
    (inst := TOField.decLE 𝟘 fiveQ) (by decide +kernel))
  have hh := TreeR.neg_le_neg (TreeR.mul_le_mul_of_nonneg_left hl
    (TreeR.mul_le_mul_of_nonneg_left hf high))
  rw [← ofQ_mul,← ofQ_mul,← mul_assoc (ofQ fiveQ),← mul_assoc (ofQ rad),← ofQ_mul,← ofQ_mul,
    mul_comm fiveQ tri,← neg_mul,← ofQ_neg,← neg_mul] at hh
  rwa [third]

private theorem eighth :
    quarterQ*halfQ ≤ earlyQ*threeQuarterQ := by
  let a := (tri*tri)*(tri*tri)
  let b := (fourQ*fourQ)*(fourQ*fourQ)
  have he : (a+b)*earlyQ = a := splitQ_exact.2.1
  have hx : 𝟘 < tri*tri := of_decide_eq_true (inst := TOField.decLT _ _) (by decide +kernel)
  have hy : 𝟘 < fourQ*fourQ := of_decide_eq_true (inst := TOField.decLT _ _) (by decide +kernel)
  have ha : 𝟘 < a := TOField.mul_pos hx hx
  have hp : 𝟘 < a+b := TOField.lt_trans ha (TOField.lt_add_of_pos_right (TOField.mul_pos hy hy))
  have hm : a+b ≤ a*sixQ := by
    have hz : fourQ*fourQ ≤ tri*tri*twoQ :=
      of_decide_eq_true (inst := TOField.decLE _ _) (by decide +kernel)
    have hq : twoQ*twoQ ≤ fiveQ := of_decide_eq_true (inst := TOField.decLE _ _) (by decide +kernel)
    have hr : b ≤ a*fiveQ := by
      have hh := TOField.mul_le_mul (TOField.le_of_lt hy) hz (TOField.le_of_lt hy) hz
      rw [mul_mul_mul_comm (tri*tri) twoQ (tri*tri) twoQ] at hh
      exact TOField.le_trans hh (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ha) hq)
    have hj : sixQ = 𝟙 + fiveQ := of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
    rw [hj,left_distrib a,mul_one]
    exact TOField.add_le_add (TOField.le_refl _) hr
  have hh : 𝟙 ≤ earlyQ*sixQ := by
    have hh : a+b ≤ ((a+b)*earlyQ)*sixQ := by rwa [he]
    have hg := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hp)) hh
    rw [mul_comm (a+b) earlyQ,mul_right_comm (earlyQ*(a+b)) sixQ,mul_assoc earlyQ,
      TField.mul_inv_cancel' (LocalStar.ne_zero_of_pos hp),mul_one] at hg
    exact hg
  have ht := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.mul_pos quarter_pos (show 𝟘 < halfQ from eps_pos u))) hh
  have hr : quarterQ*halfQ*sixQ = threeQuarterQ := by
    have hu : halfQ*(tri+tri) = tri := by rw [left_distrib,← right_distrib,half_double,one_mul]
    rw [mul_assoc,hu,left_distrib,left_distrib,mul_one,quarter_double,threeQuarterQ,add_comm halfQ]
  rwa [mul_one,mul_left_comm _ earlyQ,hr] at ht

private theorem scale : rad*(fiveQ*eightQ) = halfQ + quarterQ * halfQ := by
  have ha : quarterQ*fourQ = 𝟙 := by rw [left_distrib,left_distrib,mul_one,quarter_double,half_double]
  have hb : quarterQ*eightQ = twoQ := by rw [left_distrib,ha]
  have hc : quarterQ * twoQ = halfQ := by rw [left_distrib,mul_one,quarter_double]
  rw [mul_comm fiveQ eightQ,← mul_assoc rad,mul_assoc (quarterQ*quarterQ) quarterQ,hb,
    mul_assoc quarterQ quarterQ,hc,left_distrib,mul_one,mul_right_comm quarterQ halfQ,ha,one_mul]

private theorem half₃ : halfMeasure three = 𝟙 + ofQ halfQ := by
  rw [show TreeN.two = s u from rfl,half_next,half_next,halfMeasure,TreeR.natR_one,
    one_mul,c109_half_double,halfR_agree]

theorem acc₃ : acc false ideal three = 𝟙 + ofQ halfQ + shift three := by
  rw [endpoints,ideal_unit,mul_one,half₃]
  rfl

theorem before : pick false three = o := by
  have he := TreeR.add_lt_add_right (𝟙 + ofQ halfQ) third_lt
  rw [add_comm (shift three),add_comm (-ofQ halfQ),add_assoc (𝟙 : F) (ofQ halfQ) (-ofQ halfQ),add_neg_cancel,add_zero,← acc₃] at he
  have h := (identified false three).1
  rw [← ideal_history] at h
  apply TreeN.le_antisymm _ (TreeN.zero_le _)
  apply TreeN.le_of_not_lt
  intro hc
  have hh : num u ≤ num (pick false three) :=
    ofQ_le_ofQ (TOField.natCast_le (TreeN.succ_le_of_lt hc))
  rw [TreeR.natR_one] at hh
  exact TreeR.not_lt_of_le (TreeR.le_trans hh h) he

theorem first_contact : Early ideal false three := by
  have he := TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (TOField.le_of_lt splitQ_pos.1)) lower_w
  have hg := ofQ_le_ofQ eighth
  rw [ofQ_mul earlyQ] at hg
  have hh := TreeR.add_le_add (TreeR.add_le_add_left (𝟙 + ofQ halfQ) lower_shift)
    (TreeR.le_trans hg he)
  rw [scale,ofQ_add,add_assoc (𝟙 + _),neg_add,
    add_assoc (-ofQ halfQ),neg_add_cancel,add_zero,add_assoc (𝟙 : F) (ofQ halfQ) (-ofQ halfQ),
    add_neg_cancel,add_zero,← acc₃] at hh
  rw [Early,credit,before,show num o = 𝟘 from rfl,zero_mul,neg_zero,add_zero,ideal_unit]
  exact hh

theorem ideal_midpoint (i : Bool) (k : TreeN) : Mid ideal i k := by
  obtain ⟨hl,hu⟩ := contact_interior apparatus.out i true k
  refine ⟨eval (book i true k).2,?_⟩
  rw [LocalGate.Spec,ideal_unit,mul_one]
  refine ⟨?_,TreeR.le_of_lt hl,hu⟩
  change _ = crossing ideal i true k
  rw [crossing_input]
  exact ledger i true k

theorem ledger_value {p : N} {q : C} {i : Bool} {k a : TreeN} {r : F}
    (h : Ledger p q i k a r) :
    num a*capacity q + r = num (pick i k)*capacity q + holding q i k := by
  have he := h.1
  rw [binding,← left_distrib] at he
  rw [holding,← add_assoc,identity]
  exact TreeR.mul_left_cancel_of_apart (Or.inr (CNNA.Elastic.sum_pos site_gain.2 site_gain.2)) he

def Alternatives (p : N) (q : C) (i : Bool) (k : TreeN) : Prop :=
  EarlyVisible p i (journey p q o) (journey p q k) ∧ fires p q i k ∧
  pick i (s k) = pick i k + u ∧
  Ledger p q i k (pick i k) (holding q i k) ∧
  ∃ r, Ledger p q i k (pick i k+u) r ∧ r < capacity q ∧ capacity q + r = holding q i k

theorem alternatives (p : N) (q : C) (i : Bool) (k : TreeN)
    (hp : 𝟘 < capacity q) (ha : Stable q i k) (hb : Stable q i (s k))
    (hm : Mid q i k) (he : Early q i k) : Alternatives p q i k := by
  obtain ⟨a,r,h,hr⟩ := immediate p q i k hp ha hb hm
  have hh := ledger_value h
  have hg : a = pick i k+u := by
    rcases h.2.2.2.2.1 with h₀|h₁
    · rw [h₀] at hh
      rw [add_left_cancel hh] at hr
      exact False.elim (TreeR.not_lt_of_le he hr)
    · exact h₁
  subst a
  rw [TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,add_assoc] at hh
  have hs : pick i (s k) = pick i k + u := by
    rcases h.2.2.2.2.2 with hg | hg
    · exact hg
    · have hlt : TreeN.PathLT (pick i k+u) (pick i (s k)) := by
        rw [hg,TreeN.add_one (pick i k+u)]
        exact TreeN.lt_succ_self _
      rcases LocalGate.increments hp rfl (bounds i q k) ha hb with hx|hx
      · rw [hx,TreeN.add_one] at hlt
        exact False.elim (TreeN.not_lt_of_le (TreeN.le_succ _) hlt)
      · exact hx
  exact ⟨(early_visible p q i k hp ha).mpr he,(signal_iff p q i k hp ha hb).mpr hs,
    hs,delayed p q i k hp ha hb,r,h,hr,add_left_cancel hh⟩

theorem contact_on_trace (p : N) (q : C) (ht : Trace p q TreeN.two)
    (hm : Mid q false three) : Alternatives p q false three := by
  have hs := ((ht.2.2 TreeN.two (TreeN.le_refl _)).2 false).2
  have he := (early_iff ideal false three (ideal_midpoint _ _)).mp first_contact
  exact alternatives p q false three ht.1 hs.1 hs.2.1 hm ((early_iff q false three hm).mpr he)

theorem ideal_alternatives (p : N) : Alternatives p ideal false three :=
  contact_on_trace p ideal (limit_prototype p _) (ideal_midpoint _ _)

theorem ideal_fire (p : N) : fires p ideal false three := (ideal_alternatives p).2.1

theorem after : pick false (s three) = u := by
  have hh := (ideal_alternatives apparatus.node).2.2.1
  rwa [before,TreeN.zero_add] at hh

theorem born_alternatives (p : N) (w : TreeN → TreeN) (hw : CNNA.PaperFOutletLimit.LongWindow w) :
    ∃ K, ∀ j, L K j → Alternatives p (launch p w j) false three := by
  obtain ⟨K,hK⟩ := all_contacts_stable p w hw TreeN.two
  exact ⟨K,fun j hj => contact_on_trace p _ (hK j hj).1 ((hK j hj).2 three (TreeN.le_refl _) false)⟩

end CNNA.PaperEContact
