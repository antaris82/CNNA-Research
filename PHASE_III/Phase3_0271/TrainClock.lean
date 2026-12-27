import Phase3_0271.TrainBalance

/-! Earliest nonzero amplitude and ordinal time on the actual register train.
These are statements on record coordinates. Detection is a separate issue. -/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
namespace CNNA.PaperETrain

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "G" => ffDRPRecordGain g u
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "D" => ffDRPRecordCoordinates
local notation "V" => OmegaHaarNamedEnergyCompletion

variable (p : N) (q : C)

theorem initial_dark (n j : TreeN) (i : Bool) :
    D p g (state p q n o) i j = 𝟘 := by
  rw [← ff_drp_record_coords_regional,dark,ffDRPRecordCoordinates,
    omegaHaarCompletion_pair_zero_right,mul_zero]

theorem postpone (n t j : TreeN) (i : Bool) :
    D p g (state p q n (s t)) i (s j) = D p g (state p q n t) i j := by
  unfold state
  rw [ff_drp_protected_rounds_succ,ff_drp_exact_regional_update p g rfl]
  rfl

def arrival (j : TreeN) := s (s (s j))

private theorem strip_lt {a b : TreeN} (h : lt (s a) (s b)) : lt a b := by
  cases h with
  | succ_lt _ _ h' => exact h'

private theorem advance_lt {a b : TreeN} (h : lt a b) : lt (arrival a) (arrival b) :=
  TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ h))

/-- Absence before arrival holds for each arm, without a positivity premise. -/
theorem before {n : TreeN} (hn : L u n) (i : Bool) (t j : TreeN)
    (ht : lt t (arrival j)) : D p g (state p q n t) i j = 𝟘 := by
  induction j generalizing t with
  | nil =>
    have h := contacts p q (k := o) hn i o
    dsimp only at h
    rw [TreeN.add_zero,TreeN.add_zero] at h
    match t with
    | [] => exact initial_dark p q n o i
    | [_] => exact h.1
    | [_,_] => exact h.2.1
    | _::_::_::t => exact False.elim (TreeN.not_lt_zero t (strip_lt (strip_lt (strip_lt ht))))
  | cons d j ih =>
    cases d
    cases t with
    | nil => exact initial_dark p q n _ i
    | cons e t =>
      cases e
      exact (postpone p q n t j i).trans (ih t (strip_lt ht))

theorem front_value {n : TreeN} (hn : L u n) (i : Bool) (j : TreeN) :
    D p g (state p q n (arrival j)) i j = MemoryTrain.channel (token p q o two) i :=
  (contacts p q (k := o) hn i j).2.2.1

theorem front_price (i : Bool) :
    TrainLedger.price (token p q o two) i = ofQ earlyQ*((G+G)*deposit i q) := by
  have hh := (prices p q o i).2.2.1
  rwa [turn_zero] at hh

theorem early_gain : (𝟘 : F) < ofQ earlyQ * (G+G) := by
  have he : (𝟘 : F) < ofQ earlyQ := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ splitQ_pos.1
  exact TreeR.mul_pos he (CNNA.Elastic.sum_pos site_gain.2 site_gain.2)

private theorem dark_price (i : Bool) (h : MemoryTrain.channel (token p q o two) i = 𝟘) :
    ofQ earlyQ*((G+G)*deposit i q) = 𝟘 := by
  rw [← front_price p,TrainLedger.price,h,zero_mul,zero_mul]

/-- A fixed register read with positive input on that side has an exact
    first contact, even for an address far past the programming horizon. -/
theorem first_contact {n : TreeN} (hn : L u n) (i : Bool) (hp : 𝟘 < deposit i q) (j : TreeN) :
    (∀ t, lt t (arrival j) → D p g (state p q n t) i j = 𝟘) ∧
    D p g (state p q n (arrival j)) i j ≠ 𝟘 := by
  refine ⟨fun t => before p q hn i t j,?_⟩
  rw [front_value p q hn]
  intro hz
  have h := TreeR.mul_pos early_gain hp
  rw [mul_assoc,dark_price p q i hz] at h
  exact TreeR.lt_irrefl _ h

/-- Two-register readout. No decidability of equality of real numbers
    is assumed. The predicate specifies the greatest occupied age. -/
def Front (x : V p) (j : TreeN) : Prop :=
  ¬ (D p g x false j = 𝟘 ∧ D p g x true j = 𝟘) ∧
  ∀ a, lt j a → ∀ i, D p g x i a = 𝟘

theorem front {n : TreeN} (hn : L u n) (hp : 𝟘 < capacity q) (j : TreeN) :
    Front p (state p q n (arrival j)) j := by
  refine ⟨?_,fun a ha i => before p q hn i _ _ (advance_lt ha)⟩
  rw [front_value p q hn,front_value p q hn]
  rintro ⟨ha,hb⟩
  have h := TreeR.mul_pos early_gain hp
  have hs := sum_deposit q o
  rw [turn_zero] at hs
  rw [← hs,mul_assoc,left_distrib (G+G),left_distrib,dark_price p q false ha,
    dark_price p q true hb,zero_add] at h
  exact TreeR.lt_irrefl _ h

theorem unique_front {x : V p} {j k : TreeN} (hj : Front p x j) (hk : Front p x k) : j = k := by
  rcases TreeN.lt_or_eq_or_gt j k with h|h|h
  · exact False.elim (hk.1 ⟨hj.2 k h false,hj.2 k h true⟩)
  · exact h
  · exact False.elim (hj.1 ⟨hk.2 j h false,hk.2 j h true⟩)

theorem clock {n : TreeN} (hn : L u n) (hp : 𝟘 < capacity q) (t j : TreeN) :
    Front p (state p q n (arrival t)) j ↔ j = t :=
  ⟨fun h => unique_front p h (front p q hn hp t),fun h => h.symm ▸ front p q hn hp t⟩

private theorem double_inj {a b : TreeN} (he : a+a = b+b) : a = b := by
  apply TreeN.mul_left_cancel (k := two) (TreeN.zero_lt_succ _)
  rw [TreeN.two,TreeN.succ_mul,TreeN.succ_mul,TreeN.one_mul,TreeN.one_mul,he]

theorem tick_inj {a b : TreeN} (he : tick a = tick b) : a = b := by
  rw [four_rounds,four_rounds] at he
  exact double_inj (double_inj he)

/-- Read the zero-based block number from the two cuts at completion. -/
theorem block_index {n : TreeN} (hn : L u n) (hp : 𝟘 < capacity q) (k l : TreeN) :
    Front p (state p q n (tick (s k))) (s (tick l)) ↔ l = k := by
  change Front p (state p q n (arrival (s (tick k)))) (s (tick l)) ↔ _
  rw [clock p q hn hp]
  exact ⟨fun h => tick_inj (TreeN.succ_injective h),fun h => congrArg (fun m => s (tick m)) h⟩

end CNNA.PaperETrain
