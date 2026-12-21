import Phase3_0252.CRbb48f6c0OrbitRigidity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.OrbitRigidity CNNA.PaperFOutletLimit

namespace CNNA.ProbeRigidity

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (p : N) (c : Ports) (b : TreeN)
local notation "U" => cl104U p c.g.first c.k
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "D" => cl104Pow r

def loss (i j : Bool) : F :=
    if i = j then 𝟘 else contrast b * contrast b

theorem loss_nonneg (i j : Bool) : 𝟘 ≤ loss b i j := by
    unfold loss
    split
    · exact TreeR.le_refl _
    · exact c109_mul_self_nonneg _

theorem loss_eq (i j : Bool) : loss b i j = 𝟘 ↔ i = j := by
    by_cases h : i = j
    · exact ⟨fun _ => h,fun _ => ite_eq_left h⟩
    · rw [loss,ite_eq_right h]
      exact ⟨fun hh => False.elim (TreeR.mul_ne_zero' (contrast_ne b) (contrast_ne b) hh),
        fun hh => False.elim (h hh)⟩

theorem cross_step (i j : Bool) (x : V p) (he : emptySlots p c x) :
    B p (applyOrder p c b i U) (applyOrder p c b j x) + loss b i j * B p U x = B p U x := by
    cases i <;> cases j
    · rw [loss,ite_eq_left rfl,zero_mul,add_zero]
      exact preserved_pair p c b _ _
    · exact defect p c b x he
    · exact defect p (swap c) b x (swap_empty p c x he)
    · rw [loss,ite_eq_left rfl,zero_mul,add_zero]
      exact preserved_pair p (swap c) b _ _

theorem fresh_difference (i : Bool) (x z : V p) (hx : atOut p c x o = atOut p c z o) :
    B p (applyOrder p c b i U) x + -(B p (applyOrder p c b i U) z) =
    r * (B p U x + -(B p U z)) := by
    have hu := congrArg Prod.fst hx
    have hv := congrArg Prod.snd hx
    unfold atOut at hu hv
    dsimp only at hu hv
    cases i
    · rw [applyOrder,IntrinsicOrder.initial_state]
      simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,hu,hv]
      rw [neg_add,add_assoc,add_left_comm (q * _),add_neg_cancel,add_zero,
          ← mul_neg,← left_distrib,neg_add,add_assoc,add_left_comm (q * _),
          add_neg_cancel,add_zero,← mul_neg,← left_distrib,← mul_assoc]
    · rw [applyOrder,IntrinsicOrder.reverse_state]
      simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,hu,hv]
      rw [neg_add,add_assoc,add_left_comm (q * _),add_neg_cancel,add_zero,
          ← mul_neg,← left_distrib,neg_add,add_assoc,add_left_comm (q * _),
          add_neg_cancel,add_zero,← mul_neg,← left_distrib,← mul_assoc]

theorem bounded (v x : V p) (hv : B p v v = 𝟙) (hx : B p x x = 𝟙) : B p v x ≤ 𝟙 := by
    have hh := RetentionFeedback.ledger p v x hv
    have hb := TreeR.add_le_add_left (B p v x * B p v x)
        (omegaHaarCompletion_pair_nonneg p (RetentionFeedback.rem p v x))
    rw [add_zero,hh,hx] at hb
    exact (r67C_abs_le_of_sq_le (B p v x) 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
        (by rwa [mul_one])).1

theorem first_unit (i : Bool) : B p (applyOrder p c b i U) (applyOrder p c b i U) = 𝟙 := by
    cases i <;> simp only [applyOrder,preserved_pair,cl104_gUU]

theorem first_fixed (i : Bool) (x : V p) (hu : B p x x = 𝟙)
    (hx : atOut p c x o = atOut p c (applyOrder p c b i U) o)
    (hk : r ≤ B p U x) :
    x = applyOrder p c b i U := by
    have hf := first_unit p c b i
    apply RetentionFeedback.unit_on_axis p _ _ hf hu
    apply TreeR.le_antisymm (bounded p _ _ hf hu)
    have h := fresh_difference p c b i _ _ hx
    rw [hf,(transfer p c b i U (bank_empty p c)).1,cl104_gUU,mul_one] at h
    have he := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg a)
        (TreeR.add_le_add_right (-r) hk)
    rw [add_neg_cancel,mul_zero,← h] at he
    rw [TreeR.le_def,neg_zero,add_zero] at he
    exact he

variable (d : TreeN → Bool) (y : TreeN → V p)
local notation "Z" => orbit p c b d U

theorem original_bank (n : TreeN) : B p U (Z n) = D n := by
    rw [(history p c b d U (bank_clean p c) (bank_empty p c) n).2.2,cl104_gUU,mul_one]

def error (n : TreeN) := D n * (B p U (y n) + -(D n))

theorem adjusted_increment (n : TreeN) (v : F)
    (hrow : B p (applyOrder p c b (d o) U) (y (s n)) = B p U (y n) + -v)
    (hr : atOut p c (y (s n)) o = atOut p c (Z (s n)) o) :
    error p c b y (s n) = error p c b y n + D n * (loss b (d o) (d n) * D n) + -(D n * v) := by
    have h := fresh_difference p c b (d o) _ _ hr
    rw [hrow,original_bank] at h
    have he := cross_step p c b (d o) (d n) (Z n)
        (history p c b d U (bank_clean p c) (bank_empty p c) n).2.1
    rw [original_bank] at he
    have hsub : -(B p (applyOrder p c b (d o) U) (Z (s n))) =
        -(D n) + loss b (d o) (d n) * D n := by
        change -(B p _ (applyOrder p c b (d n) (Z n))) = _
        have hq := congrArg (fun x : F => -x + loss b (d o) (d n) * D n) he
        rw [neg_add,add_assoc,neg_add_cancel,add_zero] at hq
        exact hq
    rw [hsub,add_assoc,add_comm (-v),← add_assoc,← add_assoc] at h
    unfold error
    rw [show D (s n) = r * D n from rfl,mul_assoc r,mul_left_comm r (D n)]
    rw [show D (s n) = r * D n from rfl] at h
    rw [← h,left_distrib,left_distrib,mul_neg]

theorem increment (n : TreeN)
    (hrow : B p (applyOrder p c b (d o) U) (y (s n)) = B p U (y n))
    (hr : atOut p c (y (s n)) o = atOut p c (Z (s n)) o) :
    error p c b y (s n) = error p c b y n + D n * (loss b (d o) (d n) * D n) := by
    have h := adjusted_increment p c b d y n 𝟘 (by rw [hrow,neg_zero,add_zero]) hr
    rw [mul_zero,neg_zero,add_zero] at h
    exact h

theorem nondecreasing (n : TreeN)
    (hrow : B p (applyOrder p c b (d o) U) (y (s n)) = B p U (y n))
    (hr : atOut p c (y (s n)) o = atOut p c (Z (s n)) o) :
    error p c b y n ≤ error p c b y (s n) := by
    have hp := TreeR.le_of_lt (power_pos b n)
    have hw := TreeR.mul_le_mul_of_nonneg_left (loss_nonneg b (d o) (d n)) hp
    rw [mul_zero] at hw
    have hb := TreeR.mul_le_mul_of_nonneg_left hp hw
    rw [mul_zero] at hb
    have h := TreeR.add_le_add_left (error p c b y n) hb
    rw [add_zero,← increment p c b d y n hrow hr] at h
    exact h

theorem mono_to (f : TreeN → F) (m : TreeN)
    (hs : ∀ n, TreeN.PathLT n m → f n ≤ f (s n))
    (i j : TreeN) (hle : TreeN.PathLE i j) (hm : TreeN.PathLE j m) : f i ≤ f j := by
    obtain ⟨k,hk⟩ := TreeN.exists_of_le hle
    rw [hk,TreeN.add_comm] at hm ⊢
    clear hk
    induction k with
    | nil => exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        have hnm : TreeN.PathLT (n+i) m := TreeN.lt_of_succ_le hm
        exact TreeR.le_trans (ih (TreeN.le_of_lt hnm)) (hs (n+i) hnm)

theorem mono (f : TreeN → F) (hs : ∀ n, f n ≤ f (s n))
    (i j : TreeN) (hle : TreeN.PathLE i j) : f i ≤ f j :=
    mono_to f j (fun n _ => hs n) i j hle (TreeN.le_refl j)

theorem error_upper (n : TreeN) (hu : B p (y n) (y n) = 𝟙) :
    error p c b y n ≤ D n := by
    have hp := TreeR.le_of_lt (power_pos b n)
    have hn := TreeR.add_le_add_right (-(D n)) hp
    rw [zero_add,add_neg_cancel] at hn
    have he := TreeR.add_le_add (bounded p _ _ (cl104_gUU p c.g.first c.k) hu) hn
    have hd := TreeR.mul_le_mul_of_nonneg_left hp he
    rw [add_zero,mul_one] at hd
    exact hd

theorem error_zero (hy : y o = U) (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hrow : ∀ n, B p (applyOrder p c b (d o) U) (y (s n)) = B p U (y n))
    (hr : ∀ n, atOut p c (y (s n)) o = atOut p c (Z (s n)) o) (n : TreeN) :
    error p c b y n = 𝟘 := by
    have hmono := mono (error p c b y) (fun k => nondecreasing p c b d y k (hrow k) (hr k))
    apply TreeR.le_antisymm
    · apply TreeR.le_of_forall_le_add_eps
      intro k
      obtain ⟨j,hj⟩ := fixed_tail_limit b k
      let m := TreeN.maxN n j
      exact TreeR.le_trans (hmono n m (TreeN.le_maxN_left _ _))
        (TreeR.le_trans (error_upper p c b y m (hu m)) (hj m (TreeN.le_maxN_right _ _)).1)
    · have he := hmono o n (TreeN.zero_le n)
      have hi : error p c b y o = 𝟘 := by
        unfold error
        rw [hy,cl104_gUU,show D o = 𝟙 from rfl,add_neg_cancel,mul_zero]
      rw [hi] at he
      exact he

theorem bank_forced (hy : y o = U) (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hrow : ∀ n, B p (applyOrder p c b (d o) U) (y (s n)) = B p U (y n))
    (hr : ∀ n, atOut p c (y (s n)) o = atOut p c (Z (s n)) o) (n : TreeN) :
    B p U (y n) = D n := by
    have h := error_zero p c b d y hy hu hrow hr n
    have he := TreeR.mul_left_cancel_of_apart (Or.inr (power_pos b n))
        (h.trans (mul_zero (D n)).symm)
    exact add_right_cancel (he.trans (add_neg_cancel (D n)).symm)

theorem order_forced (hy : y o = U) (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hrow : ∀ n, B p (applyOrder p c b (d o) U) (y (s n)) = B p U (y n))
    (hr : ∀ n, atOut p c (y (s n)) o = atOut p c (Z (s n)) o) (n : TreeN) :
    d n = d o := by
    have hz := error_zero p c b d y hy hu hrow hr
    have h := increment p c b d y n (hrow n) (hr n)
    rw [hz,hz,zero_add] at h
    have he := TreeR.mul_left_cancel_of_apart (Or.inr (power_pos b n))
        (h.symm.trans (mul_zero (D n)).symm)
    rw [mul_comm] at he
    have hd := TreeR.mul_left_cancel_of_apart (Or.inr (power_pos b n))
        (he.trans (mul_zero (D n)).symm)
    exact ((loss_eq b (d o) (d n)).mp hd).symm

theorem threshold (hy : y o = U) (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hs : ∀ n, B p (y (s o)) (y (s n)) = B p (y o) (y n))
    (hr : ∀ n, atOut p c (y (s n)) o = atOut p c (Z (s n)) o)
    (hk : r ≤ B p U (y (s o))) :
    (∀ n, d n = d o) ∧ (∀ n, B p U (y n) = D n) := by
    have hf := first_fixed p c b (d o) (y (s o)) (hu _) (hr o) hk
    have hrow (n : TreeN) : B p (applyOrder p c b (d o) U) (y (s n)) = B p U (y n) := by
        have h := hs n
        rw [hy,hf] at h
        exact h
    exact ⟨order_forced p c b d y hy hu hrow hr,bank_forced p c b d y hy hu hrow hr⟩

theorem rigid (hy : y o = U) (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hs : ∀ n, B p (y (s o)) (y (s n)) = B p (y o) (y n))
    (hr : ∀ n, atOut p c (y (s n)) o = atOut p c (Z (s n)) o)
    (hk : B p U (y (s o)) = r) :
    ∀ n, d n = d o := by
    exact (threshold p c b d y hy hu hs hr (by rw [hk]; exact TreeR.le_refl _)).1


local notation "subV" => omegaHaarCompletion_difference
local notation "sc" => omegaHaarCompletion_scale

def departure := subV p (y (s o)) (applyOrder p c b (d o) U)

theorem departure_sq (hu : B p (y (s o)) (y (s o)) = 𝟙)
    (hr : atOut p c (y (s o)) o = atOut p c (Z (s o)) o) :
    B p (departure p c b d y) (departure p c b d y) =
        (r + r) * (r + -(B p U (y (s o)))) := by
    let x := applyOrder p c b (d o) U
    have h := fresh_difference p c b (d o) x (y (s o)) hr.symm
    rw [(transfer p c b (d o) U (bank_empty p c)).1,cl104_gUU,mul_one] at h
    have hx : B p x x = 𝟙 := first_unit p c b (d o)
    change B p x x + -(B p x (y (s o))) = _ at h
    rw [hx] at h
    change B p (subV p (y (s o)) x) (subV p (y (s o)) x) = _
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,hu,hx,omegaHaarCompletion_pair_comm p _ x,
        neg_add,neg_neg,add_comm (-(B p x (y (s o)))),h,right_distrib]

theorem young (w x : V p) (t : F) (hu : B p x x = 𝟙) :
    (t+t)*B p w x ≤ B p w w + t*t := by
    have h := omegaHaarCompletion_pair_nonneg p (subV p w (sc p t x))
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,hu,mul_one,omegaHaarCompletion_pair_comm p x w,
        neg_add,neg_neg,TreeR.le_def,neg_zero,add_zero] at h
    rw [TreeR.le_def,right_distrib,neg_add,add_add_add_comm,add_comm (t*t)]
    exact h

theorem product_nonneg {i j : F} (hi : 𝟘 ≤ i) (hj : 𝟘 ≤ j) : 𝟘 ≤ i*j := by
    have h := TreeR.mul_le_mul_of_nonneg_left hi hj
    rw [mul_zero] at h
    exact h

theorem gap_pos : (𝟘 : F) < 𝟙 + -r := by
    rw [TreeR.lt_def,neg_zero,add_zero]
    exact (PaperFNativeSampling.native_outlet_survival_interval b).2

def charge (n : TreeN) := D n * (loss b (d o) (d n) * D n)

theorem charge_nonneg (n : TreeN) : 𝟘 ≤ charge b d n :=
    product_nonneg (TreeR.le_of_lt (power_pos b n)) (product_nonneg (loss_nonneg b (d o) (d n))
        (TreeR.le_of_lt (power_pos b n)))

def weight (t : F) := (𝟙 + -r) * (t+t)

theorem weight_nonneg (t : F) (ht : 𝟘 ≤ t) : 𝟘 ≤ weight b t := by
    have h := TreeR.add_le_add ht ht
    rw [zero_add] at h
    exact product_nonneg (TreeR.le_of_lt (gap_pos b)) h

local notation "W" => departure p c b d y
def cost (t : F) := B p W W + t*t
def estimate (t : F) (n : TreeN) :=
    weight b t * error p c b y n + (𝟙 + -(D n)) * cost p c b d y t

theorem algebra (l m x g v t C : F) :
    ((𝟙 + -l)*(t+t))*(x+g + -(m*v)) + (𝟙 + -(l*m))*C =
        ((𝟙 + -l)*(t+t)*x + (𝟙 + -m)*C + (𝟙 + -l)*(t+t)*g) +
            (𝟙 + -l)*m*(C + -((t+t)*v)) := by
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let u := PE.var (s (s (s o)))
    let z := PE.var (s (s (s (s o))))
    let f := PE.var (s (s (s (s (s o)))))
    let h := PE.var (s (s (s (s (s (s o))))))
    let g₀ := PE.one + -i
    let t₀ := f+f
    exact polyCheck_sound (lookup [l,m,x,g,v,t,C]) (show polyCheck
        ((g₀*t₀)*(k+u + -(j*z)) + (PE.one + -(i*j))*h)
        ((g₀*t₀*k + (PE.one + -j)*h + g₀*t₀*u) + g₀*j*(h + -(t₀*z))) = true from by decide +kernel)

theorem charge_step (n : TreeN) (t : F)
    (hu : B p (y (s n)) (y (s n)) = 𝟙)
    (hs : B p (y (s o)) (y (s n)) = B p U (y n))
    (hr : atOut p c (y (s n)) o = atOut p c (Z (s n)) o) :
    estimate p c b d y t n + weight b t * charge b d n ≤ estimate p c b d y t (s n) := by
    have hrow : B p (applyOrder p c b (d o) U) (y (s n)) =
        B p U (y n) + -(B p W (y (s n))) := by
        rw [departure,omegaHaarCompletion_pair_difference_left,hs,neg_add,neg_neg,
            ← add_assoc,add_neg_cancel,zero_add]
    have h := adjusted_increment p c b d y n _ hrow hr
    have hl := young p W (y (s n)) t hu
    have hb := TreeR.add_le_add_right (-((t+t)*B p W (y (s n)))) hl
    rw [add_neg_cancel] at hb
    have hn := product_nonneg (product_nonneg (TreeR.le_of_lt (gap_pos b))
        (TreeR.le_of_lt (power_pos b n))) hb
    unfold estimate weight charge
    rw [h,show D (s n) = r*D n from rfl,algebra]
    have hh := TreeR.add_le_add_left (estimate p c b d y t n + weight b t * charge b d n) hn
    rw [add_zero] at hh
    exact hh

theorem estimate_upper (n : TreeN) (t : F) (ht : 𝟘 ≤ t)
    (hu : B p (y n) (y n) = 𝟙) :
    estimate p c b d y t n ≤ cost p c b d y t + weight b t * D n := by
    have hc : 𝟘 ≤ cost p c b d y t := by
        have h := TreeR.add_le_add (omegaHaarCompletion_pair_nonneg p W)
            (c109_mul_self_nonneg t)
        rw [zero_add] at h
        exact h
    have hp := TreeR.le_of_lt (power_pos b n)
    have hn := TreeR.add_le_add_right (-(D n)) hp
    rw [zero_add,add_neg_cancel] at hn
    have hl := TreeR.add_le_add_left (𝟙 : F) hn
    rw [add_zero] at hl
    have hh := TreeR.mul_le_mul_of_nonneg_left hc hl
    rw [mul_one,mul_comm] at hh
    rw [estimate,add_comm]
    exact TreeR.add_le_add hh
        (TreeR.mul_le_mul_of_nonneg_left (weight_nonneg b t ht) (error_upper p c b y n hu))

theorem estimate_mono (m : TreeN) (t : F) (ht : 𝟘 ≤ t) (hy : y o = U)
    (hu : ∀ n, TreeN.PathLE n m → B p (y n) (y n) = 𝟙)
    (hs : ∀ n, TreeN.PathLT n m → B p (y (s o)) (y (s n)) = B p (y o) (y n))
    (hr : ∀ n, TreeN.PathLT n m → atOut p c (y (s n)) o = atOut p c (Z (s n)) o)
    (i j : TreeN) (hij : TreeN.PathLE i j) (hjm : TreeN.PathLE j m) :
    estimate p c b d y t i ≤ estimate p c b d y t j := by
    apply mono_to _ m _ _ _ hij hjm
    intro n hnm
    have hh := hs n hnm
    rw [hy] at hh
    have hn := TreeR.add_le_add_left (estimate p c b d y t n)
        (product_nonneg (weight_nonneg b t ht) (charge_nonneg b d n))
    rw [add_zero] at hn
    exact TreeR.le_trans hn (charge_step p c b d y n t (hu _ (TreeN.succ_le_of_lt hnm)) hh (hr n hnm))

theorem finite_bound (m : TreeN) (t : F) (ht : 𝟘 ≤ t) (hy : y o = U)
    (hu : ∀ n, TreeN.PathLE n m → B p (y n) (y n) = 𝟙)
    (hs : ∀ n, TreeN.PathLT n m → B p (y (s o)) (y (s n)) = B p (y o) (y n))
    (hr : ∀ n, TreeN.PathLT n m → atOut p c (y (s n)) o = atOut p c (Z (s n)) o)
    (n : TreeN) (hnm : TreeN.PathLE (s n) m) :
    weight b t * charge b d n ≤ cost p c b d y t + weight b t * D m := by
    have hm := estimate_mono p c b d y m t ht hy hu hs hr
    have he := hm o n (TreeN.zero_le n) (TreeN.le_of_lt (TreeN.lt_of_succ_le hnm))
    have h₀ : estimate p c b d y t o = 𝟘 := by
        unfold estimate error
        rw [hy,cl104_gUU,show D o = 𝟙 from rfl,add_neg_cancel,mul_zero,mul_zero,zero_mul,add_zero]
    rw [h₀] at he
    have h₁ := TreeR.add_le_add_right (weight b t * charge b d n) he
    rw [zero_add] at h₁
    have h₂ := hs n (TreeN.lt_of_succ_le hnm)
    rw [hy] at h₂
    exact TreeR.le_trans (TreeR.le_trans h₁ (charge_step p c b d y n t (hu _ hnm) h₂ (hr n (TreeN.lt_of_succ_le hnm))))
        (TreeR.le_trans (hm (s n) m hnm (TreeN.le_refl m)) (estimate_upper p c b d y m t ht (hu m (TreeN.le_refl m))))

theorem charge_bound (t : F) (ht : 𝟘 ≤ t) (hy : y o = U)
    (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hs : ∀ n, B p (y (s o)) (y (s n)) = B p (y o) (y n))
    (hr : ∀ n, atOut p c (y (s n)) o = atOut p c (Z (s n)) o) (n : TreeN) :
    weight b t * charge b d n ≤ cost p c b d y t := by
    have h := TreeR.converges_mul (omegaRealConverges_constant (weight b t)) (fixed_tail_limit b)
    rw [mul_zero] at h
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj⟩ := h k
    let m := TreeN.maxN (s n) j
    have hb := (hj m (TreeN.le_maxN_right (s n) j)).1
    rw [zero_add] at hb
    exact TreeR.le_trans (finite_bound p c b d y m t ht hy (fun i _ => hu i)
        (fun i _ => hs i) (fun i _ => hr i) n (TreeN.le_maxN_left _ _))
        (TreeR.add_le_add_left (cost p c b d y t) hb)

def price (n : TreeN) := (𝟙 + -r) * charge b d n

theorem price_bound (hy : y o = U) (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hs : ∀ n, B p (y (s o)) (y (s n)) = B p (y o) (y n))
    (hr : ∀ n, atOut p c (y (s n)) o = atOut p c (Z (s n)) o) (n : TreeN) :
    price b d n * price b d n ≤ (r+r)*(r + -(B p U (y (s o)))) := by
    let t := price b d n
    have ht := product_nonneg (TreeR.le_of_lt (gap_pos b)) (charge_nonneg b d n)
    have he : weight b t * charge b d n = t*t+t*t := by
        rw [weight,mul_comm _ (t+t),mul_assoc,right_distrib]
        rfl
    have h := charge_bound p c b d y t ht hy hu hs hr n
    rw [he,cost,departure_sq p c b d y (hu _) (hr o)] at h
    have hf := TreeR.add_le_add_right (-(t*t)) h
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hf
    exact hf

theorem loss_pos (i j : Bool) (hn : i ≠ j) : 𝟘 < loss b i j := by
    have hp : (𝟘 : F) < 𝟙 + a := r177Positive_add _ _ TreeR.zero_lt_one
        (PaperFNativeSampling.native_outlet_amplitude_pos b)
    have hd : (𝟘 : F) < 𝟙 + -a := by
        apply c109_pos_of_mul_pos hp
        rw [right_distrib,one_mul,neg_mul,left_distrib,mul_one,neg_add,add_assoc,
            ← add_assoc a,add_neg_cancel,zero_add]
        exact gap_pos b
    have hq : (𝟘 : F) < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have hc : contrast b = (𝟙 + -a)*q := by
        rw [contrast,right_distrib,one_mul,neg_mul]
    rw [loss,ite_eq_right hn,hc,square_factor]
    exact TreeR.mul_pos (TreeR.mul_pos hd hd) hq

theorem strict_shift (hy : y o = U) (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hs : ∀ n, B p (y (s o)) (y (s n)) = B p (y o) (y n))
    (hr : ∀ n, atOut p c (y (s n)) o = atOut p c (Z (s n)) o)
    (n : TreeN) (hn : d n ≠ d o) :
    B p U (y (s o)) < r := by
    have h₁ := power_pos b n
    have h₂ : 𝟘 < price b d n := TreeR.mul_pos (gap_pos b)
        (TreeR.mul_pos h₁ (TreeR.mul_pos (loss_pos b _ _ (Ne.symm hn)) h₁))
    have h₃ := TreeR.lt_of_lt_of_le (TreeR.mul_pos h₂ h₂) (price_bound p c b d y hy hu hs hr n)
    have h₄ : (𝟘 : F) < r := (PaperFNativeSampling.native_outlet_survival_interval b).1
    rw [mul_comm] at h₃
    have h₅ := c109_pos_of_mul_pos (r177Positive_add _ _ h₄ h₄) h₃
    rw [TreeR.lt_def,neg_zero,add_zero] at h₅
    exact h₅


local notation "negV" => omegaHaarCompletion_neg

def normDist (x z : V p) := B p (subV p x z) (subV p x z)

theorem normDist_unit (x z : V p) (hx : B p x x = 𝟙) (hz : B p z z = 𝟙) :
    normDist p x z = (𝟙+𝟙) + -(B p x z + B p x z) := by
    rw [normDist,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,hx,hz,omegaHaarCompletion_pair_comm p z x,
        neg_add,neg_neg,neg_add,add_comm (-(B p x z)) 𝟙,add_add_add_comm]

theorem normDist_order (j : N) (x z : V p) (v w : V j)
    (hx : B p x x = 𝟙) (hz : B p z z = 𝟙) (hv : B j v v = 𝟙) (hw : B j w w = 𝟙)
    (h : normDist p x z ≤ normDist j v w) : B j v w ≤ B p x z := by
    rw [normDist_unit p _ _ hx hz,normDist_unit j _ _ hv hw] at h
    have hh := TreeR.add_le_add_left (-((𝟙 : F)+𝟙)) h
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add,
        TreeR.le_def,neg_neg,add_comm] at hh
    have he : B j v w + B j v w ≤ B p x z + B p x z := hh
    have hb := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) he
    rw [left_distrib,← right_distrib,c109_half_double,one_mul,
        left_distrib,← right_distrib,c109_half_double,one_mul] at hb
    exact hb

theorem compression_pair (j : N) (P : V j → V p)
    (ho : ∀ x, P (negV j x) = negV p (P x))
    (hc : ∀ x z, normDist p (P x) (P z) ≤ normDist j x z)
    (x z : V j) (hx : B j x x = 𝟙) (hz : B j z z = 𝟙)
    (gx : B p (P x) (P x) = 𝟙) (gz : B p (P z) (P z) = 𝟙) :
    B p (P x) (P z) = B j x z := by
    apply TreeR.le_antisymm _ (normDist_order p j _ _ _ _ gx gz hx hz (hc x z))
    have h₁ : B p (P (negV j z)) (P (negV j z)) = 𝟙 := by
        rw [ho,omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg,gz]
    have h₂ : B j (negV j z) (negV j z) = 𝟙 := by
        rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg,hz]
    have he := normDist_order p j _ _ _ _ gx h₁ hx h₂ (hc x (negV j z))
    rw [ho,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
        TreeR.le_def,neg_neg,add_comm] at he
    exact he

theorem exact_compression (j : N) (P : V j → V p)
    (ho : ∀ x, P (negV j x) = negV p (P x))
    (hc : ∀ x z, normDist p (P x) (P z) ≤ normDist j x z)
    (u : TreeN → V j) (hu : ∀ n, B j (u n) (u n) = 𝟙)
    (hs : ∀ n, B j (u (s o)) (u (s n)) = B j (u o) (u n))
    (hz : ∀ n, P (u n) = Z n) : ∀ n, d n = d o := by
    have h₁ (n : TreeN) : B p (Z n) (Z n) = 𝟙 := by
        rw [total,cl104_gUU]
    have h₂ (n m : TreeN) : B p (Z n) (Z m) = B j (u n) (u m) := by
        rw [← hz,← hz]
        exact compression_pair p j P ho hc _ _ (hu n) (hu m)
            (by rw [hz]; exact h₁ _) (by rw [hz]; exact h₁ _)
    apply rigid p c b d Z rfl h₁ _ (fun _ => rfl)
    · rw [original_bank,show D (s o) = r*𝟙 from rfl,mul_one]
    · intro n
      rw [h₂,h₂,hs]

end CNNA.ProbeRigidity
