import Phase3_0250.CL160NativeClosedReturn

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.RetentionFeedback
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
variable (p : N)

def rem (r x : V p) : V p := D p x (S p (B p r x) r)

theorem rem_read (r x : V p) (hr : B p r r = 𝟙) : B p r (rem p r x) = 𝟘 := by
    rw [rem,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hr,mul_one,add_neg_cancel]

theorem rem_other (r f x : V p) (hf : B p f r = 𝟘) : B p f (rem p r x) = B p f x := by
    rw [rem,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hf,mul_zero,neg_zero,add_zero]

theorem rem_split (r x : V p) : A p (S p (B p r x) r) (rem p r x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_add_right,rem,omegaHaarCompletion_pair_difference_right,
        add_comm (B p z (S p (B p r x) r)),add_assoc,neg_add_cancel,add_zero]

theorem ledger (r x : V p) (hr : B p r r = 𝟙) :
    B p r x*B p r x + B p (rem p r x) (rem p r x) = B p x x := by
    have hh := congrArg (fun z => B p z z) (rem_split p r x)
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hr,mul_one,
        omegaHaarCompletion_pair_scale_left,rem_read p r x hr,mul_zero,add_zero,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (rem p r x) r,
        rem_read p r x hr,mul_zero,zero_add] at hh
    exact hh

theorem two_axis_ledger (r f x : V p) (hr : B p r r = 𝟙)
    (hf : B p f f = 𝟙) (ho : B p f r = 𝟘) :
    (B p r x*B p r x + B p f x*B p f x) +
        B p (rem p f (rem p r x)) (rem p f (rem p r x)) = B p x x := by
    have hh := ledger p f (rem p r x) hf
    rw [rem_other p r f x ho] at hh
    rw [add_assoc,hh,ledger p r x hr]

theorem retention_bound (r h f : V p) (T : V p → V p)
    (pair : ∀ x y, B p (T x) (T y) = B p x y)
    (hr : B p r r = 𝟙) (hh : B p h h = 𝟙) (hf : B p f f = 𝟙)
    (ho : B p f h = 𝟘) :
    B p h (T r)*B p h (T r) + B p f (T r)*B p f (T r) ≤ 𝟙 := by
    have he := two_axis_ledger p h f (T r) hh hf ho
    rw [pair,hr] at he
    have hn := omegaHaarCompletion_pair_nonneg p (rem p f (rem p h (T r)))
    have hb := TreeR.add_le_add_left (B p h (T r)*B p h (T r)+B p f (T r)*B p f (T r)) hn
    rw [add_zero,he] at hb
    exact hb

theorem full_retention_silent (r h f : V p) (T : V p → V p)
    (pair : ∀ x y, B p (T x) (T y) = B p x y)
    (hr : B p r r = 𝟙) (hh : B p h h = 𝟙) (hf : B p f f = 𝟙)
    (ho : B p f h = 𝟘) (keep : B p h (T r)*B p h (T r) = 𝟙) :
    B p f (T r) = 𝟘 := by
    have hb := retention_bound p r h f T pair hr hh hf ho
    rw [keep] at hb
    have hz := TreeR.add_le_add_left (-(𝟙 : F)) hb
    rw [← add_assoc,neg_add_cancel,zero_add] at hz
    have hp := c109_mul_self_nonneg (B p f (T r))
    have he := TreeR.le_antisymm hz hp
    exact TreeR.eq_of_not_not_eq (fun hn => TreeR.mul_ne_zero' hn hn he)

theorem feedback_cost (r h f : V p) (T : V p → V p)
    (pair : ∀ x y, B p (T x) (T y) = B p x y)
    (hr : B p r r = 𝟙) (hh : B p h h = 𝟙) (hf : B p f f = 𝟙)
    (ho : B p f h = 𝟘) (feed : 𝟘 < B p f (T r)*B p f (T r)) :
    B p h (T r)*B p h (T r) < 𝟙 := by
    have hb := retention_bound p r h f T pair hr hh hf ho
    have hs := TreeR.add_lt_add_right (B p h (T r)*B p h (T r)) feed
    rw [zero_add,add_comm (B p f (T r)*B p f (T r))] at hs
    exact TreeR.lt_of_lt_of_le hs hb

theorem full_retention_no_edit (r h f : V p) (T : V p → V p)
    (pair : ∀ x y, B p (T x) (T y) = B p x y)
    (add : ∀ x y, T (A p x y) = A p (T x) (T y))
    (scale : ∀ t x, T (S p t x) = S p t (T x))
    (hr : B p r r = 𝟙) (hh : B p h h = 𝟙) (hf : B p f f = 𝟙)
    (ho : B p f h = 𝟘) (keep : B p h (T r)*B p h (T r) = 𝟙)
    (t : F) (z : V p) :
    B p f (T (A p z (S p t r))) = B p f (T z) := by
    rw [add,scale,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        full_retention_silent p r h f T pair hr hh hf ho keep,mul_zero,add_zero]

theorem unit_on_axis (r x : V p) (hr : B p r r = 𝟙) (hx : B p x x = 𝟙)
    (read : B p r x = 𝟙) : x = r := by
    have hh := ledger p r x hr
    rw [read,hx,mul_one] at hh
    have he := congrArg (fun t : F => -(𝟙 : F)+t) hh
    rw [← add_assoc,neg_add_cancel,zero_add] at he
    have hz := (omegaHaarCompletion_pair_definite p _).1 he
    have hs := rem_split p r x
    rw [hz,read,omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero] at hs
    exact hs.symm

theorem full_return_state (c : CNNA.PaperFO6Concurrent.Ports) (b : TreeN) :
    CNNA.ClosedReturn.round p c b (CNNA.ClosedReturn.prep p c (cl104Beta b) (cl104A b)) =
        ffLateralOut p c.g.first (TreeN.succ o) := by
    have h := CNNA.ClosedReturn.unit_dark_then_return p c b
    apply unit_on_axis p _ _ (cl104_gVV p c.g.first _)
    · rw [CNNA.ClosedReturn.round_pair]
      exact h.1
    · exact h.2.1

theorem component_ledger (y z : V p) (ho : B p y z = 𝟘) :
    B p (A p y z) (A p y z) = B p y y + B p z z := by
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,ho,omegaHaarCompletion_pair_comm p z y,ho,
        add_zero,zero_add]

theorem retained_component (r y z : V p) (T : V p → V p)
    (pair : ∀ x w, B p (T x) (T w) = B p x w)
    (split : T r = A p y z) (orth : B p y z = 𝟘) (keep : B p y y = B p r r) :
    T r = y := by
    have hh := pair r r
    rw [split,component_ledger p y z orth,keep] at hh
    have he := congrArg (fun t : F => -(B p r r)+t) hh
    rw [← add_assoc,neg_add_cancel,zero_add] at he
    have hz := (omegaHaarCompletion_pair_definite p z).1 he
    rw [split,hz,omegaHaarCompletion_add_zero]

theorem component_no_edit (r y z f : V p) (T : V p → V p)
    (pair : ∀ x w, B p (T x) (T w) = B p x w)
    (add : ∀ x w, T (A p x w) = A p (T x) (T w))
    (scale : ∀ t x, T (S p t x) = S p t (T x))
    (split : T r = A p y z) (orth : B p y z = 𝟘) (keep : B p y y = B p r r)
    (other : B p f y = 𝟘) (t : F) (x : V p) :
    B p f (T (A p x (S p t r))) = B p f (T x) := by
    rw [add,scale,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        retained_component p r y z T pair split orth keep,other,mul_zero,add_zero]

end CNNA.RetentionFeedback
