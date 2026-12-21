import Phase3_0252.CRbb48f6c0OrbitRigidity
import Phase3_0252.CRbb48f6c0FeedbackLaw
import Phase3_0252.CRbb48f6c0DirectionWalk

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.OrbitRigidity
open CNNA.FeedbackLaw CNNA.WeightedPair CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.ResidualGram

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "D" => cl104Pow r

def signal (d e : Bool) : K :=
    (shape b d).1 * (shape b e).1 + (shape b d).2 * (shape b e).2

def weight : K := 𝟙 + -(r*r)

theorem weight_factor : weight b = (q*q)*(𝟙+r) := by
    have hh : q*q = 𝟙 + -r := by
        rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    rw [hh,weight,right_distrib,one_mul,left_distrib,mul_one,neg_mul,
        ← add_assoc,add_assoc 𝟙,add_neg_cancel,add_zero]

theorem weight_ne : weight b ≠ 𝟘 := by
    have hp := DirectionWalk.positive b false
    rw [DirectionWalk.length_sq] at hp
    rw [weight_factor]
    exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b))
        (fun h => TreeR.lt_irrefl _ (h ▸ hp : (𝟘 : K) < 𝟘))

theorem diagonal (d : Bool) : signal b d d = weight b := by
    have hh : q*q+(a*q)*(a*q) = weight b := by
        rw [weight_factor,EmissionBalance.square_factor,left_distrib,mul_one,mul_comm r]
    cases d
    · exact hh
    · exact (add_comm _ _).trans hh

theorem crossed (d e : Bool) (hne : d ≠ e) : signal b d e = (q*q)*(a+a) := by
    have hh : q*(a*q)+(a*q)*q = (q*q)*(a+a) := by
        rw [left_distrib,mul_comm (a*q),mul_assoc q q,mul_comm a q]
    cases d <;> cases e
    · exact False.elim (hne rfl)
    · exact hh
    · exact (add_comm _ _).trans hh
    · exact False.elim (hne rfl)

theorem crossed_gap (d e : Bool) (hne : d ≠ e) :
    signal b d e + contrast b * contrast b = weight b := by
    rw [crossed b d e hne,← diagonal b false]
    let i := PE.var o
    let j := PE.var (s o)
    let w := j + -(i*j)
    exact polyCheck_sound (lookup [a,q]) (show polyCheck
        ((j*j)*(i+i)+w*w) (j*j+(i*j)*(i*j)) = true from by decide +kernel)

theorem signal_injective (d e : Bool) : signal b d e = weight b ↔ d = e := by
    constructor
    · intro he
      by_cases hh : d = e
      · exact hh
      · have hk := crossed_gap b d e hh
        rw [he] at hk
        exact False.elim (TreeR.mul_ne_zero' (contrast_ne b) (contrast_ne b)
            (add_left_cancel (hk.trans (add_zero _).symm)))
    · intro hd
      rw [hd,diagonal]

theorem cross_factor (t : K) (ht : (𝟙+r)*t=𝟙) (d e : Bool) (hne : d ≠ e) :
    weight b * (t*(a+a)) = signal b d e := by
    rw [weight_factor,crossed b d e hne,mul_assoc,← mul_assoc (𝟙+r),ht,one_mul]

theorem compensation (t : K) (ht : (𝟙+r)*t=𝟙) :
    (𝟙 + -(r*r))*(𝟙 + -(t*(a+a))) = contrast b * contrast b := by
    change weight b*(𝟙 + -(t*(a+a))) = _
    have ne : false ≠ true := by intro h; cases h
    rw [left_distrib,mul_one,mul_neg,cross_factor b t ht false true ne]
    exact (congrArg (fun x => x + -signal b false true)
        (crossed_gap b false true ne).symm).trans (by rw [add_right_comm,add_neg_cancel,zero_add])

structure Realizes (f : V p → V p) (m : TreeN → V p) (d : TreeN → Bool) : Prop where
    unit : ∀ i, B p (m i) (m i) = 𝟙
    blank : ∀ i, atOut p c (m i) o = (𝟘,𝟘)
    pair : ∀ x y, B p (f x) (f y) = B p x y
    step : ∀ i, f (m i) = A p (S p r (m (s i))) (write p c o (shape b (d i)))

def Stationary (m : TreeN → V p) : Prop :=
    ∀ i j, B p (m (s i)) (m (s j)) = B p (m i) (m j)

variable {p c b} {f : V p → V p} {m : TreeN → V p} {d : TreeN → Bool}

theorem Realizes.perp (h : Realizes p c b f m d) (i : TreeN) (v : K × K) :
    B p (write p c o v) (m i) = 𝟘 := by
    rw [read_pair,h.blank]
    dsimp only
    rw [mul_zero,mul_zero,add_zero]

theorem Realizes.recurrence (h : Realizes p c b f m d) (i j : TreeN) :
    B p (m i) (m j) = (r*r)*B p (m (s i)) (m (s j)) + signal b (d i) (d j) := by
    rw [← h.pair,h.step,h.step,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p (m (s i)) (write p c _ _),
        h.perp,h.perp,mul_zero,add_zero,zero_add,gram,← mul_assoc]
    rfl

theorem Realizes.ratio (h : Realizes p c b f m d) (hs : Stationary p m) (i j : TreeN) :
    weight b * B p (m i) (m j) = signal b (d i) (d j) := by
    have e := h.recurrence i j
    rw [hs] at e
    rw [weight,right_distrib,one_mul,neg_mul]
    exact (congrArg (fun x => x + -((r*r)*B p (m i) (m j))) e).trans
        (by rw [add_right_comm,add_neg_cancel,zero_add])

theorem Realizes.off_diag (h : Realizes p c b f m d) (hs : Stationary p m)
    (t : K) (ht : (𝟙+r)*t=𝟙) (i j : TreeN) (hne : d i ≠ d j) :
    B p (m i) (m j) = t*(a+a) :=
    TreeR.mul_left_cancel_of_ne (weight_ne b)
        ((h.ratio hs i j).trans (cross_factor b t ht _ _ hne).symm)

theorem Realizes.same_iff (h : Realizes p c b f m d) (hs : Stationary p m) (i j : TreeN) :
    m i = m j ↔ d i = d j := by
    rw [← signal_injective b,← h.ratio hs]
    constructor
    · intro e
      rw [e,h.unit,mul_one]
    · intro e
      exact (RetentionFeedback.unit_on_axis p (m i) (m j) (h.unit i) (h.unit j)
        (TreeR.mul_left_cancel_of_ne (weight_ne b) (e.trans (mul_one _).symm))).symm

theorem Realizes.read_shift (h : Realizes p c b f m d) (hs : Stationary p m) (i j : TreeN) :
    d (s i) = d (s j) ↔ d i = d j := by
    rw [← signal_injective b,← signal_injective b (d i),← h.ratio hs,← h.ratio hs,hs]

theorem binary_step (x y v w : Bool) (hh : w = y ↔ v = x) :
    w = follow (if x = y then false else true) v := by
    cases x <;> cases y <;> cases v <;> cases w <;> first | rfl | contradiction | exact False.elim (by
        first | have e := hh.mp rfl; cases e | have e := hh.mpr rfl; cases e)

theorem Realizes.classify (h : Realizes p c b f m d) (hs : Stationary p m) :
    ∃ weak, d = orders weak (d o) := by
    let weak := if d o = d (s o) then false else true
    refine ⟨weak,?_⟩
    funext n
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        exact (binary_step _ _ _ _ (h.read_shift hs n o)).trans (congrArg (follow weak) ih)

theorem Realizes.bound (h : Realizes p c b f m d) (i j : TreeN) :
    B p (m i) (m j) ≤ 𝟙 ∧ -B p (m i) (m j) ≤ 𝟙 := by
    have hu := RetentionFeedback.ledger p (m i) (m j) (h.unit i)
    have hv := TreeR.add_le_add_left (B p (m i) (m j)*B p (m i) (m j))
        (omegaHaarCompletion_pair_nonneg p (RetentionFeedback.rem p (m i) (m j)))
    rw [add_zero,hu,h.unit] at hv
    exact r67C_abs_le_of_sq_le _ _ (TreeR.le_of_lt TreeR.zero_lt_one) (by rwa [mul_one])

def future (u : TreeN) (d : TreeN → Bool) : TreeN → TreeN → TreeN → K
    | _, _, [] => 𝟘
    | i, j, _::n => signal u (d i) (d j) + ((cl104A u*cl104A u)*(cl104A u*cl104A u))*future u d (s i) (s j) n

theorem Realizes.truncate (h : Realizes p c b f m d) (i j n : TreeN) :
    future b d i j n + (D n*D n)*B p (m (n+i)) (m (n+j)) = B p (m i) (m j) := by
    induction n generalizing i j with
    | nil =>
        change 𝟘 + (D o*D o)*B p (m (o+i)) (m (o+j)) = _
        rw [TreeN.zero_add,TreeN.zero_add,cl104_pow_zero,one_mul,one_mul,zero_add]
    | cons k n ih =>
        cases k
        change signal b (d i) (d j) + (r*r)*future b d (s i) (s j) n +
            (D (s n)*D (s n))*B p (m (s n+i)) (m (s n+j)) = _
        rw [TreeN.succ_add,TreeN.succ_add,← TreeN.add_succ,← TreeN.add_succ n j,
            cl104_pow_succ,EmissionBalance.square_factor r (D n),mul_assoc (r*r),add_assoc,
            ← left_distrib,ih,add_comm]
        exact (h.recurrence i j).symm

theorem Realizes.discounted (h : Realizes p c b f m d) (i j : TreeN) :
    ConvergesTo (future b d i j) (B p (m i) (m j)) := by
    have hd : ConvergesTo (fun n => D n) 𝟘 := fixed_tail_limit b
    have he := TreeR.converges_mul hd hd
    rw [mul_zero] at he
    have hx := converges_bounded_mul_zero _ (fun n => B p (m (n+i)) (m (n+j)))
        he (fun n => h.bound (n+i) (n+j))
    have hg := TreeR.converges_add (omegaRealConverges_constant (B p (m i) (m j)))
        (TreeR.converges_neg hx)
    rw [neg_zero,add_zero] at hg
    have eq : future b d i j = fun n =>
        B p (m i) (m j) + -((D n*D n)*B p (m (n+i)) (m (n+j))) := by
        funext n
        rw [← h.truncate i j n,add_assoc,add_neg_cancel,add_zero]
    rw [eq]
    exact hg

theorem equal_future {e : TreeN → Bool} (i j k l : TreeN)
    (he : ∀ n : TreeN, signal b (d (n+i)) (d (n+j)) = signal b (e (n+k)) (e (n+l))) :
    future b d i j = future b e k l := by
    funext u
    induction u generalizing i j k l with
    | nil => rfl
    | cons h n ih =>
        have hz := he o
        rw [TreeN.zero_add,TreeN.zero_add,TreeN.zero_add,TreeN.zero_add] at hz
        rw [future,future,hz,ih (s i) (s j) (s k) (s l)]
        intro x
        rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,
            ← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add]
        exact he (s x)

theorem Realizes.same_gram {p' : N} {c' : Ports} {f' : V p' → V p'}
    {m' : TreeN → V p'} {d' : TreeN → Bool} (h : Realizes p c b f m d)
    (h' : Realizes p' c' b f' m' d') (i j k l : TreeN)
    (he : ∀ n : TreeN, signal b (d (n+i)) (d (n+j)) = signal b (d' (n+k)) (d' (n+l))) :
    B p (m i) (m j) = B p' (m' k) (m' l) := by
    have hg := h.discounted i j
    rw [equal_future i j k l he] at hg
    exact TreeR.limit_unique hg (h'.discounted k l)

theorem flip_invariant (b : TreeN) (weak v w : Bool) :
    signal b (follow weak v) (follow weak w) = signal b v w := by
    cases weak
    · rfl
    · cases v <;> cases w <;> exact add_comm _ _

theorem Realizes.stationary_iff (h : Realizes p c b f m d) :
    Stationary p m ↔ ∃ weak, d = orders weak (d o) := by
    refine ⟨h.classify,?_⟩
    rintro ⟨weak,hw⟩ i j
    apply h.same_gram h
    intro n
    rw [TreeN.add_succ,TreeN.add_succ,hw]
    exact flip_invariant b weak _ _

theorem Realizes.forced (h : Realizes p c b f m d)
    (t : K) (ht : (𝟙+r)*t=𝟙) (weak : Bool)
    (hw : ∀ n, d (s n) = follow weak (d n)) (i j : TreeN) :
    B p (m i) (m j) = if d i = d j then 𝟙 else t*(a+a) := by
    have hs : Stationary p m := by
        intro u v
        apply h.same_gram h
        intro n
        rw [TreeN.add_succ,TreeN.add_succ,hw,hw,flip_invariant]
    by_cases he : d i = d j
    · rw [ite_eq_left he,(h.same_iff hs i j).mpr he,h.unit]
    · rw [ite_eq_right he]
      exact h.off_diag hs t ht i j he

theorem Realizes.signal_at (h : Realizes p c b f m d) (i : TreeN) :
    atOut p c (f (m i)) o = shape b (d i) := by
    rw [h.step]
    have hb := h.blank (s i)
    have hw := read_write p c o (shape b (d i))
    apply Prod.ext
    · change B p _ _ = _
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          show B p _ _ = 𝟘 from congrArg Prod.fst hb,mul_zero,zero_add]
      exact congrArg Prod.fst hw
    · change B p _ _ = _
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          show B p _ _ = 𝟘 from congrArg Prod.snd hb,mul_zero,zero_add]
      exact congrArg Prod.snd hw

theorem Realizes.next (h : Realizes p c b f m d) {i j : TreeN} (he : m i = m j) :
    d i = d j ∧ m (s i) = m (s j) := by
    have hw := h.signal_at i
    rw [he,h.signal_at] at hw
    have hd : d i = d j := by
        apply (signal_injective b _ _).mp
        unfold signal
        rw [hw]
        exact diagonal b (d i)
    refine ⟨hd,?_⟩
    have hh := h.step i
    rw [he,h.step,hd] at hh
    apply omegaHaarCompletion_pair_ext p
    intro x
    have hk := congrArg (B p x) hh
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at hk
    have hr : r ≠ 𝟘 := by
        intro e
        have hp : 𝟘 < r := (native_outlet_survival_interval b).1
        rw [e] at hp
        exact TreeR.lt_irrefl _ hp
    exact TreeR.mul_left_cancel_of_ne hr (add_right_cancel hk.symm)

theorem Realizes.future_iff (h : Realizes p c b f m d) (i j : TreeN) :
    m i = m j ↔ ∀ n : TreeN, d (n+i) = d (n+j) := by
    constructor
    · intro he n
      apply (h.next _).1
      induction n with
      | nil =>
          change m (o+i) = m (o+j)
          rw [TreeN.zero_add,TreeN.zero_add,he]
      | cons x n ih =>
          cases x
          change m (s n+i) = m (s n+j)
          rw [TreeN.succ_add,TreeN.succ_add]
          exact (h.next ih).2
    · intro he
      apply RetentionFeedback.unit_on_axis p (m j) (m i) (h.unit j) (h.unit i)
      rw [← h.unit j]
      apply h.same_gram h
      intro n
      rw [he]
end CNNA.ResidualGram
