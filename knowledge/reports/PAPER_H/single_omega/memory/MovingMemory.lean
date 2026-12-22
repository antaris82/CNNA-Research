import Phase3_0105.Memory
import Rootless_Global.G707HaarDirectedResponseConvergence
import Phase3_0010.PresentedClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.MovingMemory
open Energy

abbrev Cut := OmegaHaarAnchorIndex
abbrev Schedule := TreeN → Cut

variable (p : OmegaNode TreeN.zero)

local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "A" => omegaHaarCompletion_add p
local notation "Z" => omegaHaarCompletion_zero p
local notation "D" => omegaHaarCompletion_difference p
local notation "E" => omegaHaarCompletion_energy p
local notation "B" => omegaHaarCompletion_pair p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Q" => omegaHaarCompletion_residual p
local notation "R" => omegaHaarCompletion_reflection p
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "δ" => (fun k : TreeN => TreeR.ofQ (eps (K := QStar) k))

theorem reflect_add (b : Cut) (x y : H) :
    R b (A x y) = A (R b x) (R b y) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← omegaHaarCompletion_reflection_selfAdjoint, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_reflection_selfAdjoint,
    omegaHaarCompletion_reflection_selfAdjoint]

theorem reflect_difference (b : Cut) (x y : H) :
    R b (D x y) = D (R b x) (R b y) :=
  r165SelfAdjoint_difference p _ (omegaHaarCompletion_reflection_selfAdjoint p b) x y

theorem difference_of_sum (x y : H) : D (A x y) x = y := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_add_right,
    add_right_comm, add_neg_cancel, zero_add]

theorem sum_of_difference (x y : H) : A (D x y) y = x := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_difference_right,
    add_assoc, neg_add_cancel, add_zero]

variable (b a : Schedule)

def orbit (x : H) : TreeN → H
  | [] => x
  | _ :: n => R (b n) (orbit x n)

def seen (x : H) (n : TreeN) : H := P (a n) (orbit p b x n)

def hidden (x : H) : TreeN → H
  | [] => x
  | _ :: n => Q (a (s n)) (R (b n) (hidden x n))

def feed (v : TreeN → H) : TreeN → H
  | [] => Z
  | _ :: n => Q (a (s n)) (R (b n) (A (v n) (feed v n)))

def source (y : H) (n : TreeN) : H :=
  P (a (s n)) (R (b n) (hidden p b a y n))

def lag (v : TreeN → H) (n : TreeN) : H :=
  P (a (s n)) (R (b n) (feed p b a v n))

def predict (v : TreeN → H) (n : TreeN) : H :=
  A (P (a (s n)) (R (b n) (v n))) (lag p b a v n)

def solves (x : H) (v : TreeN → H) : Prop :=
  v o = P (a o) x ∧
  ∀ n, v (s n) = A (predict p b a v n) (source p b a (Q (a o) x) n)

def returns (y : H) : TreeN → TreeR QStar
  | [] => 𝟘
  | _ :: n => returns y n + E (source p b a y n)

theorem orbit_energy (x : H) (n : TreeN) : E (orbit p b x n) = E x := by
  induction n with
  | nil => rfl
  | cons _ n ih => rw [orbit, omegaHaarCompletion_reflection_energy, ih]

theorem orbit_difference (x y : H) (n : TreeN) :
    D (orbit p b x n) (orbit p b y n) = orbit p b (D x y) n := by
  induction n with
  | nil => rfl
  | cons _ n ih => rw [orbit, orbit, ← reflect_difference, ih, orbit]

theorem distance_fixed (x y : H) (n : TreeN) :
    E (D (orbit p b x n) (orbit p b y n)) = E (D x y) := by
  rw [orbit_difference, orbit_energy]

theorem history_split (x : H) (n : TreeN) :
    orbit p b x n =
      A (A (seen p b a x n) (feed p b a (seen p b a x) n))
        (hidden p b a (Q (a o) x) n) := by
  induction n with
  | nil =>
    change x = A (A (P (a o) x) Z) (Q (a o) x)
    rw [omegaHaarCompletion_add_zero, omegaHaarCompletion_residual_decompose]
  | cons u n ih =>
    cases u
    let V := seen p b a x
    let W := A (V n) (feed p b a V n)
    let Y := hidden p b a (Q (a o) x) n
    change R (b n) (orbit p b x n) =
      A (A (P (a (s n)) (R (b n) (orbit p b x n))) (Q (a (s n)) (R (b n) W)))
        (Q (a (s n)) (R (b n) Y))
    have step : R (b n) (orbit p b x n) = A (R (b n) W) (R (b n) Y) :=
      (congrArg (R (b n)) ih).trans (reflect_add p (b n) W Y)
    rw [omegaHaarCompletion_add_assoc, ← cnnaMemory_residual_add, ← step,
      omegaHaarCompletion_residual_decompose]

theorem exact_eliminate (x : H) (n : TreeN) :
    Q (a n) (orbit p b x n) =
      A (feed p b a (seen p b a x) n) (hidden p b a (Q (a o) x) n) := by
  have hh := history_split p b a x n
  rw [omegaHaarCompletion_add_assoc] at hh
  change D (orbit p b x n) (seen p b a x n) = _
  exact (congrArg (fun z => D z (seen p b a x n)) hh).trans (difference_of_sum p _ _)

theorem visible_equation (x : H) : solves p b a x (seen p b a x) := by
  refine ⟨rfl, ?_⟩
  intro n
  change P (a (s n)) (R (b n) (orbit p b x n)) = _
  rw [history_split p b a x n, reflect_add, reflect_add, omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_add]
  rfl

theorem reconstruct (x : H) (v : TreeN → H) (h : solves p b a x v) (n : TreeN) :
    A (A (v n) (feed p b a v n)) (hidden p b a (Q (a o) x) n) = orbit p b x n := by
  induction n with
  | nil =>
    change A (A (v o) Z) (Q (a o) x) = x
    rw [h.1, omegaHaarCompletion_add_zero, omegaHaarCompletion_residual_decompose]
  | cons u n ih =>
    cases u
    let W := A (v n) (feed p b a v n)
    let Y := hidden p b a (Q (a o) x) n
    have step : A (R (b n) W) (R (b n) Y) = R (b n) (orbit p b x n) :=
      (reflect_add p (b n) W Y).symm.trans (congrArg (R (b n)) ih)
    have hp : predict p b a v n = P (a (s n)) (R (b n) W) := by
      unfold W
      rw [reflect_add, omegaHaarCompletion_reminimize_add]
      rfl
    change A (A (v (s n)) (Q (a (s n)) (R (b n) W))) (Q (a (s n)) (R (b n) Y)) =
      R (b n) (orbit p b x n)
    rw [h.2, hp, omegaHaarCompletion_add_assoc, ← cnnaMemory_residual_add]
    change A (A (P (a (s n)) (R (b n) W)) (P (a (s n)) (R (b n) Y))) _ = _
    rw [← omegaHaarCompletion_reminimize_add, step, omegaHaarCompletion_residual_decompose]

theorem unique_read (x : H) (v : TreeN → H) :
    solves p b a x v ↔ v = seen p b a x := by
  constructor
  · intro h
    funext j
    cases j with
    | nil => exact h.1
    | cons u n =>
      cases u
      change v (s n) = seen p b a x (s n)
      rw [h.2 n]
      change _ = P (a (s n)) (R (b n) (orbit p b x n))
      rw [← reconstruct p b a x v h n, reflect_add, reflect_add,
        omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_add]
      rfl
  · intro h
    rw [h]
    exact visible_equation p b a x

theorem budget (y : H) (n : TreeN) :
    returns p b a y n + E (hidden p b a y n) = E y := by
  induction n with
  | nil => exact zero_add _
  | cons _ n ih =>
    rw [returns, hidden, add_assoc]
    unfold source
    rw [← omegaHaarCompletion_reminimize_pythagoras, omegaHaarCompletion_reflection_energy, ih]

theorem return_le (y : H) (n : TreeN) : returns p b a y n ≤ E y := by
  have h := TreeR.add_le_add_left (returns p b a y n) (omegaHaarCompletion_energy_nonneg p (hidden p b a y n))
  rw [add_zero, budget] at h
  exact h

theorem visible_error (x y : H) (n : TreeN) :
    E (D (seen p b a x n) (seen p b a y n)) ≤ E (D x y) := by
  unfold seen
  rw [← omegaHaarCompletion_reminimize_difference]
  exact TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p _ _)
    (by rw [distance_fixed]; exact TreeR.le_refl _)

theorem prediction_error (x : H) (n : TreeN) :
    D (seen p b a x (s n)) (predict p b a (seen p b a x) n) =
      source p b a (Q (a o) x) n := by
  rw [(visible_equation p b a x).2 n, difference_of_sum]

def innovations (x : H) : TreeN → TreeR QStar
  | [] => 𝟘
  | _ :: n => innovations x n + E (D (seen p b a x (s n)) (predict p b a (seen p b a x) n))

theorem innovation_sum (x : H) (n : TreeN) :
    innovations p b a x n = returns p b a (Q (a o) x) n := by
  induction n with
  | nil => rfl
  | cons _ n ih => rw [innovations, returns, ih, prediction_error]

theorem innovation_balance (x : H) (n : TreeN) :
    innovations p b a x n + E (hidden p b a (Q (a o) x) n) = E (Q (a o) x) := by
  rw [innovation_sum, budget]

theorem initial_uniform (x : H) (k : TreeN) :
    ∃ c : Cut, ∀ b a : Schedule, OmegaHaarAnchorLE c (a o) → ∀ n : TreeN,
      innovations p b a x n ≤ δ k ∧
      E (D (seen p b a x n) (seen p b a (P (a o) x) n)) ≤ δ k := by
  obtain ⟨c, hc⟩ := r185Directed_response_energy p x k
  refine ⟨c, fun u d hd n => ?_⟩
  rw [innovation_sum]
  exact ⟨TreeR.le_trans (return_le p u d _ n) (hc _ hd),
    TreeR.le_trans (visible_error p u d _ _ n) (hc _ hd)⟩

theorem nested_reflection (u d : Cut) (h : OmegaHaarAnchorLE u d) (x : H) :
    P d (R u x) = R u (P d x) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_nested_up p u d h,
    omegaHaarCompletion_reminimize_nested_down p u d h]

theorem enclosed (d : Cut) (n : TreeN) (hb : ∀ j, TreeN.PathLT j n → OmegaHaarAnchorLE (b j) d)
    (x : H) : orbit p b (P d x) n = P d (orbit p b x n) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    have hh : ∀ j, TreeN.PathLT j n → OmegaHaarAnchorLE (b j) d :=
      fun j hj => hb j (TreeN.lt_of_lt_of_le hj (TreeN.le_succ n))
    rw [orbit, orbit, ih hh, nested_reflection p (b n) d (hb n (TreeN.lt_succ_self n))]

theorem enclosed_error (d : Cut) (n : TreeN) (hb : ∀ j, TreeN.PathLT j n → OmegaHaarAnchorLE (b j) d)
    (x : H) : E (Q d (orbit p b x n)) = E (Q d x) := by
  change E (D (orbit p b x n) (P d (orbit p b x n))) = _
  rw [← enclosed p b d n hb, distance_fixed]
  rfl

theorem finite_upper (n : TreeN) :
    ∃ d : Cut, ∀ j, TreeN.PathLE j n → OmegaHaarAnchorLE (a j) d := by
  induction n with
  | nil =>
    refine ⟨a o, fun j hj => ?_⟩
    rw [TreeN.le_antisymm hj (TreeN.zero_le j)]
    exact omegaHaarAnchorLE_refl _
  | cons u n ih =>
    cases u
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hcd, hd⟩ := omegaHaarAnchorLE_common c (a (s n))
    refine ⟨d, fun j hj => ?_⟩
    rcases TreeN.eq_or_lt_of_le hj with he | hl
    · rw [he]
      exact hd
    · exact omegaHaarAnchorLE_trans _ _ _ (hc j (TreeN.le_of_lt_succ hl)) hcd

theorem exact_window (n : TreeN) :
    ∃ c : Cut, ∀ d, OmegaHaarAnchorLE c d → ∀ j, TreeN.PathLE j n → ∀ x : H,
      seen p b a (P d x) j = seen p b a x j ∧
      E (Q d (orbit p b x j)) = E (Q d x) := by
  obtain ⟨u, hu⟩ := finite_upper a n
  obtain ⟨v, hv⟩ := finite_upper b n
  obtain ⟨c, huc, hvc⟩ := omegaHaarAnchorLE_common u v
  refine ⟨c, fun d hd j hj x => ?_⟩
  have ha := omegaHaarAnchorLE_trans _ _ _ (hu j hj) (omegaHaarAnchorLE_trans _ _ _ huc hd)
  have hb : ∀ i, TreeN.PathLT i j → OmegaHaarAnchorLE (b i) d :=
    fun i hi => omegaHaarAnchorLE_trans _ _ _ (hv i (TreeN.le_trans (TreeN.le_of_lt hi) hj))
      (omegaHaarAnchorLE_trans _ _ _ hvc hd)
  refine ⟨?_, enclosed_error p b d j hb x⟩
  unfold seen
  rw [enclosed p b d j hb, omegaHaarCompletion_reminimize_nested_down p _ d ha]

local notation "dist" => r73HaarSqDist p
local notation "Strong" => OmegaHaarCompletionConverges p

def Exhausts (d : Schedule) : Prop :=
  ∀ c : Cut, ∃ N : TreeN, ∀ n, TreeN.PathLE N n → OmegaHaarAnchorLE c (d n)

def Close (u v : TreeN → H) : Prop :=
  ∀ k : TreeN, ∃ N : TreeN, ∀ n, TreeN.PathLE N n → dist (u n) (v n) ≤ δ k

theorem dyadic_add (k : TreeN) : δ (s k) + δ (s k) = δ k := by
  change TreeR.ofQ (eps (K := QStar) (s k)) + TreeR.ofQ (eps (K := QStar) (s k)) = _
  rw [← TreeR.ofQ_add, eps_succ_add]

theorem two_small (k : TreeN) {x y : TreeR QStar} (hx : x ≤ δ (s (s k))) (hy : y ≤ δ (s (s k))) :
    omegaRealTwo * x + omegaRealTwo * y ≤ δ k := by
  rw [omegaRealTwo_mul_eq_add, omegaRealTwo_mul_eq_add]
  have h := TreeR.add_le_add (TreeR.add_le_add hx hx) (TreeR.add_le_add hy hy)
  rw [dyadic_add, dyadic_add] at h
  exact h

theorem close_symm {u v : TreeN → H} (h : Close p u v) : Close p v u := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  rw [p3g_sqdist_symm]
  exact hN n hn

theorem strong_transport {u v : TreeN → H} {L : H} (hu : Strong u L) (h : Close p u v) :
    Strong v L := by
  apply (r73_haarConverges_iff_sqDist p _ _).mpr
  intro k
  obtain ⟨N, hN⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hu (s (s k))
  obtain ⟨M, hM⟩ := h (s (s k))
  refine ⟨TreeN.maxN N M, fun n hn => ?_⟩
  exact TreeR.le_trans (p3j_sqdist_triangle_bound p L (u n) (v n))
    (two_small k (hN n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn))
      (hM n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)))

theorem exhaust_error (d : Schedule) (hd : Exhausts d) (x : H) (k : TreeN) :
    ∃ N, ∀ n, TreeN.PathLE N n → E (Q (d n) x) ≤ δ k := by
  obtain ⟨c, hc⟩ := r185Directed_response_energy p x k
  obtain ⟨N, hN⟩ := hd c
  exact ⟨N, fun n hn => hc _ (hN n hn)⟩

theorem moving_projection {u : TreeN → H} {L : H} (d : Schedule) (hd : Exhausts d)
    (hu : Strong u L) : Strong (fun n => P (d n) (u n)) L := by
  apply (r73_haarConverges_iff_sqDist p _ _).mpr
  intro k
  obtain ⟨N, hN⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hu (s k)
  obtain ⟨M, hM⟩ := exhaust_error p d hd L (s k)
  refine ⟨TreeN.maxN N M, fun n hn => ?_⟩
  change E (D L (P (d n) (u n))) ≤ δ k
  rw [p3b_projection_error_split p (P (d n)) (omegaHaarCompletion_reminimize_selfAdjoint p (d n))
    (omegaHaarCompletion_reminimize_idem p (d n))]
  have h₁ := TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p (d n) (D L (u n)))
    (hN n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn))
  have h₂ := hM n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)
  have h := TreeR.add_le_add h₁ h₂
  rw [dyadic_add] at h
  exact h

variable (f : TreeN → Schedule) (t : TreeN → TreeN) (d e : Schedule) (x : OmegaHaarNamedEnergyCompletion p)

def full (n : TreeN) : H := orbit p (f n) x (t n)

def prepared (n : TreeN) : H := orbit p (f n) (P (d n) x) (t n)

def window (n : TreeN) : H := P (e n) (prepared p f t d x n)

theorem input_close (hd : Exhausts d) : Close p (full p f t x) (prepared p f t d x) := by
  intro k
  obtain ⟨N, hN⟩ := exhaust_error p d hd x k
  refine ⟨N, fun n hn => ?_⟩
  unfold full prepared r73HaarSqDist
  rw [distance_fixed]
  exact hN n hn

theorem full_energy (n : TreeN) : E (full p f t x n) = E x :=
  orbit_energy p (f n) x (t n)

theorem split_loss (n : TreeN) :
    E (window p f t d e x n) +
      (E (Q (e n) (prepared p f t d x n)) + E (Q (d n) x)) = E x := by
  rw [← add_assoc]
  unfold window
  rw [← omegaHaarCompletion_reminimize_pythagoras]
  unfold prepared
  rw [orbit_energy, ← omegaHaarCompletion_reminimize_pythagoras]

theorem distance_loss (n : TreeN) :
    dist (full p f t x n) (window p f t d e x n) ≤
      omegaRealTwo * (E (Q (e n) (prepared p f t d x n)) + E (Q (d n) x)) := by
  have h := p3j_sqdist_triangle_bound p (full p f t x n) (prepared p f t d x n) (window p f t d e x n)
  rw [add_comm, ← left_distrib] at h
  have h₁ : dist (full p f t x n) (prepared p f t d x n) = E (Q (d n) x) :=
    distance_fixed p (f n) x (P (d n) x) (t n)
  rw [h₁] at h
  exact h

theorem lossless_reverse {L : H} (hw : Strong (window p f t d e x) L) (hl : E L = E x) :
    Strong (full p f t x) L := by
  apply strong_transport p hw
  apply close_symm
  intro k
  have he := p3g_strong_energy_converges p _ _ hw
  rw [hl] at he
  obtain ⟨N, hN⟩ := he (s k)
  refine ⟨N, fun n hn => ?_⟩
  let W := E (window p f t d e x n)
  let r := E (Q (e n) (prepared p f t d x n)) + E (Q (d n) x)
  have hh : W + r ≤ W + δ (s k) :=
    (split_loss p f t d e x n) ▸ (hN n hn).2
  have hr := TreeR.add_le_add_left (-W) hh
  rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at hr
  apply TreeR.le_trans (distance_loss p f t d e x n)
  rw [omegaRealTwo_mul_eq_add]
  have hd := TreeR.add_le_add hr hr
  rw [dyadic_add] at hd
  exact hd

theorem joint_limit_iff (hd : Exhausts d) (he : Exhausts e) (L : H) :
    Strong (full p f t x) L ↔ Strong (window p f t d e x) L ∧ E L = E x := by
  constructor
  · intro hu
    have hw := strong_transport p hu (input_close p f t d x hd)
    refine ⟨moving_projection p e he hw, ?_⟩
    have hh := p3g_strong_energy_converges p _ _ hu
    have hc : (fun n => E (full p f t x n)) = (fun _ => E x) :=
      funext (full_energy p f t x)
    rw [hc] at hh
    exact TreeR.limit_unique hh (omegaRealConverges_constant _)
  · intro h
    exact lossless_reverse p f t d e x h.1 h.2

theorem reflect_zero (u : Cut) : R u Z = Z := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_zero, omegaHaarCompletion_scale_zeroVector]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem residual_projected (u : Cut) (y : H) : Q u (P u y) = Z :=
  (omegaHaarCompletion_difference_zero_iff p _ _).mpr (omegaHaarCompletion_reminimize_idem p u y).symm

theorem hidden_zero (n : TreeN) : hidden p b a Z n = Z := by
  induction n with
  | nil => rfl
  | cons _ n ih =>
    rw [hidden, ih, reflect_zero]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr (omegaHaarCompletion_reminimize_zero p _).symm

theorem source_zero (n : TreeN) : source p b a Z n = Z := by
  unfold source
  rw [hidden_zero, reflect_zero, omegaHaarCompletion_reminimize_zero]

def unforced (y : H) (v : TreeN → H) : Prop :=
  v o = P (a o) y ∧ ∀ n, v (s n) = predict p b a v n

theorem unforced_iff (v : TreeN → H) :
    unforced p b a x v ↔ v = seen p b a (P (a o) x) := by
  rw [← unique_read]
  unfold unforced solves
  rw [omegaHaarCompletion_reminimize_idem, residual_projected]
  constructor
  · intro h
    refine ⟨h.1, fun n => ?_⟩
    rw [source_zero, omegaHaarCompletion_add_zero, h.2]
  · intro h
    refine ⟨h.1, fun n => ?_⟩
    rw [h.2, source_zero, omegaHaarCompletion_add_zero]

theorem silent_iff :
    seen p b a x = seen p b a (P (a o) x) ↔
      ∀ n, source p b a (Q (a o) x) n = Z := by
  rw [← unforced_iff]
  constructor
  · intro h n
    rw [← prediction_error, h.2]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  · intro h
    refine ⟨rfl, fun n => ?_⟩
    rw [(visible_equation p b a x).2 n, h, omegaHaarCompletion_add_zero]

theorem exact_reduced_limit (aSeq : TreeN → Schedule) (v : TreeN → TreeN → H)
    (hu : ∀ n, unforced p (f n) (aSeq n) x (v n))
    (hi : Exhausts (fun n => aSeq n o)) (ho : Exhausts (fun n => aSeq n (t n))) (L : H) :
    Strong (full p f t x) L ↔ Strong (fun n => v n (t n)) L ∧ E L = E x := by
  have hw : (fun n => v n (t n)) =
      window p f t (fun n => aSeq n o) (fun n => aSeq n (t n)) x := by
    funext n
    rw [(unforced_iff p (f n) (aSeq n) x (v n)).mp (hu n)]
    rfl
  rw [hw]
  exact joint_limit_iff p f t _ _ x hi ho L

end LocalStar.Rootless.MovingMemory
