import Phase3_0100.GlobalCommutant
import Phase3_0024.UnitSign
import Phase3_0101.AnglePersistence
-- CL-217 (claim 8979821f1a494eeca003083b2bdc8f4d): accepted candidate file candidates/CL-217/8979821f1a494eeca003083b2bdc8f4d/RegionalRigidityDraft.lean, body verbatim; integrated as native module Phase3_0219.CL217RegionalRigidity.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.RegionalRigidity

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "I" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize p
local notation "S" => omegaHaarCompletion_scale p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "Z" => omegaHaarCompletion_zero p
local notation "N" => omegaHaarCompletion_neg p

def RegionalPairs (T : H → H) : Prop :=
  ∀ (a : I) (x y : H), B (P a (T x)) (P a (T y)) = B (P a x) (P a y)

def Realizes (T : H → H) (L : I → H → H) : Prop :=
  ∀ (a : I) (x : H), P a (T x) = L a (P a x)

def LocalPairs (L : I → H → H) : Prop :=
  ∀ (a : I) (x y : H), B (L a (P a x)) (L a (P a y)) = B (P a x) (P a y)

theorem read_ext (x y : H) (h : ∀ a, P a x = P a y) : x = y := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply r186AllProjectors_zero p
  intro a
  rw [omegaHaarCompletion_reminimize_difference]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr (h a)

theorem local_unique (L : I → H → H) (T U : H → H)
    (ht : Realizes p T L) (hu : Realizes p U L) (x : H) : T x = U x :=
  read_ext p _ _ (fun a => (ht a x).trans (hu a x).symm)

theorem compatible (L : I → H → H) (T : H → H)
    (ht : Realizes p T L) (a d : I) (h : OmegaHaarAnchorLE a d) (x : H) :
    P a (L d (P d x)) = L a (P a x) := by
  rw [← ht d x, omegaHaarCompletion_reminimize_nested_down p a d h, ht a x]

private theorem pair_zero_eq (x y : H)
    (hx : B x (D x y) = 𝟘) (hy : B y (D x y) = 𝟘) : x = y := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply (omegaHaarCompletion_pair_definite p _).mp
  rw [omegaHaarCompletion_pair_difference_left, hx, hy, neg_zero, add_zero]

theorem projected_fixed_of_energy (a : I) (x : H) (he : E (P a x) = E x) :
    P a x = x := by
  have hp := omegaHaarCompletion_reminimize_pythagoras p a x
  rw [he] at hp
  have hz : E (omegaHaarCompletion_residual p a x) = 𝟘 :=
    add_left_cancel (hp.symm.trans (add_zero _).symm)
  rw [← omegaHaarCompletion_pair_self] at hz
  have hr := omegaHaarCompletion_residual_decompose p a x
  rw [(omegaHaarCompletion_pair_definite p _).mp hz, omegaHaarCompletion_add_zero] at hr
  exact hr

theorem global_add (T : H → H) (h : RegionalPairs p T) (x y : H) :
    T (A x y) = A (T x) (T y) := by
  apply read_ext p
  intro a
  rw [omegaHaarCompletion_reminimize_add]
  have hz (v : H) :
      B (P a (T v)) (D (P a (T (A x y))) (A (P a (T x)) (P a (T y)))) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_add_right,
      h a v (A x y), h a v x, h a v y, omegaHaarCompletion_reminimize_add,
      omegaHaarCompletion_pair_add_right, add_neg_cancel]
  apply pair_zero_eq p _ _ (hz (A x y))
  rw [omegaHaarCompletion_pair_add_left, hz x, hz y, add_zero]

theorem global_scale (T : H → H) (h : RegionalPairs p T) (s : F) (x : H) :
    T (S s x) = S s (T x) := by
  apply read_ext p
  intro a
  rw [omegaHaarCompletion_reminimize_scale]
  have hz (v : H) :
      B (P a (T v)) (D (P a (T (S s x))) (S s (P a (T x)))) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
      h a v (S s x), h a v x, omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_pair_scale_right, add_neg_cancel]
  apply pair_zero_eq p _ _ (hz (S s x))
  rw [omegaHaarCompletion_pair_scale_left, hz x, mul_zero]

theorem same_read (T : H → H) (h : RegionalPairs p T) (a : I) (x y : H)
    (he : P a x = P a y) : P a (T x) = P a (T y) := by
  have hz (v : H) : B (P a (T v)) (D (P a (T x)) (P a (T y))) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right, h a v x, h a v y, he, add_neg_cancel]
  exact pair_zero_eq p _ _ (hz x) (hz y)

theorem full_old_image (T : H → H) (h : RegionalPairs p T) (a d : I)
    (had : OmegaHaarAnchorLE a d) (x : H) :
    P d (T (P a x)) = P a (T x) := by
  have fixed : P a (P d (T (P a x))) = P d (T (P a x)) := by
    apply projected_fixed_of_energy p a
    rw [omegaHaarCompletion_reminimize_nested_down p a d had,
      ← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self,
      h a (P a x) (P a x), h d (P a x) (P a x),
      omegaHaarCompletion_reminimize_idem, omegaHaarCompletion_reminimize_nested_up p a d had]
  rw [← fixed, omegaHaarCompletion_reminimize_nested_down p a d had]
  exact same_read p T h a _ _ (omegaHaarCompletion_reminimize_idem p a x)

theorem commutes (T : H → H) (h : RegionalPairs p T) : R181SectorCommutant p T := by
  intro a x
  apply read_ext p
  intro d
  obtain ⟨s, has, hds⟩ := omegaHaarAnchorLE_common a d
  exact (omegaHaarCompletion_reminimize_nested_down p d s hds _).symm.trans
    (congrArg (P d) (full_old_image p T h a s has x))

theorem common_sign (T : H → H) (h : RegionalPairs p T) :
    (∀ x, T x = x) ∨ (∀ x, T x = N x) := by
  let a : I := ⟨p,TreeN.zero⟩
  let c : Child (r248Arity a.b) := Child.first (TreeN.zero_lt_succ _)
  let v := p3cxEtaAt p a [c]
  let s := p3cxAnchorScalar p T a
  have hv : B v v = 𝟙 := p3cx_eta_at_root_unit p a c
  have hf : P a v = v := p3cx_eta_at_fixed p a [c]
  have hs (x : H) : T x = S s x := p3cx_global_real_commutant_scalar p T
    (commutes p T h) (global_add p T h) (global_scale p T h) x
  have hu := h a v v
  rw [hs v, omegaHaarCompletion_reminimize_scale, hf,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right, hv, mul_one] at hu
  rcases p3x_sq_one_cases s hu with hh | hh
  · left
    intro x
    rw [hs x, hh, omegaHaarCompletion_scale_one]
  · right
    intro x
    rw [hs x, hh, r177Scale_negOne]

theorem family_iff (L : I → H → H) (h : LocalPairs p L) :
    (∃ T, Realizes p T L) ↔
      (∀ a x, L a (P a x) = P a x) ∨ (∀ a x, L a (P a x) = N (P a x)) := by
  constructor
  · rintro ⟨T, ht⟩
    have hh : RegionalPairs p T := by
      intro a x y
      rw [ht a x, ht a y, h a x y]
    rcases common_sign p T hh with hi | hn
    · left
      intro a x
      rw [← ht a x, hi x]
    · right
      intro a x
      rw [← ht a x, hn x, omegaHaarCompletion_reminimize_neg]
  · rintro (hi | hn)
    · exact ⟨fun x => x, fun a x => (hi a x).symm⟩
    · exact ⟨N, fun a x => (omegaHaarCompletion_reminimize_neg p a x).trans (hn a x).symm⟩

local notation "R" => omegaHaarCompletion_reflection p
local notation "W" => omegaHaarCompletion_responseStep p

private theorem twice_lt {x y : TreeR QStar} (h : x < y) : x+x < y+y := by
  have hc := TreeR.add_lt_add_right y h
  rw [add_comm x y] at hc
  exact TreeR.lt_trans (TreeR.add_lt_add_right x h) hc

private theorem strict_angle_loss (l : TreeR QStar) (hl : 𝟘 < l) (hu : l < 𝟙) :
    (omegaRealTwo*l + -𝟙)*(omegaRealTwo*l + -𝟙) ≠ 𝟙 := by
  intro h
  rcases p3x_sq_one_cases _ h with hi | hn
  · have hb := TreeR.add_lt_add_right (-𝟙) (twice_lt hu)
    rw [add_assoc 𝟙 𝟙, add_neg_cancel, add_zero] at hb
    rw [omegaRealTwo, right_distrib, one_mul] at hi
    rw [hi] at hb
    exact TreeR.lt_irrefl _ hb
  · have hb := TreeR.add_lt_add_right (-𝟙) (twice_lt hl)
    rw [add_zero, zero_add] at hb
    rw [omegaRealTwo, right_distrib, one_mul] at hn
    rw [hn] at hb
    exact TreeR.lt_irrefl _ hb

theorem angle_obstruction (a d : I) (l : F) (v : H) (hv : OmegaHaarAngleMode p a d l v)
    (hu : E v = 𝟙) (hlo : 𝟘 < l) (hhi : l < 𝟙) :
    E (P a (W a d v)) ≠ E (P a v) ∧
    ∃ x y, P a x = P a y ∧ P a (W a d x) ≠ P a (W a d y) := by
  let k := omegaRealTwo*l + -𝟙
  have hp := p3cy_angle_step_projected p a d l v hv
  have hk := strict_angle_loss l hlo hhi
  constructor
  · rw [hp, hv.1, omegaHaarCompletion_energy_scale, hu, mul_one]
    exact hk
  · refine ⟨R d v, S k v, ?_, ?_⟩
    · unfold omegaHaarCompletion_responseStep at hp
      rw [omegaHaarCompletion_reminimize_reflection] at hp
      rw [omegaHaarCompletion_reminimize_scale, hv.1]
      exact hp
    · have hq := p3cy_angle_step_projected p a d l (S k v) (p3cy_angle_mode_scale p a d l k v hv)
      rw [hq]
      unfold omegaHaarCompletion_responseStep
      rw [omegaHaarCompletion_reminimize_reflection, omegaHaarCompletion_reflection_involution, hv.1]
      intro he
      have hb := congrArg (B v) he
      rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_self, hu, mul_one] at hb
      exact hk hb.symm

theorem adjacent_obstruction (b : TreeN) (c : Child (r248Arity b)) :
    let a := r249Base p b
    let d := r249Deep p b (TreeN.succ b) [c]
    let v := r249Eta p b [c]
    E (P a (W a d v)) ≠ E (P a v) ∧
    ¬ ∃ L : H → H, ∀ x, P a (W a d x) = L (P a x) := by
  have hp := p3cy_adjacent_angle_strict b c
  have hlo := TreeR.ofQ_lt_ofQ hp.1
  have hhi := TreeR.ofQ_lt_ofQ hp.2
  rw [TreeR.ofQ_zero] at hlo
  rw [TreeR.ofQ_one] at hhi
  obtain ⟨he, x, y, heq, hne⟩ := angle_obstruction p _ _ _ _ (p3cy_adjacent_angle_mode p b c)
    (p3cy_adjacent_angle_unit p b c) hlo hhi
  refine ⟨he, ?_⟩
  rintro ⟨L, hL⟩
  apply hne
  rw [hL x, hL y, heq]

def twoRead (a d : I) (x : H) : H × H := (P a x, P a (W a d x))

def update (a d : I) (r : H × H) : H × H :=
  (r.2, D (S omegaRealTwo (P a (W a d r.2))) r.1)

theorem read_recurrence (a d : I) (x : H) :
    P a (W a d (W a d x)) =
    D (S omegaRealTwo (P a (W a d (P a (W a d x))))) (P a x) := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reminimize_reflection, omegaHaarCompletion_reminimize_reflection,
    omegaHaarCompletion_reminimize_reflection]
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← omegaHaarCompletion_reminimize_selfAdjoint, ← omegaHaarCompletion_reflection_selfAdjoint,
    omegaHaarCompletion_pair_reflection_right, omegaHaarCompletion_reflection_pair,
    omegaHaarCompletion_reflection_selfAdjoint, omegaHaarCompletion_reminimize_selfAdjoint,
    omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right]

theorem one_update (a d : I) (x : H) :
    twoRead p a d (W a d x) = update p a d (twoRead p a d x) :=
  congrArg (fun z => (P a (W a d x), z)) (read_recurrence p a d x)

theorem double_update (a d : I) (x : H) :
    twoRead p a d (W a d (W a d x)) = update p a d (update p a d (twoRead p a d x)) := by
  rw [one_update, one_update]

private theorem adjacent_k_nonzero (b : TreeN) :
    omegaRealTwo*ofQ (r249Lambda b (TreeN.succ b) TreeN.one) + -𝟙 ≠ 𝟘 := by
  have hi := TOField.le_of_lt (r249C_iP_pos b)
  have hsq := TOField.mul_le_mul hi (r249C_iP_le_half b) hi (r249C_iP_le_half b)
  have hm : r249M b ≤ r249P b := by
    change r249M b ≤ 𝟙+r249M b
    rw [add_comm]
    exact TOField.le_add_of_nonneg_right TOField.zero_le_one
  have hp : (𝟘 : QStar) < r249P b := natCast_pos (TreeN.zero_lt_succ _)
  have hr := TOField.mul_le_mul_of_nonneg_right hi hm
  rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hp)] at hr
  have hl : r249Lambda b (TreeN.succ b) TreeN.one ≤ r242HalfQ*r242HalfQ := by
    rw [p3cy_adjacent_lambda_exact]
    have hu := TOField.mul_le_mul_of_nonneg_left (TOField.mul_nonneg hi hi) hr
    rw [mul_one] at hu
    exact TOField.le_trans hu hsq
  have hi2 : r242HalfQ*r242HalfQ + r242HalfQ*r242HalfQ < 𝟙 := by decide +kernel
  have hb := TreeR.ofQ_lt_ofQ (TOField.lt_of_le_of_lt (TOField.add_le_add hl hl) hi2)
  rw [ofQ_add, ofQ_one] at hb
  have hk := TreeR.add_lt_add_right (-𝟙) hb
  rw [add_neg_cancel, ← omegaRealTwo_mul_eq_add] at hk
  intro hz
  rw [hz] at hk
  exact TreeR.lt_irrefl _ hk

theorem adjacent_double_obstruction (b : TreeN) (c : Child (r248Arity b)) :
    let a := r249Base p b
    let d := r249Deep p b (TreeN.succ b) [c]
    ¬ ∃ L : H → H, ∀ x, P a (W a d (W a d x)) = L (P a x) := by
  let a := r249Base p b
  let d := r249Deep p b (TreeN.succ b) [c]
  let v := r249Eta p b [c]
  let l := ofQ (r249Lambda b (TreeN.succ b) (Word.depth [c]))
  let k := omegaRealTwo*l + -𝟙
  let x := R d v
  let y := S k v
  have hv : OmegaHaarAngleMode p a d l v := p3cy_adjacent_angle_mode p b c
  have hu : E v = 𝟙 := p3cy_adjacent_angle_unit p b c
  have hp : P a (W a d v) = y := p3cy_angle_step_projected p a d l v hv
  have hx : P a x = P a y := by
    unfold omegaHaarCompletion_responseStep at hp
    rw [omegaHaarCompletion_reminimize_reflection] at hp
    change P a (R d v) = P a (S k v)
    rw [omegaHaarCompletion_reminimize_scale, hv.1]
    exact hp
  have h1x : P a (W a d x) = v := by
    change P a (R a (R d (R d v))) = v
    rw [omegaHaarCompletion_reminimize_reflection, omegaHaarCompletion_reflection_involution, hv.1]
  have hy : OmegaHaarAngleMode p a d l y := p3cy_angle_mode_scale p a d l k v hv
  have h1y : P a (W a d y) = S k y := p3cy_angle_step_projected p a d l y hy
  have h2y : P a (W a d (S k y)) = S k (S k y) :=
    p3cy_angle_step_projected p a d l _ (p3cy_angle_mode_scale p a d l k y hy)
  have hlo := TreeR.ofQ_lt_ofQ (p3cy_adjacent_angle_strict b c).1
  have hhi := TreeR.ofQ_lt_ofQ (p3cy_adjacent_angle_strict b c).2
  rw [TreeR.ofQ_zero] at hlo
  rw [TreeR.ofQ_one] at hhi
  have hk : k ≠ 𝟘 := adjacent_k_nonzero b
  have ht : omegaRealTwo ≠ 𝟘 := by
    have h := twice_lt (TreeR.zero_lt_one (K := QStar))
    rw [add_zero] at h
    exact r171Positive_ne_zero _ h
  change ¬ ∃ L : H → H, ∀ z, P a (W a d (W a d z)) = L (P a z)
  rintro ⟨L, hL⟩
  have he : P a (W a d (W a d x)) = P a (W a d (W a d y)) :=
    (hL x).trans ((congrArg L hx).trans (hL y).symm)
  rw [read_recurrence, read_recurrence, hx, h1x, h1y, hp, h2y] at he
  have hb := congrArg (B v) he
  dsimp only [y] at hb
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_self, hu, mul_one] at hb
  have hc := TreeR.mul_left_cancel_of_ne ht (add_right_cancel hb)
  exact strict_angle_loss l hlo hhi (TreeR.mul_left_cancel_of_ne hk (hc.symm.trans (mul_one k).symm))

theorem square_id (T : H → H) (h : RegionalPairs p T) (x : H) : T (T x) = x := by
  rcases common_sign p T h with hi | hn
  · rw [hi, hi]
  · rw [hn, hn]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right, neg_neg]

theorem divisible_trivial {Time : Type} (evolution : Time → H → H)
    (half : ∀ t, ∃ s, ∀ x, evolution t x = evolution s (evolution s x))
    (h : ∀ s, RegionalPairs p (evolution s)) (t : Time) (x : H) : evolution t x = x := by
  obtain ⟨s, hs⟩ := half t
  exact (hs x).trans (square_id p _ (h s) x)

end LocalStar.Rootless.RegionalRigidity
