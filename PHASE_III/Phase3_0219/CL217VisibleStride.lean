import Phase3_0219.CL217RegionalRigidity
-- CL-217 (claim 8979821f1a494eeca003083b2bdc8f4d): accepted candidate file candidates/CL-217/8979821f1a494eeca003083b2bdc8f4d/VisibleStrideDraft.lean, body verbatim; integrated as native module Phase3_0219.CL217VisibleStride; import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.VisibleStride

open RegionalRigidity

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "I" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize p
local notation "R" => omegaHaarCompletion_reflection p
local notation "W" => omegaHaarCompletion_responseStep p
local notation "U" => omegaHaarCompletion_responseIterate p
local notation "S" => omegaHaarCompletion_scale p
local notation "D" => omegaHaarCompletion_difference p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "s" => TreeN.succ
local notation "t" => omegaRealTwo

def coeffPair (z : F) (n : TreeN) : F × F :=
  UnaryPath.iterate (fun r : F × F => (r.2, z*r.2 + -r.1)) n (𝟘,𝟙)

def coeff (z : F) (n : TreeN) : F := (coeffPair z n).2

theorem coeff_zero (z : F) : coeff z TreeN.zero = 𝟙 := rfl

theorem coeff_one (z : F) : coeff z TreeN.one = z := by
  change z*𝟙 + -𝟘 = z
  rw [mul_one, neg_zero, add_zero]

theorem coeff_next (z : F) (n : TreeN) :
    coeff z (s (s n)) = z*coeff z (s n) + -coeff z n := rfl

def slope (l : F) : F := t*l + -𝟙

theorem same_input (a d : I) (l : F) (v : H) (hv : OmegaHaarAngleMode p a d l v) :
    P a (R d v) = P a (S (slope l) v) := by
  have hp := p3cy_angle_step_projected p a d l v hv
  unfold omegaHaarCompletion_responseStep at hp
  rw [omegaHaarCompletion_reminimize_reflection] at hp
  rw [omegaHaarCompletion_reminimize_scale, hv.1]
  exact hp

private theorem iterate_difference (a d : I) (n : TreeN) (x y : H) :
    U a d n (D x y) = D (U a d n x) (U a d n y) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  have h (z : H) : B u (U a d n z) = B (U d a n u) z := by
    rw [← omegaHaarCompletion_responseIterate_pair p d a n u (U a d n z),
      omegaHaarCompletion_responseIterate_inverse]
  rw [omegaHaarCompletion_pair_difference_right, h, h, h, omegaHaarCompletion_pair_difference_right]

private theorem initial (a d : I) (l : F) (v : H) (hv : OmegaHaarAngleMode p a d l v) :
    let k := slope l
    let m := 𝟙 + -(k*k)
    twoRead p a d (D (R d v) (S k v)) = (S (m*𝟘) v, S (m*𝟙) v) := by
  let k := slope l
  let y := S k v
  have h1x : P a (W a d (R d v)) = v := by
    unfold omegaHaarCompletion_responseStep
    rw [omegaHaarCompletion_reminimize_reflection, omegaHaarCompletion_reflection_involution, hv.1]
  have h1y : P a (W a d y) = S k y :=
    p3cy_angle_step_projected p a d l y (p3cy_angle_mode_scale p a d l k v hv)
  apply Prod.ext
  · change P a (D (R d v) y) = S ((𝟙 + -(k*k))*𝟘) v
    rw [omegaHaarCompletion_reminimize_difference, mul_zero, omegaHaarCompletion_scale_zero]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr (same_input p a d l v hv)
  · change P a (U a d TreeN.one (D (R d v) y)) = S ((𝟙 + -(k*k))*𝟙) v
    rw [iterate_difference, omegaHaarCompletion_reminimize_difference, mul_one]
    change D (P a (W a d (R d v))) (P a (W a d y)) = _
    rw [h1x, h1y]
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold y
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right, right_distrib,
      one_mul, neg_mul, mul_assoc]

private theorem advance (a d : I) (l : F) (v : H) (hv : OmegaHaarAngleMode p a d l v)
    (m u w : F) :
    update p a d (S (m*u) v, S (m*w) v) =
      (S (m*w) v, S (m*((t*slope l)*w + -u)) v) := by
  have hw := p3cy_angle_step_projected p a d l _ (p3cy_angle_mode_scale p a d l (m*w) v hv)
  unfold update
  apply Prod.ext
  · rfl
  · dsimp only
    rw [hw, omegaHaarCompletion_scale_mul, omegaHaarCompletion_scale_mul]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
      left_distrib m, mul_neg, right_distrib, neg_mul,
      mul_left_comm (t * (t*l + -𝟙)) m, slope]

private theorem orbit (a d : I) (l : F) (v : H) (hv : OmegaHaarAngleMode p a d l v)
    (n : TreeN) :
    let k := slope l
    let m := 𝟙 + -(k*k)
    let r := coeffPair (t*k) n
    twoRead p a d (U a d n (D (R d v) (S k v))) = (S (m*r.1) v, S (m*r.2) v) := by
  let k := slope l
  let m := 𝟙 + -(k*k)
  let x := D (R d v) (S k v)
  induction n with
  | nil => exact initial p a d l v hv
  | cons u n ih =>
    cases u
    let r := coeffPair (t*k) n
    change twoRead p a d (W a d (U a d n x)) = (S (m*r.2) v, S (m*((t*k)*r.2 + -r.1)) v)
    change twoRead p a d (U a d n x) = (S (m*r.1) v, S (m*r.2) v) at ih
    rw [one_update, ih]
    exact advance p a d l v hv m r.1 r.2

theorem stride_difference (a d : I) (l : F) (v : H) (hv : OmegaHaarAngleMode p a d l v)
    (n : TreeN) :
    let k := slope l
    D (P a (U a d (s n) (R d v))) (P a (U a d (s n) (S k v))) =
      S ((𝟙 + -(k*k))*coeff (t*k) n) v := by
  let k := slope l
  have he := congrArg Prod.snd (orbit p a d l v hv n)
  change P a (U a d (s n) (D (R d v) (S k v))) = S ((𝟙 + -(k*k))*coeff (t*k) n) v at he
  rw [iterate_difference, omegaHaarCompletion_reminimize_difference] at he
  exact he

theorem stride_obstruction (a d : I) (l : F) (v : H) (hv : OmegaHaarAngleMode p a d l v)
    (hu : E v = 𝟙) (hlo : 𝟘 < l) (hhi : l < 𝟙) (n : TreeN)
    (hc : coeff (t*slope l) n ≠ 𝟘) :
    ¬ ∃ L : H → H, ∀ x, P a (U a d (s n) x) = L (P a x) := by
  let k := slope l
  have hm : 𝟙 + -(k*k) ≠ 𝟘 := by
    intro he
    have hk : 𝟙 = k*k := add_right_cancel (he.trans (add_neg_cancel _).symm)
    apply (angle_obstruction p a d l v hv hu hlo hhi).1
    rw [p3cy_angle_step_projected p a d l v hv, hv.1, omegaHaarCompletion_energy_scale]
    change (k*k)*E v = E v
    rw [← hk, one_mul]
  rintro ⟨L, hL⟩
  have he := stride_difference p a d l v hv n
  dsimp only at he
  rw [hL, hL, same_input p a d l v hv] at he
  have hb := congrArg (B v) he
  rw [omegaHaarCompletion_pair_difference_right, add_neg_cancel, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_self, hu, mul_one] at hb
  exact TreeR.mul_ne_zero' hm hc hb.symm

theorem adjacent_stride (b : TreeN) (c : Child (r248Arity b)) (n : TreeN)
    (hc : coeff (t*slope (ofQ (r249Lambda b (s b) TreeN.one))) n ≠ 𝟘) :
    let a := r249Base p b
    let d := r249Deep p b (s b) [c]
    ¬ ∃ L : H → H, ∀ x, P a (U a d (s n) x) = L (P a x) := by
  have hlo := TreeR.ofQ_lt_ofQ (p3cy_adjacent_angle_strict b c).1
  have hhi := TreeR.ofQ_lt_ofQ (p3cy_adjacent_angle_strict b c).2
  rw [TreeR.ofQ_zero] at hlo
  rw [TreeR.ofQ_one] at hhi
  exact stride_obstruction p _ _ _ _ (p3cy_adjacent_angle_mode p b c)
    (p3cy_adjacent_angle_unit p b c) hlo hhi n hc

end LocalStar.Rootless.VisibleStride
