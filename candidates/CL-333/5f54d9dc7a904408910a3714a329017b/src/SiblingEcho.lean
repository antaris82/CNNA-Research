import SiblingSilence
import JointEchoPair

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_unit)
open CNNA.Radiative.SiblingCapture

namespace CNNA.Radiative.SiblingEcho

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "LE" => TreeN.PathLE
local notation "LT" => TreeN.PathLT
variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "L" => mode p g c.l
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "G" => Radiative.step p c b
local notation "O" => Radiative.orbit p c b
local notation "Q" => LoadedContact.pulse p c
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Dark (x : V p) : Prop := ∀ w j, B p (mode p gR w j) x = 𝟘

theorem pulse_dark (r u t : F) (d : TreeN) : Dark p c (Q r u t d) := by
  intro w j
  have h := (omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c c.g.secondIn w d j)
  change B p (mode p gR w j) (ffLateralIn p c.g.second d) = 𝟘 at h
  unfold LoadedContact.pulse
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,loaded_lane_dark,h,mul_zero,add_zero]

theorem orbit_dark (x : V p) (h : Dark p c x) (t : TreeN) : Dark p c (O x t) := by
  induction t with
  | nil => exact h
  | cons z t ih =>
    cases z
    intro w j
    change B p (mode p gR w j) (O x (s t)) = 𝟘
    rw [Radiative.orbit_succ,radiative_lane_read]
    exact ih w j

theorem source_add_mode (x : V p) (w : Child (r248Arity (gR).arity)) (j : TreeN) :
    G (A p x (mode p gR w j)) = A p (G x) (mode p gR w j) := by
  let v := mode p gR w j
  have hctrl : LoadedContact.control p c (A p x v) = LoadedContact.control p c x := by
    unfold LoadedContact.control LoadedContact.pilot slot
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    change (B p (L (s (s o))) x + B p (L (s (s o))) v) * (B p (mode p g c.g.secondOut o) x + B p (mode p g c.g.secondOut o) v) = _
    rw [lane_orth p c c.l w,lane_orth p c c.g.secondOut w,add_zero,add_zero]
    rfl
  let U := r174AmbientRotation p (L o) (cl104U p g c.k) (turn (LoadedContact.control p c x))
  have huv : U v = v := r174AmbientRotation_fixed_of_orthogonal p _ _ _ _
      ((omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c c.l w o j))
      ((omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c c.k w o j))
  unfold Radiative.step Radiative.contact
  rw [hctrl]
  change round p c.toPorts b (U (A p x v)) = A p (round p c.toPorts b (U x)) v
  rw [CNNA.PaperERadar.pair_additive U (fun x y => r174AmbientRotation_pair p _ _ x y (Radiative.frame p c) _ (turn_unit _)),huv]
  rw [CNNA.PaperERadar.pair_additive (round p c.toPorts b) (round_pair p c.toPorts b),round_lane_fixed]

def reflect (d : TreeN) (x : V p) := ffOutletRankReflection p 𝟙 (D p (R d) (J d)) x

def advance (d : TreeN) (x : V p) := ffLateralLimit p gR false (reflect p c d x)

def step (d : TreeN) (x : V p) := advance p c d (G x)

def run (d : TreeN) (x : V p) (t : TreeN) := UnaryPath.iterate (step p c b d) t x

private theorem ij_orth (i j : TreeN) : B p (J i) (R j) = 𝟘 :=
    ff_buffer_arms_orthogonal p (gR).node (gR).arity (gR).inlet (gR).out (fun h => (gR).separate (congrArg Child.idx h.symm)) i j

private theorem j_unit (j : TreeN) : B p (J j) (J j) = 𝟙 := (ff_buffer_arm_gram p (gR).node (gR).arity (gR).inlet).1 j

theorem reflect_pair (d : TreeN) (x y : V p) : B p (reflect p c d x) (reflect p c d y) = B p x y := by
  apply ff_outlet_rank_pair
  apply ff_outlet_matched_reflection
  · rw [out_unit,one_mul]
  · rw [j_unit,out_unit]
  · exact ij_orth p c d d

theorem advance_pair (d : TreeN) (x y : V p) : B p (advance p c d x) (advance p c d y) = B p x y := by
  rw [advance,advance,ff_lateral_limit_pair,reflect_pair]

theorem dark_fixed (d : TreeN) (x : V p) (hx : Dark p c x) : advance p c d x = x := by
  have h : reflect p c d x = x := by
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left]
    change B p (mode p gR (gR).out d) x + -B p (mode p gR (gR).inlet d) x = 𝟘
    rw [hx,hx,neg_zero,add_zero]
  rw [advance,h]
  exact ff_lateral_limit_off_bank p gR false x (fun j => ⟨hx _ _,hx _ _⟩)

theorem step_mode (d : TreeN) (x : V p) (hx : Dark p c x) (w : Child (r248Arity (gR).arity)) (j : TreeN) :
    step p c b d (A p x (mode p gR w j)) = A p (G x) (advance p c d (mode p gR w j)) := by
  rw [step,source_add_mode,CNNA.PaperERadar.pair_additive (advance p c d) (advance_pair p c d),dark_fixed p c d]
  intro w j
  rw [radiative_lane_read]
  exact hx _ _

theorem step_out (d : TreeN) (x : V p) (hx : Dark p c x) (j : TreeN) :
    step p c b d (A p x (R j)) = A p (G x) (advance p c d (R j)) := step_mode p c b d x hx (gR).out j

theorem step_in (d : TreeN) (x : V p) (hx : Dark p c x) (j : TreeN) :
    step p c b d (A p x (J j)) = A p (G x) (advance p c d (J j)) := step_mode p c b d x hx (gR).inlet j

theorem outward_step (d j : TreeN) (h : j ≠ d) : advance p c d (R j) = R (s j) := by
  have he : reflect p c d (R j) = R j := by
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left,out_ne p c d j (Ne.symm h),ij_orth p c d j,neg_zero,add_zero]
  rw [advance,he]
  exact (ff_lateral_limit_arrows p gR j).2.1

theorem bounce_step (d : TreeN) : advance p c (s d) (R (s d)) = J d := by
  have he : reflect p c (s d) (R (s d)) = J (s d) := ff_outlet_matched_swap p 𝟙 _ _ (by rw [out_unit,one_mul]) (ij_orth p c _ _)
  rw [advance,he]
  exact (ff_lateral_limit_arrows p gR d).2.2.1

theorem return_step (d j : TreeN) (h : s j ≠ d) : advance p c d (J (s j)) = J j := by
  have he : reflect p c d (J (s j)) = J (s j) := by
    apply ff_outlet_rank_pass
    have he : B p (J d) (J (s j)) = 𝟘 := (ff_buffer_arm_gram p (gR).node (gR).arity (gR).inlet).2 d (s j) (Ne.symm h)
    rw [omegaHaarCompletion_pair_difference_left,(omegaHaarCompletion_pair_comm _ _ _).trans (ij_orth p c _ _),he,neg_zero,add_zero]
  rw [advance,he]
  exact (ff_lateral_limit_arrows p gR j).2.2.1

theorem outward (d : TreeN) (x : V p) (hx : Dark p c x) {t : TreeN} (ht : LE t d) :
    run p c b d (A p x (R o)) t = A p (O x t) (R t) := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    cases z
    change step p c b d (run p c b d (A p x (R o)) t) = _
    have hp := TreeN.lt_of_succ_le ht
    rw [ih (TreeN.le_of_lt hp),step_out p c b d _ (orbit_dark p c b x hx t),outward_step p c d t (fun h => TreeN.lt_irrefl _ (h ▸ hp))]
    rfl

theorem returning (d : TreeN) (x : V p) (hx : Dark p c x) {t j : TreeN} (h : t+j=d) :
    run p c b (s d) (A p x (R o)) (s (s d)+t) = A p (O x (s (s d)+t)) (J j) := by
  induction t generalizing j with
  | nil =>
    change o+j=d at h
    rw [TreeN.zero_add] at h
    subst j
    change run p c b (s d) (A p x (R o)) (s (s d)+o) = _
    rw [TreeN.add_zero]
    change step p c b (s d) (run p c b (s d) (A p x (R o)) (s d)) = _
    rw [outward p c b (s d) x hx (TreeN.le_refl _),step_out p c b (s d) _ (orbit_dark p c b x hx _),bounce_step]
    change _ = A p (O x (s (s d)+o)) (J d)
    rw [TreeN.add_zero]
    rfl
  | cons z t ih =>
    cases z
    have he : t+s j=d := by rw [TreeN.add_succ,← TreeN.succ_add]; exact h
    have hn : s j ≠ s d := by
      intro e
      have e' := (List.cons.inj e).2
      have hl := TreeN.le_add (s j) t
      rw [TreeN.add_comm,he] at hl
      exact TreeN.not_lt_of_le hl (e' ▸ TreeN.lt_succ_self j)
    change run p c b (s d) (A p x (R o)) (s (s d)+s t) = _
    rw [TreeN.add_succ]
    change step p c b (s d) (run p c b (s d) (A p x (R o)) (s (s d)+t)) = _
    rw [ih he,step_in p c b (s d) _ (orbit_dark p c b x hx _),return_step p c _ _ hn]
    change _ = A p (O x (s (s d)+s t)) (J j)
    rw [TreeN.add_succ]
    rfl

theorem source_read (x : V p) (w : Child (r248Arity (g).arity)) (v : Child (r248Arity (gR).arity)) (i j : TreeN) :
    B p (mode p g w i) (A p x (mode p gR v j)) = B p (mode p g w i) x := by
  rw [omegaHaarCompletion_pair_add_right,lane_orth,add_zero]

theorem outward_no_echo (d : TreeN) (x : V p) (hx : Dark p c x) {t : TreeN} (ht : LE t (s d)) :
    B p (J o) (run p c b (s d) (A p x (R o)) t) = 𝟘 := by
  rw [outward p c b _ x hx ht,omegaHaarCompletion_pair_add_right,ij_orth]
  exact (add_zero _).trans (orbit_dark p c b x hx t (gR).inlet o)

theorem return_read (d : TreeN) (x : V p) (hx : Dark p c x) {t j : TreeN} (h : t+j=d) :
    B p (J o) (run p c b (s d) (A p x (R o)) (s (s d)+t)) = if j=o then 𝟙 else 𝟘 := by
  rw [returning p c b d x hx h,omegaHaarCompletion_pair_add_right]
  have he : B p (J o) (O x (s (s d)+t)) = 𝟘 := orbit_dark p c b x hx _ (gR).inlet o
  rw [he,zero_add]
  split
  · rename_i h
    rw [h,j_unit]
  · rename_i h
    exact (ff_buffer_arm_gram p (gR).node (gR).arity (gR).inlet).2 o j (Ne.symm h)

theorem echo_at_roundtrip (d : TreeN) (r u t : F) (delay : TreeN) :
    B p (J o) (run p c b (s d) (A p (Q r u t delay) (R o)) (s d+s d)) = 𝟙 := by
  have h := return_read p c b d (Q r u t delay) (pulse_dark p c r u t delay) (show d+o=d from TreeN.add_zero _)
  have eq : s (s d)+d = s d+s d := by rw [TreeN.succ_add (s d) d,TreeN.add_succ (s d) d]
  rw [show (if o=o then (𝟙 : F) else 𝟘) = 𝟙 from rfl,eq] at h
  exact h

theorem pilot_cost (x : V p) (hx : Dark p c x) : E p (A p x (R o)) = E p x+𝟙 := by
  have h : B p (R o) x = 𝟘 := hx (gR).out o
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,(omegaHaarCompletion_pair_comm p x (R o)),h,out_unit,add_zero,zero_add,omegaHaarCompletion_pair_self]

theorem run_energy (d : TreeN) (x : V p) (t : TreeN) : E p (run p c b d x t) = E p x := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    cases z
    change E p (advance p c d (G (run p c b d x t))) = _
    rw [← omegaHaarCompletion_pair_self,advance_pair,omegaHaarCompletion_pair_self,Radiative.energy,ih]

theorem outward_source_preserved (d : TreeN) (x : V p) (hx : Dark p c x) {t : TreeN} (ht : LE t (s d))
    (w : Child (r248Arity (g).arity)) (i : TreeN) :
    B p (mode p g w i) (run p c b (s d) (A p x (R o)) t) = B p (mode p g w i) (O x t) := by
  rw [outward p c b _ x hx ht]
  exact source_read p c _ w (gR).out i t

theorem return_source_preserved (d : TreeN) (x : V p) (hx : Dark p c x) {t j : TreeN} (h : t+j=d)
    (w : Child (r248Arity (g).arity)) (i : TreeN) :
    B p (mode p g w i) (run p c b (s d) (A p x (R o)) (s (s d)+t)) = B p (mode p g w i) (O x (s (s d)+t)) := by
  rw [returning p c b d x hx h]
  exact source_read p c _ w (gR).inlet i j

end CNNA.Radiative.SiblingEcho
