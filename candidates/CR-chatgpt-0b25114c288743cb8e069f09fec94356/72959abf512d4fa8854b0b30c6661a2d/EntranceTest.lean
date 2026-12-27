import SingleObserver

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def sole (x : H) (b : Bool) (j : TreeN) : Prop :=
    ∀ q, mark p x b q ↔ q = j

def entry (x : H) (b : Bool) : Prop :=
    ffDRPSourceCoordinate p g x b ≠ 𝟘 ∧ D x b o ≠ 𝟘

def quiet (x : H) (b : Bool) : TreeN → Prop
    | [] => True
    | _ :: t => quiet x b t ∧ ¬ entry p (W x t) b

theorem sole_step (x : H) (b : Bool) (j : TreeN) :
    sole p (T x) b (s j) ↔ sole p x b j ∧ ¬ entry p x b := by
    constructor
    · intro h
      constructor
      · intro q
        rw [← shift_mark,h]
        exact ⟨TreeN.succ_injective,congrArg TreeN.succ⟩
      · intro e
        have q := (h o).mp ((new_mark p x b).mpr e)
        cases q
    · rintro ⟨h,r⟩ q
      cases q with
      | nil =>
          change mark p (T x) b o ↔ o = s j
          rw [new_mark]
          exact ⟨fun a => False.elim (r a),fun e => by cases e⟩
      | cons a q =>
          cases a
          change mark p (T x) b (s q) ↔ s q = s j
          rw [shift_mark,h]
          exact ⟨congrArg TreeN.succ,TreeN.succ_injective⟩

theorem entrance_iff (x : H) (b : Bool) (j t : TreeN) :
    sole p (W x t) b (t+j) ↔ sole p x b j ∧ quiet p x b t := by
    induction t with
    | nil => exact ⟨fun h => ⟨h,True.intro⟩,fun h => h.1⟩
    | cons a t ih =>
        cases a
        change sole p (T (W x t)) b (s (t+j)) ↔ sole p x b j ∧
            (quiet p x b t ∧ ¬ entry p (W x t) b)
        rw [sole_step,ih,and_assoc]

theorem faithful (x : H) (j t : TreeN) (h : ∀ b, sole p x b j) :
    (∀ b, sole p (W x t) b (t+j)) ↔ ∀ b, quiet p x b t := by
    exact ⟨fun r b => ((entrance_iff p x b j t).mp (r b)).2,
        fun r b => (entrance_iff p x b j t).mpr ⟨h b,r b⟩⟩

theorem quiet_calibrated (k n t : TreeN) (b : Bool) : quiet p (world p k n) b t := by
    have e : sole p (W (world p k n) t) b (t+n) := by
        rw [continues]
        exact fun q => locate p _ _ q b
    exact ((entrance_iff p _ _ n t).mp e).2

theorem matching_ages (x : H) (b d : Bool) (j t : TreeN) (h : mark p x b j)
    (i : TreeN) (e : mark p (W x t) d i) (a : sole p x d j) (q : quiet p x d t) :
    i = t+j ∧ mark p (W x t) b i ∧ localPart p (W x t) i = W (localPart p x j) t ∧
        readingsAt p (W x t) i = readingsAt p x j := by
    have u' := ((entrance_iff p _ _ _ _).mpr ⟨a,q⟩ i).mp e
    rw [u']
    refine ⟨rfl,(old_mark p x b j t).mpr h,old_part p x j t,?_⟩
    rw [readingsAt,readingsAt,old_strip]

theorem single_tap (k n : TreeN) (b : Bool) :
    let a := D (slice p (world p k n) b) b n
    a*a = c*c*(if b then 𝟙 + -(z (k+k)).2 else 𝟙+(z (k+k)).2) := by
    dsimp only
    rw [slice,ff_drp_record_coords_regional]
    have h := (ledger_support p g u rfl (TreeN.zero_le u) (lobe k) (otherLobe k) b n).1
    have sq (x : F) : (-c*x)*(-c*x) = c*c*(x*x) := by
        rw [neg_mul,neg_mul,mul_neg,neg_neg,← mul_assoc,mul_right_comm c x c,mul_assoc (c*c)]
    change trace p g u (lobe k) (otherLobe k) b (four+n) n *
        trace p g u (lobe k) (otherLobe k) b (four+n) n = _
    rw [h]
    cases b
    · exact (sq _).trans (congrArg (fun y : F => c*c*y) (lobe_squares k).1)
    · change (-(-c*otherLobe k))*(-(-c*otherLobe k)) = c*c*(𝟙 + -(z (k+k)).2)
      rw [neg_mul,mul_neg,neg_neg,sq,(lobe_squares k).2]

theorem regional_identification (k n l m i j : TreeN) (b : Bool)
    (h : mark p (slice p (world p k n) b) b i)
    (r : mark p (slice p (world p l m) b) b j) :
    let a := D (slice p (world p k n) b) b i
    let d := D (slice p (world p l m) b) b j
    (i = j ∧ a*a = d*d) ↔ n = m ∧ k = l := by
    dsimp only
    rw [(internal_address p _ _ _ _).mp h,(internal_address p _ _ _ _).mp r,single_tap,single_tap]
    have hn : c ≠ 𝟘 := by
        intro e
        have hr : c < 𝟘 := site_bounds.2.1
        rw [e] at hr
        exact TreeR.lt_irrefl _ hr
    constructor
    · rintro ⟨v,q⟩
      refine ⟨v,sine_injective _ _ ?_⟩
      have e := TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hn hn) q
      cases b
      · exact CRing.add_left_cancel e
      · change 𝟙 + -(z (k+k)).2 = 𝟙 + -(z (l+l)).2 at e
        have a := congrArg Neg.neg (CRing.add_left_cancel e)
        rw [neg_neg,neg_neg] at a
        exact a
    · rintro ⟨v,q⟩
      rw [v,q]
      exact ⟨rfl,rfl⟩

end CNNA.JointTransport
