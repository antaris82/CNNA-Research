import Phase3_0264.LoadedContact

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn (slot)
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
open CNNA.SixArm (Site)

namespace CNNA.LoadedContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "M" => r173RotationMul

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "W" => ffLateralIn p c.g.second
local notation "I" => slot p c.toPorts
local notation "O" => orbit p c b
local notation "Z" => omegaHaarCompletion_zero
local notation "readout" => meter p c

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def loaded (r u : F) : V p := A p (S p r (L o)) (S p u (L (s (s o))))
def pulse (r u t : F) (d : TreeN) := A p (loaded p c r u) (S p t (W d))

local notation "X" => pulse p c

theorem pulse_zero (r u : F) (d : TreeN) : X r u 𝟘 d = loaded p c r u := by
    rw [pulse,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem left_read (j : TreeN) (r u t : F) (d : TreeN) :
    B p (L j) (X r u t d) = r * B p (L j) (L o) + u * B p (L j) (L (s (s o))) := by
    unfold pulse loaded
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (L j) (W d),
        inlet_orth,mul_zero,add_zero]

theorem initialized (r u t : F) (d : TreeN) :
    readout (X r u t d) = (r,𝟘) ∧ pilot p c (X r u t d) = u ∧ I (X r u t d) = 𝟘 := by
    refine ⟨?_,?_,?_⟩
    · unfold meter
      rw [left_read,left_read,same,apart p c (show o ≠ s (s o) by decide +kernel),
          apart p c (show s o ≠ o by decide +kernel),apart p c (show s o ≠ s (s o) by decide +kernel),
          mul_one,mul_zero,mul_zero,add_zero,add_zero]
    · rw [pilot,left_read,same,apart p c (show s (s o) ≠ o by decide +kernel),
          mul_zero,mul_one,zero_add]
    · simp only [slot,pulse,loaded,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right,slot_orth,cl104_gVW,mul_zero,add_zero]

theorem feed_read (r u t : F) (d j : TreeN) :
    feed p c (X r u t d) (s j) = t * B p (W j) (W d) := by
    change B p (W j) _ = _
    simp only [pulse,loaded,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        inlet_orth,mul_zero,zero_add]

theorem input_pair (r u t v : F) (d : TreeN) :
    B p (X r u t d) (X r u v d) = (r*r+u*u)+t*v := by
    have hh := initialized p c r u v d
    have hr : B p (L o) (X r u v d) = r := congrArg Prod.fst hh.1
    have hu : B p (L (s (s o))) (X r u v d) = u := hh.2.1
    have ht : B p (W d) (X r u v d) = v := by
        have h := feed_read p c r u v d d
        rw [cl104_gWW,mul_one] at h
        exact h
    change B p (A p (A p (S p r (L o)) (S p u (L (s (s o))))) (S p t (W d))) _ = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,hr,hu,ht]

theorem exact_budget (r u t : F) (d n : TreeN) :
    E p (O (X r u t d) n) = (r*r+u*u)+t*t := by
    rw [orbit_energy,← omegaHaarCompletion_pair_self,input_pair]

theorem hold (x : V p) (j : TreeN) (hj : feed p c x j = 𝟘) :
    readout (O x (s j)) = readout (O x j) := by
    rw [history,hj,mul_zero,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one]

theorem idle (r u : F) (n : TreeN) :
    readout (O (loaded p c r u) n) = (r,𝟘) := by
    rw [← pulse_zero p c r u o]
    induction n with
    | nil => exact (initialized p c r u 𝟘 o).1
    | cons i n ih =>
        cases i
        refine (hold p c b _ n ?_).trans ih
        cases n with
        | nil => exact (initialized p c r u 𝟘 o).2.2
        | cons j n =>
            cases j
            rw [show UnitChild.only :: n = s n from rfl,feed_read,zero_mul]

theorem before (r u t : F) (d n : TreeN) (hn : TreeN.PathLE n (s d)) :
    readout (O (X r u t d) n) = (r,𝟘) := by
    induction n with
    | nil => exact (initialized p c r u t d).1
    | cons i n ih =>
        cases i
        refine (hold p c b _ n ?_).trans (ih (TreeN.le_trans (TreeN.le_succ n) hn))
        have hn' := TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hn)
        cases n with
        | nil => exact (initialized p c r u t d).2.2
        | cons j n =>
            cases j
            have he := TreeN.ne_of_lt (TreeN.lt_of_succ_le hn')
            change feed p c _ (s n) = _
            rw [feed_read,cl104_gWWne p c.g.second n d he,mul_zero]

theorem released (r u t : F) (d n : TreeN) (hn : TreeN.PathLE (s (s d)) n) :
    readout (O (X r u t d) n) = M (turn (u*t)) (r,𝟘) := by
    obtain ⟨m,rfl⟩ := TreeN.exists_of_le hn
    clear hn
    induction m with
    | nil =>
        change readout (O _ (s (s d)+o)) = _
        rw [TreeN.add_zero,history,(initialized p c r u t d).2.1,feed_read,
            cl104_gWW,mul_one,before p c b r u t d _ (TreeN.le_refl _)]
    | cons i m ih =>
        cases i
        change readout (O _ (s (s d)+s m)) = _
        rw [TreeN.add_succ]
        refine (hold p c b _ _ ?_).trans ih
        rw [TreeN.succ_add,feed_read,cl104_gWWne p c.g.second _ d
            (Ne.symm (TreeN.ne_of_lt (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self d)
                (TreeN.le_add (s d) m)))),mul_zero]

theorem fractions (r u t : F) (d n : TreeN) (hn : TreeN.PathLE (s (s d)) n) :
    let z := O (X r u t d) n
    let a := turn (u*t)
    charge p c z = (a.1*a.1)*(r*r) ∧ outlet p c z = (a.2*a.2)*(r*r) ∧
        charge p c z + outlet p c z = r*r := by
    dsimp only
    unfold charge outlet
    rw [released p c b r u t d n hn]
    have h := r173Rotation_norm_mul (turn (u*t)) (r,𝟘)
    rw [show r173RotationNorm (turn (u*t)) = 𝟙 from turn_unit _,one_mul] at h
    refine ⟨?_,?_,h.trans (by unfold r173RotationNorm; rw [zero_mul,add_zero])⟩
    · change ((turn (u*t)).1*r + -((turn (u*t)).2*𝟘)) *
          ((turn (u*t)).1*r + -((turn (u*t)).2*𝟘)) = _
      rw [mul_zero,neg_zero,add_zero,mul_mul_mul_comm]
    · change ((turn (u*t)).2*r+(turn (u*t)).1*𝟘)*((turn (u*t)).2*r+(turn (u*t)).1*𝟘) = _
      rw [mul_zero,add_zero,mul_mul_mul_comm]

theorem switch (r u t : F) (ht : u*t = 𝟙) (d n : TreeN) (hn : TreeN.PathLE (s (s d)) n) :
    readout (O (loaded p c r u) n) = (r,𝟘) ∧ readout (O (X r u t d) n) = (𝟘,r) := by
    refine ⟨idle p c b r u n,?_⟩
    rw [released p c b r u t d n hn,ht,turn_one]
    change (𝟘*r + -(𝟙*𝟘),𝟙*r+𝟘*𝟘) = _
    rw [zero_mul,one_mul,one_mul,zero_mul,neg_zero,add_zero,add_zero]

end CNNA.LoadedContact
