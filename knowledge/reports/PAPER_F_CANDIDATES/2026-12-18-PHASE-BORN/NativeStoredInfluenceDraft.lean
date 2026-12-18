import NativeReturnBoundDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFSibling CNNA.PaperFSiblingPositive
open CNNA.PaperFOutletLimit CNNA.PaperFRotatingOutlet CNNA.PaperFCoupledRead
open CNNA.PaperFReturnBound
namespace CNNA.PaperFStoredInfluence

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "N" => OmegaNode o
local notation "Q" => Quadratures
local notation "V" => ffLateralOut
local notation "G" => cl104WitnessSite
local notation "K" => cl104WitnessChild
local notation "D" => ffRegionalSeparationSite
local notation "B" => omegaHaarCompletion_pair

variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) (ho : k.idx ≠ g.out.idx)

def stored (j : TreeN) (v : C) := CNNA.PaperFRotatingOutlet.embed p (V p g (s j)) v

include ho in
theorem old_only_moves (b : TreeN) (z : C) (j : TreeN) (v : C) :
    jointStep p g k b z (stored p g j v) = stored p g (s j) v := by
  have he : transport p g k b (stored p g j v) = stored p g (s j) v := by
    simp only [transport,stored,CNNA.PaperFRotatingOutlet.embed,cl104_step_scale,cl104_step_vs p g k ho]
  have hc : coeff p (cl104U p g k) (stored p g (s j) v) = czero := by
    simp only [coeff,stored,CNNA.PaperFRotatingOutlet.embed,omegaHaarCompletion_pair_scale_right,cl104_gUV p g k ho,mul_zero]
    rfl
  unfold jointStep
  rw [he,rotate,hc,cmul_zero]
  have ha := congrArg Prod.fst hc
  have hb := congrArg Prod.snd hc
  change B p (cl104U p g k) _ = 𝟘 at ha hb
  simp only [changeSlot,ha,hb,czero,neg_zero,add_zero,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_add_zero]

def run (b : TreeN) (z : TreeN → C) (X : Q p) : TreeN → Q p
  | [] => X
  | _ :: n => jointStep p g k b (z n) (run b z X n)

include ho in
theorem shifted_change (b : TreeN) (z : TreeN → C) (hz : ∀ t, r173RotationUnit (z t))
    (X : Q p) (j : TreeN) (v : C) (n : TreeN) :
    run p g k b z (jointAdd p X (stored p g j v)) n =
      jointAdd p (run p g k b z X n) (stored p g (j+n) v) := by
  induction n with
  | nil => change jointAdd p X (stored p g j v) = jointAdd p X (stored p g (j+o) v); rw [TreeN.add_zero]
  | cons d n ih =>
    cases d
    change jointStep p g k b (z n) (run p g k b z (jointAdd p X (stored p g j v)) n) =
      jointAdd p (jointStep p g k b (z n) (run p g k b z X n)) (stored p g (j+s n) v)
    rw [ih,joint_step_add p g k ho b _ (hz n),old_only_moves p g k ho,TreeN.add_succ]

def nextBin (b : TreeN) (z : TreeN → C) (X : Q p) (n : TreeN) : C :=
  coeff p (V p g TreeN.one) (run p g k b z X (s n))

include ho in
theorem no_stored_feedback (b : TreeN) (z : TreeN → C) (hz : ∀ t, r173RotationUnit (z t))
    (X : Q p) (j : TreeN) (v : C) (n : TreeN) :
    nextBin p g k b z (jointAdd p X (stored p g j v)) n = nextBin p g k b z X n := by
  have hn : TreeN.one ≠ s (s (j+n)) := cl104_succ_ne o _ (by intro h; cases h)
  unfold nextBin
  rw [shifted_change p g k ho b z hz,TreeN.add_succ]
  simp only [coeff,jointAdd,stored,CNNA.PaperFRotatingOutlet.embed,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,cl104_gVVne p g _ _ hn,mul_zero,add_zero]

def futureRead (b : TreeN) (X : Q p) (side : Bool) (n : TreeN) : F :=
  feederEnergy D o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out side
    (nextBin p G K b (fun _ => siblingPhase b) X n)

theorem identical_future (b : TreeN) (X : Q p) (j : TreeN) (v : C) :
    futureRead p b (jointAdd p X (stored p G j v)) = futureRead p b X := by
  funext side n
  unfold futureRead
  rw [no_stored_feedback p G K cl104_witness_separate.1 b _ (fun _ => siblingPhase_unit b)]

theorem change_visible (X : Q p) (j : TreeN) (v : C) :
    coeff p (V p g (s j)) (jointAdd p X (stored p g j v)) =
      cadd (coeff p (V p g (s j)) X) v := by
  simp only [coeff,jointAdd,stored,CNNA.PaperFRotatingOutlet.embed,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,cl104_gVV,mul_one]
  rfl

def swap (j : TreeN) (X : Q p) : Q p :=
  rotate p (V p G (s j)) quadrature X

def oldRead (j : TreeN) (X : Q p) (side : Bool) : F :=
  feederEnergy D o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out side
    (coeff p (V p G (s j)) X)

theorem swap_control (b : TreeN) (j : TreeN) (X : Q p) :
    jointPair p (swap p j X) (swap p j X) = jointPair p X X ∧
    coeff p (cl104U p G K) (swap p j X) = coeff p (cl104U p G K) X ∧
    (∀ i, i ≠ j → coeff p (V p G (s i)) (swap p j X) = coeff p (V p G (s i)) X) ∧
    oldRead p j (swap p j X) false = oldRead p j X true ∧
    oldRead p j (swap p j X) true = oldRead p j X false ∧
    futureRead p b (swap p j X) = futureRead p b X := by
  let v := coeff p (V p G (s j)) X
  have he : swap p j X = jointAdd p X (stored p G j (csub (M quadrature v) v)) := rfl
  refine ⟨rotate_pair p _ _ _ _ (cl104_gVV _ _ _) quadrature_unit,
    rotate_spectator p _ _ _ _ (cl104_gUV p G K cl104_witness_separate.1 _),
    fun i hi => rotate_spectator p _ _ _ _ (cl104_gVVne p G _ _ (cl104_succ_ne i j hi)),
    ?_,?_,by rw [he]; exact identical_future p b X j _⟩
  · unfold oldRead swap
    rw [rotate_read p _ _ _ (cl104_gVV _ _ _)]
    change feederEnergy D o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out false (M (𝟘,𝟙) v) = _
    rw [r179Complex_i_mul]
    have h := c109_feeder_register_energies D rfl ffRegionalSeparationSite.arity o o ffRegionalSeparationSite.out
    exact (h (-v.2) v.1).1.trans (by rw [add_comm (-v.2)]; exact (h v.1 v.2).2.symm)
  · unfold oldRead swap
    rw [rotate_read p _ _ _ (cl104_gVV _ _ _)]
    change feederEnergy D o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out true (M (𝟘,𝟙) v) = _
    rw [r179Complex_i_mul]
    have h := c109_feeder_register_energies D rfl ffRegionalSeparationSite.arity o o ffRegionalSeparationSite.out
    exact (h (-v.2) v.1).2.trans (by rw [← neg_add,neg_mul,mul_neg,neg_neg,add_comm v.2]; exact (h v.1 v.2).1.symm)

theorem swap_first_exclusive (b : TreeN) :
    let X := orbit p G K b diagonal (siblingPhase b) TreeN.one
    𝟘 < oldRead p o X false ∧ oldRead p o X true = 𝟘 ∧
    oldRead p o (swap p o X) false = 𝟘 ∧ 𝟘 < oldRead p o (swap p o X) true ∧
    jointPair p (swap p o X) (swap p o X) = jointPair p X X ∧
    futureRead p b (swap p o X) = futureRead p b X := by
  dsimp only
  obtain ⟨h,_,_,hl,hr,hf⟩ := swap_control p b o (orbit p G K b diagonal (siblingPhase b) TreeN.one)
  obtain ⟨hp,hz,_⟩ := exclusive_first_return p b
  rw [hl,hr]
  exact ⟨hp,hz,hz,hp,h,hf⟩

theorem right_recovers_tenth (n : TreeN → TreeN) (hn : LongWindow n) :
    ConvergesTo (fun b => readout p b diagonal true (n b)) (ofQ fifthQ*c109Half) := by
  have hr := (register_limit (fun b => b) n diagonal siblingPhase limitMoment (diagonal_tail_limit n hn)
    (PaperFEventWindow.actual_moment n hn)).2
  have ha := PaperFPhaseComparison.diagonal_gap.2
  change (𝟙+(M (csq diagonal) limitMoment).2)*c109Half + ofQ fifthQ*c109Half = 𝟙 at ha
  have he : (𝟙 + -(M (csq diagonal) limitMoment).2)*c109Half = ofQ fifthQ*c109Half := by
    refine add_left_cancel (a := (𝟙+(M (csq diagonal) limitMoment).2)*c109Half) ?_
    rw [ha,← right_distrib,add_add_add_comm,add_neg_cancel,add_zero,right_distrib,one_mul,c109_half_double]
  have hc : (fun b => readout p b diagonal true (n b)) = fun b => rightSum b diagonal (siblingPhase b) (n b) :=
    funext (fun b => congrFun (readout_sums p b diagonal diagonal_unit).2 (n b))
  rw [hc,← he]
  exact hr

end CNNA.PaperFStoredInfluence
