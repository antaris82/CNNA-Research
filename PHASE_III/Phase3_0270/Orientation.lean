import Phase3_0270.Trajectory

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperELimit
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype.Orientation

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => c109Half
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "I" => omegaHaarCompletion_responseIterate
local notation "J" => (fun p => omegaHaarSpectralComplex p A B (ffFoilAdjacentNormalizer o))

def aligned : C := (𝟙,𝟙)

theorem port_action (p : N) (x y : F) :
    J p (port p x y) = port p (-y) x :=
  omegaHaarSpectralPlane_complex p A B (ffFoilAdjacentNormalizer o) (ffRecordAngle apparatus u)
    (ffLateralOut p apparatus o)
    (ff_record_foreign_angle_mode p apparatus u (TreeN.le_of_lt (TreeN.lt_succ_self _)))
    (port_normalizer apparatus) x y

theorem intertwines (q : C) (k : TreeN) :
    turn (-q.2,q.1) k = (-(turn q k).2,(turn q k).1) := by
  unfold turn r173RotationMul
  dsimp only
  rw [mul_neg,mul_neg,neg_add,add_comm (-((z k).1*q.2)),add_comm (-((z k).2*q.2))]

theorem commutes (p : N) (q : C) (k : TreeN) :
    I p A B k (J p (port p q.1 q.2)) = J p (I p A B k (port p q.1 q.2)) := by
  rw [port_action,free,port_action]
  exact (free p (-q.2,q.1) k).trans (by rw [intertwines])

theorem native (p : N) (k : TreeN) :
    I p A B k (port p aligned.1 aligned.2) = J p (I p A B k (port p ideal.1 ideal.2)) := by
  rw [← commutes,port_action]
  change I p A B k (port p 𝟙 𝟙) = I p A B k (port p (-(-𝟙)) 𝟙)
  rw [neg_neg]

theorem oriented (k : TreeN) :
    turn aligned k = (-(turn ideal k).2,(turn ideal k).1) := by
  rw [← intertwines]
  change turn (𝟙,𝟙) k = turn (-(-𝟙),𝟙) k
  rw [neg_neg]

theorem swapped (i : Bool) (k : TreeN) :
    deposit i (turn aligned k) = deposit (!i) (turn ideal k) := by
  rw [oriented]
  cases i
  · change H*(-(turn ideal k).2 * -(turn ideal k).2) = H*((turn ideal k).2 * (turn ideal k).2)
    rw [neg_mul,mul_neg (turn ideal k).2,neg_neg]
  · rfl

theorem exchanged (i : Bool) (n : TreeN) :
    acc i aligned n = acc (!i) ideal n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    rw [acc,acc,ih,swapped]

theorem same_input :
    r173RotationNorm aligned = r173RotationNorm ideal ∧
    ∀ i, deposit i (turn aligned o) = deposit i (turn ideal o) := by
  constructor
  · change (𝟙 : F)*𝟙 + 𝟙*𝟙 = 𝟙*𝟙 + (-𝟙)*(-𝟙)
    rw [neg_mul,mul_neg,neg_neg]
  intro i
  rw [turn_zero,turn_zero]
  cases i
  · rfl
  · change H*(𝟙*𝟙) = H*((-𝟙)*(-𝟙))
    rw [neg_mul,mul_neg (𝟙 : F),neg_neg]

theorem later (k : TreeN) :
    deposit false (turn aligned (s k)) ≠ deposit false (turn ideal (s k)) := by
  intro he
  rw [swapped] at he
  have h := sum_deposit ideal (s k)
  change deposit true (turn ideal (s k)) = _ at he
  rw [he,ideal_unit,calibrated_deposit] at h
  have hh := congrArg (fun x : F => x*H) h
  change (eval (weight (s k)) + eval (weight (s k)))*H = 𝟙*H at hh
  rw [right_distrib,← left_distrib,c109_half_double,mul_one,one_mul] at hh
  apply ElasticPort.unbalanced k
  rw [initial_weights.1,eval_const,halfR_agree,hh]

theorem second :
    acc false aligned TreeN.two ≠ acc false ideal TreeN.two := by
  intro he
  change (𝟘 + deposit false (turn aligned o)) + deposit false (turn aligned (s o)) =
    (𝟘 + deposit false (turn ideal o)) + deposit false (turn ideal (s o)) at he
  rw [same_input.2 false] at he
  exact later o (add_left_cancel he)

end CNNA.PaperEPrototype.Orientation
