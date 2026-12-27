import Phase3_0270.ParityHit
import Phase3_0267.ContactMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_pair
local notation "I" => omegaHaarCompletion_responseIterate
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

def extract (p : N) (x : V p) : C := (P p (port p 𝟙 𝟘) x,P p (port p 𝟘 𝟙) x)

def turn (q : C) (k : TreeN) := M (z k) q

def sample (i : Bool) (q : C) := if i then q.2 else q.1
def deposit (i : Bool) (q : C) := H*(sample i q * sample i q)
def capacity (q : C) := H*D q

def acc (i : Bool) (q : C) : TreeN → F
  | [] => 𝟘
  | _::n => acc i q n + deposit i (turn q n)

def ideal : C := (𝟙,-𝟙)

theorem port_inner (p : N) (x y a b : F) :
    P p (port p x y) (port p a b) = x*a+y*b := by
  have hh (r t : F) : port p r t = omegaHaarCompletion_rebase (A).root p
    (ffFoilAdjacentChart (A).root o apparatus.out r t) :=
    (port_native_chart_rebase p apparatus r t).symm
  rw [hh,hh,r252_rebase_pair]
  exact ff_foil_adjacent_chart_pair _ _ apparatus.out _ _ _ _

theorem extract_port (p : N) (x y : F) :
    extract p (port p x y) = (x,y) := by
  unfold extract
  rw [port_inner,port_inner,zero_mul,zero_mul,one_mul,one_mul,add_zero,zero_add]

theorem turn_zero (q : C) : turn q o = q := by
  have h : z o = r173RotationOne := phase_power apparatus.out o
  rw [turn,h,r173Rotation_mul_comm,r173Rotation_mul_one]

theorem turn_succ (q : C) (n : TreeN) :
    turn q (s n) = M O (turn q n) := by
  unfold turn
  rw [advance apparatus.out,r173Rotation_mul_assoc]

theorem free (p : N) (q : C) (k : TreeN) :
    I p A B k (port p q.1 q.2) = port p (turn q k).1 (turn q k).2 := by
  induction k with
  | nil =>
    change port p q.1 q.2 = port p (turn q o).1 (turn q o).2
    rw [turn_zero]
  | cons d n ih =>
    cases d
    change I p A B (s n) _ = port p (turn q (s n)).1 (turn q (s n)).2
    rw [omegaHaarCompletion_responseIterate_succ,ih,turn_succ]
    exact port_native_rotor p apparatus _ _

theorem turn_norm (q : C) (k : TreeN) : D (turn q k) = D q := by
  have h : D (z k) = 𝟙 := phase_unit apparatus.out k
  rw [turn,r173Rotation_norm_mul,h,one_mul]

theorem port_mass (p : N) (q : C) (k : TreeN) : E p (I p A B k (port p q.1 q.2)) = D q := by
  rw [free,← omegaHaarCompletion_pair_self,port_inner]
  exact turn_norm q k

theorem sum_deposit (q : C) (k : TreeN) :
    deposit false (turn q k) + deposit true (turn q k) = capacity q := by
  rw [capacity,← turn_norm q k,r173RotationNorm,left_distrib]
  rfl

theorem bounds (i : Bool) (q : C) (k : TreeN) :
    𝟘 ≤ deposit i (turn q k) ∧ deposit i (turn q k) ≤ capacity q := by
  have h (b : Bool) : 𝟘 ≤ deposit b (turn q k) :=
    r84C_mul_nonneg (TreeR.le_of_lt c109_half_pos) (c109_mul_self_nonneg _)
  refine ⟨h i,?_⟩
  rw [← sum_deposit q k]
  cases i
  · have hh := TreeR.add_le_add_left (deposit false (turn q k)) (h true)
    rwa [add_zero] at hh
  · have hh := TreeR.add_le_add_right (deposit true (turn q k)) (h false)
    rwa [zero_add] at hh

theorem hardware (p : N) (q : C) (k n : TreeN) (i : Bool) :
    let a := (turn q k).1
    let b := -(turn q k).2
    ffDRPRecordE p apparatus u a b n i =
      (ffDRPRecordGain apparatus u + ffDRPRecordGain apparatus u)*deposit i (turn q k) := by
  dsimp only
  have h := ff_drp_source_calibrated_register_energy p apparatus rfl u (TreeN.zero_le u)
    (turn q k).1 (-(turn q k).2) n
  unfold deposit
  rw [← mul_assoc,right_distrib,← left_distrib,c109_half_double,mul_one]
  cases i
  · exact h.1
  · refine Eq.trans h.2 ?_
    rw [neg_mul,mul_neg (turn q k).2,neg_neg]
    rfl

theorem ideal_unit : capacity ideal = 𝟙 := by
  change H*(𝟙*𝟙+(-𝟙)*(-𝟙)) = 𝟙
  rw [neg_mul,mul_neg,neg_neg,one_mul,left_distrib,mul_one,c109_half_double]

theorem ideal_read (k : TreeN) :
    turn ideal k = (lobe k,-otherLobe k) := by
  change ((z k).1*𝟙 + -((z k).2*(-𝟙)),(z k).2*𝟙 + (z k).1*(-𝟙)) = _
  rw [mul_one,mul_one,mul_neg,mul_neg,mul_one,mul_one,neg_neg,otherLobe,neg_add,neg_neg,add_comm (z k).2]
  rfl

theorem calibrated_deposit (i : Bool) (n : TreeN) :
    deposit i (turn ideal n) = eval (feed i n) := by
  have hp := hardware apparatus.node ideal n o i
  rw [ideal_read,neg_neg] at hp
  have hs := RegisterTransfer.calibrated_phase_weight apparatus.node apparatus rfl u
    (TreeN.zero_le u) apparatus.out n o
  have hg := CNNA.Elastic.sum_pos site_gain.2 site_gain.2
  apply TreeR.mul_left_cancel_of_apart (Or.inr hg)
  rw [ideal_read,← hp,← hs.1]
  cases i
  · exact hs.2.1
  · exact hs.2.2

theorem ideal_history (i : Bool) (n : TreeN) :
    acc i ideal n = eval (weightPrefix (feed i) n) := by
  induction n with
  | nil =>
    change 𝟘 = eval (qconst 𝟘)
    rw [eval_const,ofQ_zero]
  | cons c n ih =>
    change acc i ideal n + deposit i (turn ideal n) =
      eval (qadd (weightPrefix (feed i) n) (feed i n))
    rw [ih,calibrated_deposit,eval_add]

end CNNA.PaperEPrototype
