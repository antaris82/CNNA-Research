import Trajectory
import IntensityHistory
import LocalGate
import WriteWeights

/-!
Static control for Paper E. Each block reuses the initial direction (a,-a)
and runs a fresh apparatus on (a,a). All prefix sums below are over the
resulting regional energies, in the unscaled register units.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.PortBridge CNNA.PaperETemporal CNNA.LocalGate
open CNNA.PaperEPrototype
namespace CNNA.PaperEStatic

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "G" => ffDRPRecordGain apparatus u
local notation "num" => (TreeR.natR : TreeN → F)

/-- Energy of one arm. The incoming port coordinate is (a,-a). -/
def packet (a : F) := G * (a*a)

/-- The postulated threshold in unscaled register units. -/
def price (a : F) := packet a + packet a

theorem normalization (a : F) : price a = (G+G)*capacity (a,-a) := by
  change G*(a*a)+G*(a*a) = (G+G)*(c109Half*(a*a+(-a)*(-a)))
  rw [neg_mul,mul_neg a,neg_neg,left_distrib,← right_distrib c109Half,c109_half_double,one_mul,
    right_distrib]

theorem packet_pos {a : F} (ha : 𝟘 < a*a) : 𝟘 < packet a :=
  TreeR.mul_pos site_gain.2 ha

theorem price_pos {a : F} (ha : 𝟘 < a*a) : 𝟘 < price a :=
  CNNA.Elastic.sum_pos (packet_pos ha) (packet_pos ha)

theorem unit_packet : price 𝟙 = G+G := by
  rw [normalization,show capacity (𝟙,-𝟙) = 𝟙 from ideal_unit,mul_one]

/-- At each block, any storage horizon after the four writes is allowed. -/
def stock (p : N) (a : F) (i : Bool) (age : TreeN → TreeN) : TreeN → F
  | [] => 𝟘
  | _::n => stock p a i age n + ffDRPRecordE p apparatus u a a (age n) i

theorem stored (p : N) (a : F) (i : Bool) (d : TreeN) :
    ffDRPRecordE p apparatus u a a d i = packet a := by
  have hh := ff_drp_source_calibrated_register_energy p apparatus rfl u (TreeN.zero_le u) a a d
  cases i
  · exact hh.1
  · exact hh.2

theorem stock_step (p : N) (a : F) (i : Bool) (age : TreeN → TreeN) (n : TreeN) :
    stock p a i age (s n) = stock p a i age n + packet a := by
  exact congrArg (fun x => stock p a i age n + x) (stored p a i (age n))

theorem stock_eq (p : N) (a : F) (i : Bool) (age : TreeN → TreeN) (n : TreeN) :
    stock p a i age n = num n * packet a := by
  induction n with
  | nil => exact (zero_mul _).symm
  | cons d n ih =>
    cases d
    change stock p a i age (s n) = num (s n) * packet a
    rw [stock_step,ih,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul]

theorem even_stock (p : N) (a : F) (i : Bool) (age : TreeN → TreeN) (m : TreeN) :
    stock p a i age (m+m) = num m * price a := by
  rw [stock_eq,TreeR.natR_add,right_distrib,price,left_distrib]

/-- First contact in one fresh run. The later one supplies the balance. -/
def firstWrite (p : N) (a : F) (i : Bool) :=
  omegaRealTwo * square (fresh p apparatus u a a i TreeN.two)

theorem writes (p : N) (a : F) (i : Bool) :
    firstWrite p a i = ofQ earlyQ * packet a ∧
    omegaRealTwo * square (fresh p apparatus u a a i (s TreeN.two)) = ofQ lateQ * packet a := by
  have hw := write_split p a a i
  dsimp only at hw
  rw [stored] at hw
  exact hw

theorem first_small (p : N) (a : F) (i : Bool) (ha : 𝟘 < a*a) :
    𝟘 < firstWrite p a i ∧ firstWrite p a i < packet a := by
  have h : (𝟘 : F) < ofQ earlyQ := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ splitQ_pos.1
  have k : (ofQ earlyQ : F) < 𝟙 := by
    rw [← ofQ_one]
    exact ofQ_lt_ofQ CNNA.PaperELimit.early_upper
  rw [(writes p a i).1]
  refine ⟨TreeR.mul_pos h (packet_pos ha),?_⟩
  have ht := TreeR.mul_lt_mul_of_pos_left (packet_pos ha) k
  rw [mul_one,mul_comm] at ht
  exact ht

/-- A common test of the entire squared history, even across arbitrary
    blocks, cannot separate the channels. The test can have memory. -/
theorem history_symmetry (p : N) (a : F)
    (test : (TreeN → TreeN → TreeN → F) → Prop) :
    ¬ FFDRPExactlyOne (test (fun _ => intensity p apparatus u a a false))
      (test (fun _ => intensity p apparatus u a a true)) :=
  no_intensity_split p apparatus u rfl (TreeN.zero_le u) a a rfl
    (fun h => test (fun _ => h))

end CNNA.PaperEStatic
