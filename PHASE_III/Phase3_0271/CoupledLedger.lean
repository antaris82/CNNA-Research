import Phase3_0271.CoupledWriter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.PaperETrain CNNA.PaperESpace CNNA.PaperEPrototype LocalStar.Rootless.PortBridge

namespace CNNA.PaperECapture

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "S" => ffPairedLateralStep
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "E" => omegaHaarCompletion_energy

theorem cost_stock (q : C) (n t : TreeN) :
    cost (stream p q n) (stream p q n) t * (𝟙+𝟙) =
    stock p q n t false + stock p q n t true := by
  induction t with
  | nil =>
    change cost _ _ [] * _ = stock p q n o false + stock p q n o true
    simp only [cost,stream,initial_dark,stock,dark,← omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_zero_right,zero_mul,zero_add]
  | cons u t ih =>
    cases u
    rw [cost,right_distrib,ih,show (UnitChild.only::t : TreeN) = s t from rfl,CNNA.PaperETrain.increment,CNNA.PaperETrain.increment,
      add_add_add_comm (dose _) (stock _ _ _ _ _) (dose _) (stock _ _ _ _ _),right_distrib, add_comm (_*_ * _) (_*_ * _)]
    rfl

variable {p c} {q : C} {n a b : TreeN} {T R : H p → H p}
  {j k z : TreeZ}

theorem conduction (hh : Native p c U U T R) (j k : TreeZ) (x : H p) (t : TreeN) :
    E p (travel (recordStep p c T j k) x t) = E p x := by
  induction t with
  | nil => rfl
  | cons u t ih =>
    cases u
    refine Eq.trans ?_ ih
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    exact recordStep_pair p c T j k (native_pair hh r173Rotation_one_unit r173Rotation_one_unit) _ _

theorem writer_energy (hh : Native p c U U T R) (j k z : TreeZ) (q : C) (n t : TreeN) :
    E p (travel (recordStep p c T j k) (launchAt p c q n z) t) * (𝟙+𝟙) = E p (state p q n t) := by
  rw [conduction hh,← omegaHaarCompletion_pair_self,launchAt,shift_pair,cost_stock,complete,
    CNNA.PaperETrain.total,CNNA.PaperETrain.total]

theorem final_stock (p : N) (q : C) (n b : TreeN) (i : Bool) :
    stock p q n (tick n+b) i = stock p q n (tick n) i := by
  induction b with
  | nil => rw [show ([] : TreeN) = o from rfl,TreeN.add_zero]
  | cons u b ih =>
    cases u
    rw [show (UnitChild.only::b : TreeN) = s b from rfl,TreeN.add_succ,CNNA.PaperETrain.increment,
      after_zero,dose,zero_mul,zero_mul,zero_add,ih]

theorem final_bank {W : H p → H p} {i : Bool} (h : Captures p c q n W z i a) {t : TreeN}
    (ht : TreeN.PathLE (tick n+a) t) :
    bank p c i (travel W (launchAt p c q n z) t) o t = stock p q n (tick n) i := by
  obtain ⟨u,hu⟩ := TreeN.exists_of_le ht
  rw [current_bank h,hu,TreeN.add_assoc,TreeN.add_comm a,← TreeN.add_assoc,CNNA.PaperETrain.delay,final_stock]

/-- At one common time after both arrivals, the two observed finite slot energies
    exhaust the full norm. Both sides include the same factor two as the writer. -/
theorem exhausted (hh : Native p c U U T R)
    (hA : Captures p c q n (recordStep p c T j k) z false a)
    (hB : Captures p c q n (recordStep p c T j k) z true b)
    {t : TreeN} (ha : TreeN.PathLE (tick n+a) t) (hb : TreeN.PathLE (tick n+b) t) :
    let x := travel (recordStep p c T j k) (launchAt p c q n z) t
    bank p c false x o t + bank p c true x o t = E p x * (𝟙+𝟙) := by
  dsimp only
  rw [final_bank hA ha,final_bank hB hb,complete,writer_energy hh,
    CNNA.PaperETrain.total,CNNA.PaperETrain.total]

end CNNA.PaperECapture
