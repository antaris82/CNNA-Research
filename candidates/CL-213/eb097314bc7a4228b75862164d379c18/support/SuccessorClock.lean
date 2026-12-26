import Phase3_0200.FoilNativeFlow

open CSR CRing TField TreeR
namespace LocalStar.Rootless.SuccessorClock
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar

structure Stage where
  arityIndex : TreeN
  child : Child (r248Arity arityIndex)

def phase (a : Stage) : r173RotationCoord :=
  r240Powers (ffFoilAdjacentCoord a.arityIndex) (TreeN.succ TreeN.one)

def doubleStep (p : N) (a : Stage) (z : H p) : H p :=
  omegaHaarCompletion_responseIterate p (r249Base p a.arityIndex)
    (r249Deep p a.arityIndex (TreeN.succ a.arityIndex) [a.child])
    (TreeN.succ TreeN.one) z

def chart (p : N) (a : Stage) (z : r173RotationCoord) : H p :=
  ffFoilAdjacentChart p a.arityIndex a.child z.1 z.2

def read (p : N) (a : Stage) (z : H p) : r173RotationCoord :=
  ffFoilAdjacentRead p a.arityIndex a.child z

def transfer (p : N) (a b : Stage) (z : H p) : H p :=
  ffFoilAdjacentTransport p a.arityIndex b.arityIndex a.child b.child z

def run (p : N) : Stage → Stage → List Stage → H p → H p
  | a, b, [], z => transfer p a b z
  | a, b, s :: ss, z => run p s b ss (doubleStep p s (transfer p a s z))

def phaseProduct : List Stage → r173RotationCoord
  | [] => r173RotationOne
  | s :: ss => r173RotationMul (phaseProduct ss) (phase s)

private theorem one_mul_coord (z : r173RotationCoord) :
    r173RotationMul r173RotationOne z = z := by
  rw [r173Rotation_mul_comm, r173Rotation_mul_one]

private theorem transfer_chart (p : N) (a b : Stage) (z : r173RotationCoord) :
    transfer p a b (chart p a z) = chart p b z :=
  ff_foil_adjacent_transport_chart p a.arityIndex b.arityIndex a.child b.child z.1 z.2

private theorem double_chart (p : N) (a : Stage) (z : r173RotationCoord) :
    doubleStep p a (chart p a z) = chart p a (r173RotationMul (phase a) z) :=
  ff_foil_adjacent_actual_iterate p a.arityIndex a.child (TreeN.succ TreeN.one) z.1 z.2

theorem finite_product (p : N) (a b : Stage) (xs : List Stage) (z : r173RotationCoord) :
    run p a b xs (chart p a z) = chart p b (r173RotationMul (phaseProduct xs) z) := by
  induction xs generalizing a z with
  | nil =>
      change transfer p a b (chart p a z) = chart p b (r173RotationMul r173RotationOne z)
      rw [transfer_chart, one_mul_coord]
  | cons s ss ih =>
      change run p s b ss (doubleStep p s (transfer p a s (chart p a z))) =
        chart p b (r173RotationMul (r173RotationMul (phaseProduct ss) (phase s)) z)
      rw [transfer_chart, double_chart, ih, r173Rotation_mul_assoc]

theorem finite_read (p : N) (a b : Stage) (xs : List Stage) (z : r173RotationCoord) :
    read p b (run p a b xs (chart p a z)) = r173RotationMul (phaseProduct xs) z := by
  rw [finite_product]
  exact ff_foil_adjacent_read_chart p b.arityIndex b.child _ _

private theorem phase_unit (a : Stage) : r173RotationUnit (phase a) := by
  have h : r173RotationUnit (ffFoilAdjacentCoord a.arityIndex) :=
    r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes a.arityIndex a.child)
  unfold phase
  rw [r240_power_succ,r240_power_one]
  exact r173Rotation_mul_unit _ _ h h

theorem product_unit (xs : List Stage) : r173RotationUnit (phaseProduct xs) := by
  induction xs with
  | nil =>
      change (𝟙 : F)*𝟙+𝟘*𝟘 = 𝟙
      rw [mul_one,mul_zero,add_zero]
  | cons s ss ih =>
      exact r173Rotation_mul_unit _ _ ih (phase_unit s)

theorem finite_pairing_self (p : N) (a b : Stage) (xs : List Stage) (z : r173RotationCoord) :
    omegaHaarCompletion_pair p (run p a b xs (chart p a z)) (run p a b xs (chart p a z)) =
      omegaHaarCompletion_pair p (chart p a z) (chart p a z) := by
  rw [finite_product]
  unfold chart
  rw [ff_foil_adjacent_chart_pair,ff_foil_adjacent_chart_pair]
  change r173RotationNorm (r173RotationMul (phaseProduct xs) z) = r173RotationNorm z
  rw [r173Rotation_norm_mul, product_unit xs, one_mul]

theorem swap_two_stages (p : N) (a b s t : Stage) (z : r173RotationCoord) :
    run p a b [s,t] (chart p a z) = run p a b [t,s] (chart p a z) := by
  rw [finite_product,finite_product]
  change chart p b (r173RotationMul (r173RotationMul (r173RotationMul r173RotationOne
    (phase t)) (phase s)) z) = chart p b (r173RotationMul
      (r173RotationMul (r173RotationMul r173RotationOne (phase s)) (phase t)) z)
  rw [one_mul_coord,one_mul_coord,r173Rotation_mul_comm (phase t) (phase s)]

end LocalStar.Rootless.SuccessorClock
#print axioms LocalStar.Rootless.SuccessorClock.finite_product
#print axioms LocalStar.Rootless.SuccessorClock.finite_read
#print axioms LocalStar.Rootless.SuccessorClock.product_unit
#print axioms LocalStar.Rootless.SuccessorClock.finite_pairing_self
#print axioms LocalStar.Rootless.SuccessorClock.swap_two_stages
