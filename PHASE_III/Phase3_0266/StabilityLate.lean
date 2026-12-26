import Phase3_0266.StabilityReload

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.Radiative
open CNNA.LoadedContact (pulse feed)

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "U" => r85D_energyNorm
local notation "abs" => SComplex.absR
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "O" => orbit p c b
local notation "W" => ffLateralIn p c.g.second
local notation "Y" => ffLateralOut p c.g.second
local notation "H" => bank p c.toPorts
local notation "F₀" => fresh p c.toPorts

theorem extend_distance (x z : V p) (d : TreeN) :
    dist p (extend p c x z d) x * dist p (extend p c x z d) x =
        E p (P p (FullReturn.inletCut c.toPorts d) z) := by
    rw [dist_sq]
    have h : D p (extend p c x z d) x = P p (FullReturn.inletCut c.toPorts d) z := by
        apply omegaHaarCompletion_pair_ext p
        intro v
        rw [omegaHaarCompletion_pair_difference_right,extend,omegaHaarCompletion_pair_add_right,
            add_comm (B p v x),add_assoc,add_neg_cancel,add_zero]
    rw [h]

theorem late_exact (x : V p) (j : TreeN) (r : F) :
    dist p (extend p c x (S p r (W j)) j) x = abs r := by
    have h := extend_distance p c x (S p r (W j)) j
    have hf : P p (FullReturn.inletCut c.toPorts j) (W j) = W j :=
        ff_window_front_contains p c.g.second.node c.g.second.arity c.g.second.inlet j j (TreeN.le_refl _)
    rw [omegaHaarCompletion_reminimize_scale,hf,
        omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,cl104_gWW,mul_one] at h
    apply TreeR.le_antisymm
    · apply r67C_le_of_sq_le _ _ (SComplex.absR_nonneg _)
      rw [h,r85D_absR_square]
      exact TreeR.le_refl _
    · apply r67C_le_of_sq_le _ _ (dist_nn p _ _)
      rw [h,r85D_absR_square]
      exact TreeR.le_refl _

theorem late_signal (r u t a : F) (d j : TreeN) (hd : d <ₚ j) :
    let y := pulse p c r u t d
    let x := extend p c y (S p a (W j)) j
    dist p x y = abs a ∧
        equalPrefix p c x y (s j) ∧
        a*a ≤ outputGap p c (O x (s (s j))) (O y (s (s j))) := by
    intro y x
    refine ⟨late_exact p c y j a,extend_before p c y _ j,?_⟩
    have h := late_sensitivity p c b r u t (S p a (W j)) d j j hd (TreeN.le_refl _)
    dsimp only at h
    rwa [omegaHaarCompletion_pair_scale_right,cl104_gWW,mul_one] at h

theorem late_nonzero (r u t a : F) (d j : TreeN) (hd : d <ₚ j) (ha : 𝟘 < a*a) :
    let y := pulse p c r u t d
    let x := extend p c y (S p a (W j)) j
    𝟘 < outputGap p c (O x (s (s j))) (O y (s (s j))) := by
    exact TreeR.lt_of_lt_of_le ha (late_signal p c b r u t a d j hd).2.2

theorem moving_probe_bound (x y : V p) (n j : TreeN) :
    abs (B p (Y j) (O x n) + -(B p (Y j) (O y n))) ≤ tolerance p c x y n :=
    bounded_read p c b _ x y (FixedRecord.output_unit p c j) n

theorem reserve_bound (x y : V p) (n : TreeN) :
    abs (B p (L o) (O x n) + -(B p (L o) (O y n))) ≤ tolerance p c x y n :=
    bounded_read p c b _ x y (LoadedContact.same p c o) n

theorem bank_bound (x y : V p) (n : TreeN) :
    abs (H (O x n) + -(H (O y n))) ≤ tolerance p c x y n :=
    bounded_read p c b _ x y (cl104_gUU p c.g.first c.k) n

theorem fixed_probe_limit (z : V p) (k : TreeN) :
    ∃ m : TreeN, ∀ j, m ≤ₚ j → B p z (Y j)*B p z (Y j) ≤ ofQ (eps (K := QStar) k) :=
    FixedRecord.all_fixed_probe_tail p c z k

end CNNA.RadiativeStability
