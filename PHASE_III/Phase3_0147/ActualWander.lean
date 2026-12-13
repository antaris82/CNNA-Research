import Phase3_0147.SideSeed
import Phase3_0146.ProvenanceMoments

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "zf" => p3daBinaryChild
local notation "four" => TreeN.succ TreeN.one
local notation "QW" => R248Word four
local notation "QCut" => (fun o w => r249Deep o four four w)
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : Node))
local notation "emit" => ([zf,zf] : R248Word TreeN.zero)
local notation "L" => p3csStep
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [zf])
local notation "i0" => (fun z => p3daBinaryMode (oZ z) [])
local notation "r0" => (fun z => p3csEmitted z TreeN.zero)
local notation "n3" => TreeN.succ four
local notation "n4" => TreeN.succ n3
local notation "n5" => TreeN.succ n4
local notation "c" => TreeR.ofQ ((natCast n4 : QStar)*inv (natCast n5))
local notation "d" => TreeR.ofQ ((natCast n3 : QStar)*inv (natCast n5))

theorem p3aw_seed_sector (z : TreeZ) : p3slSector z (p3slSeed z) :=
  ⟨p3sl_seed_in_Q z,p3sl_seed_veto z⟩

theorem p3aw_q_forward_dark (z : TreeZ) :
    P (oZ z) (r249Deep (oZ z) TreeN.zero four [zf,zf,zf]) (p3slSeed z) = Z (oZ z) :=
  p3sl_seed_dark_child z p3slZero p3sl_zero_ne

theorem p3aw_seed_entrance (z : TreeZ) (x : H (oZ z)) (hx : p3slSector z x) :
    ip (oZ z) (p3slSeed z) (L z x) = 𝟘 := by
  unfold p3csStep
  rw [p3sl_output_word_fixed z x hx.1 hx.2]
  have hb : ∀ u, ip (oZ z) (p3slSeed z) (p3cvT (oZ z) emit u) =
      ip (oZ z) (p3slSeed z) u := by
    intro u
    calc
      _ = ip (oZ z) (p3cvT (oZ z) emit (p3slSeed z)) (p3cvT (oZ z) emit u) :=
        congrArg (fun v => ip (oZ z) v (p3cvT (oZ z) emit u)) (p3sl_seed_converter_fixed z).symm
      _ = _ := p3cs_T_pair _ _ _ _
  dsimp only
  rw [hb]
  have he := p3sel_transport_covariant (-TreeZ.oneZ) (oZ z)
    (r249Deep (oZ z) TreeN.zero four emit) x
  rw [hx.1,p3sl_forward_Q] at he
  rw [he,← omegaHaarCompletion_reminimize_selfAdjoint,p3aw_q_forward_dark,
    omegaHaarCompletion_pair_zero_left]

theorem p3aw_sector_held_orth (z : TreeZ) (x : H (oZ z)) (hx : p3slSector z x) :
    ip (oZ z) (hld z) x = 𝟘 :=
  p3or_hold_orth z x ((p3sl_sector_output_iff z x).mpr hx)

theorem p3aw_sector_inlet_orth (z : TreeZ) (x : H (oZ z)) (hx : p3slSector z x) :
    ip (oZ z) (i0 z) x = 𝟘 :=
  p3or_inlet_orth z x ((p3sl_sector_output_iff z x).mpr hx)

theorem p3aw_primary_entrance (z : TreeZ) (x : H (oZ z)) (hx : p3slSector z x) :
    ip (oZ z) (r0 z) (L z x) = 𝟘 :=
  p3or_first_entry_dark z x ((p3sl_sector_output_iff z x).mpr hx)

theorem p3aw_primary_sector (z : TreeZ) (k : TreeN) :
    p3slSector z (p3csEmitted z k) := by
  have h := p3cs_packet_cut (oZ z) four _ _ (p3pp_emission_packet (oZ z) (p3ppSpine k emit))
  have hs : P (oZ z) (r249Deep (oZ z) TreeN.zero four emit) (p3csEmitted z k) = p3csEmitted z k := by
    calc
      _ = P (oZ z) (r249Deep (oZ z) TreeN.zero four emit)
        (P (oZ z) (r249Deep (oZ z) TreeN.zero four (p3ppSpine k emit)) (p3csEmitted z k)) :=
          congrArg _ h.symm
      _ = _ := (omegaHaarCompletion_reminimize_nested_up _ _ _ (p3pp_spine_le _ four k emit) _).trans h
  refine ⟨hs, ?_⟩
  change ip (oZ z) (P (oZ z) (r249Deep (oZ z) TreeN.zero four emit) (hld z)) _ = _
  rw [omegaHaarCompletion_reminimize_selfAdjoint,hs,p3ra_emitted_held_orth]

def p3awAux (z : TreeZ) (n : TreeN) : H (oZ z) := p3pmIter z n (p3slSeed z)

theorem p3aw_aux_shift (z : TreeZ) (k : TreeN) : L z (p3awAux z k) = p3awAux z (TreeN.succ k) := rfl

theorem p3aw_aux_sector (z : TreeZ) (k : TreeN) : p3slSector z (p3awAux z k) := by
  induction k with
  | nil => exact p3aw_seed_sector z
  | cons _ k ih => exact p3sl_step_sector z _ ih

theorem p3aw_aux_unit (z : TreeZ) (k : TreeN) : ip (oZ z) (p3awAux z k) (p3awAux z k) = 𝟙 := by
  unfold p3awAux
  rw [p3pm_iter_pair,p3sl_seed_unit]

theorem p3aw_aux_orth (z : TreeZ) (j k : TreeN) (hne : j ≠ k) :
    ip (oZ z) (p3awAux z j) (p3awAux z k) = 𝟘 := by
  induction j generalizing k with
  | nil =>
    cases k with
    | nil => exact False.elim (hne rfl)
    | cons _ k => exact p3aw_seed_entrance z _ (p3aw_aux_sector z k)
  | cons uhead j ih =>
    cases uhead
    cases k with
    | nil =>
      rw [omegaHaarCompletion_pair_comm]
      exact p3aw_seed_entrance z _ (p3aw_aux_sector z j)
    | cons uhead k =>
      cases uhead
      change ip (oZ z) (L z (p3awAux z j)) (L z (p3awAux z k)) = _
      rw [p3cs_step_pair]
      exact ih k (fun h => hne (congrArg TreeN.succ h))

theorem p3aw_cross_orth (z : TreeZ) (j k : TreeN) :
    ip (oZ z) (p3csEmitted z j) (p3awAux z k) = 𝟘 := by
  induction j generalizing k with
  | nil =>
    cases k with
    | nil => exact p3sl_seed_main_entry_orth z
    | cons _ k => exact p3aw_primary_entrance z _ (p3aw_aux_sector z k)
  | cons uhead j ih =>
    cases uhead
    cases k with
    | nil =>
      change ip (oZ z) (p3csEmitted z (TreeN.succ j)) (p3slSeed z) = 𝟘
      rw [omegaHaarCompletion_pair_comm (oZ z) _ (p3slSeed z), ← p3cs_actual_shift]
      exact p3aw_seed_entrance z _ (p3aw_primary_sector z j)
    | cons uhead k =>
      cases uhead
      change ip (oZ z) (p3csEmitted z (TreeN.succ j)) (L z (p3awAux z k)) = _
      rw [← p3cs_actual_shift,p3cs_step_pair]
      exact ih k

def p3awPast (z : TreeZ) : TreeN → H (oZ z)
  | [] => p3slSeed z
  | _::k => p3caBack z (p3awPast z k)

theorem p3aw_past_unit (z : TreeZ) (k : TreeN) : ip (oZ z) (p3awPast z k) (p3awPast z k) = 𝟙 := by
  induction k with
  | nil => exact p3sl_seed_unit z
  | cons uhead k ih =>
    cases uhead
    change ip (oZ z) (p3caBack z (p3awPast z k)) (p3caBack z (p3awPast z k)) = _
    rw [p3ra_back_pair,ih]

theorem p3aw_past_adj (z : TreeZ) (k : TreeN) (x : H (oZ z)) :
    ip (oZ z) (p3awPast z k) x = ip (oZ z) (p3slSeed z) (p3pmIter z k x) := by
  induction k generalizing x with
  | nil => rfl
  | cons uhead k ih =>
    cases uhead
    change ip (oZ z) (p3caBack z (p3awPast z k)) x = ip (oZ z) (p3slSeed z) (L z (p3pmIter z k x))
    rw [← p3ca_step_adj,ih,p3pm_iter_commute]

theorem p3aw_past_dark (z : TreeZ) (k : TreeN) (x : H (oZ z)) (hx : p3slSector z x) :
    ip (oZ z) (p3awPast z (TreeN.succ k)) x = 𝟘 := by
  rw [p3aw_past_adj]
  change ip (oZ z) (p3slSeed z) (L z (p3pmIter z k x)) = 𝟘
  apply p3aw_seed_entrance
  induction k with
  | nil => exact hx
  | cons _ k ih => exact p3sl_step_sector z _ ih

theorem p3aw_past_orth (z : TreeZ) (j k : TreeN) (hne : j ≠ k) :
    ip (oZ z) (p3awPast z j) (p3awPast z k) = 𝟘 := by
  induction j generalizing k with
  | nil =>
    cases k with
    | nil => exact False.elim (hne rfl)
    | cons uhead k =>
      cases uhead
      rw [omegaHaarCompletion_pair_comm]
      exact p3aw_past_dark z k _ (p3aw_seed_sector z)
  | cons uhead j ih =>
    cases uhead
    cases k with
    | nil => exact p3aw_past_dark z j _ (p3aw_seed_sector z)
    | cons uhead k =>
      cases uhead
      change ip (oZ z) (p3caBack z (p3awPast z j)) (p3caBack z (p3awPast z k)) = _
      rw [p3ra_back_pair]
      exact ih k (fun h => hne (congrArg TreeN.succ h))

theorem p3aw_held_aux_dark (z : TreeZ) (j m : TreeN) :
    ip (oZ z) (p3awAux z j) (p3pmIter z m (hld z)) = 𝟘 := by
  induction m with
  | nil =>
    change ip (oZ z) (p3awAux z j) (hld z) = 𝟘
    rw [omegaHaarCompletion_pair_comm]
    exact p3aw_sector_held_orth z _ (p3aw_aux_sector z j)
  | cons uhead m ih =>
    cases uhead
    change ip (oZ z) (p3awAux z j) (p3pmIter z (TreeN.succ m) (hld z)) = _
    rw [p3pm_hold_orbit,r169Frame_pair_right,ih,omegaHaarCompletion_pair_comm _ (p3awAux z j),
      p3aw_cross_orth,mul_zero,mul_zero,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3aw_seed_sector
#print axioms LocalStar.Rootless.p3aw_q_forward_dark
#print axioms LocalStar.Rootless.p3aw_seed_entrance
#print axioms LocalStar.Rootless.p3aw_sector_held_orth
#print axioms LocalStar.Rootless.p3aw_sector_inlet_orth
#print axioms LocalStar.Rootless.p3aw_primary_entrance
#print axioms LocalStar.Rootless.p3aw_primary_sector
#print axioms LocalStar.Rootless.p3aw_aux_shift
#print axioms LocalStar.Rootless.p3aw_aux_sector
#print axioms LocalStar.Rootless.p3aw_aux_unit
#print axioms LocalStar.Rootless.p3aw_aux_orth
#print axioms LocalStar.Rootless.p3aw_cross_orth
#print axioms LocalStar.Rootless.p3aw_past_unit
#print axioms LocalStar.Rootless.p3aw_past_adj
#print axioms LocalStar.Rootless.p3aw_past_dark
#print axioms LocalStar.Rootless.p3aw_past_orth
#print axioms LocalStar.Rootless.p3aw_held_aux_dark
