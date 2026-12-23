import Link13Light
import Rot13Source
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperELink
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

open CNNA.PaperEPilot
open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock (Setup period span span_eq paced adjust fixed_span coverage Scheduled)
open CNNA.PaperEHerald (lead distance ordinal aligned)
open CNNA.PaperEPadding (gaps)
local notation "four" => s (s (s u))
local notation "fiveN" => CNNA.PaperEPrototype.five
local notation "Mx" => TreeN.maxN

theorem split_turn (b t : TreeN) : ∃ k j, L j (extra b) ∧ t = divider b*k + j := by
  induction t with
  | nil => exact ⟨o,o,TreeN.zero_le _,by rw [TreeN.mul_zero];rfl⟩
  | cons h t ih =>
    cases h
    obtain ⟨k,j,hj,he⟩ := ih
    rcases TreeN.eq_or_lt_of_le hj with hj|hj
    · refine ⟨s k,o,TreeN.zero_le _,?_⟩
      change s t = _
      rw [he,hj,TreeN.add_zero,TreeN.mul_succ,TreeN.add_comm (divider b),divider,TreeN.add_succ]
    · refine ⟨k,s j,TreeN.succ_le_of_lt hj,?_⟩
      change s t = _
      rw [he,TreeN.add_succ]

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)

def edge (t : TreeN) := freshLamp g
    (circuit m g K q n b t (extra b)).1 (circuit m g K q n b (s t) o).1

theorem crossing (k : TreeN) :
    edge m g K q n b (divider b*k+extra b) ↔ event m g K q n k := by
  have he : s (divider b*k+extra b) = divider b*s k := by
    rw [TreeN.mul_succ,TreeN.add_comm (divider b),divider,TreeN.add_succ]
  rw [edge,he,gate,states _ _ _ _ _ _ k _ (TreeN.le_refl _),single,ite_eq_left rfl]
  exact Iff.rfl

theorem edges (t : TreeN) :
    edge m g K q n b t ↔ ∃ k, event m g K q n k ∧ s t = divider b*s k := by
  constructor
  · intro h
    obtain ⟨k,j,hj,rfl⟩ := split_turn b t
    rcases TreeN.eq_or_lt_of_le hj with hj|hj'
    · rw [hj] at h ⊢
      refine ⟨k,(crossing m g K q n b k).mp h,?_⟩
      rw [TreeN.mul_succ,TreeN.add_comm (divider b),divider,TreeN.add_succ]
    have hn : extra b ≠ j := by
      intro e
      rw [e] at hj'
      exact TreeN.lt_irrefl _ hj'
    rw [edge,states _ _ _ _ _ _ _ _ hj,single,ite_eq_right hn] at h
    exact False.elim (h.1 rfl)
  · rintro ⟨k,hk,he⟩
    rw [TreeN.mul_succ,TreeN.add_comm (divider b),divider,TreeN.add_succ] at he
    rw [(List.cons.inj he).2]
    exact (crossing m g K q n b k).mpr hk

open CNNA.NullScreen
open CNNA.PaperERotor (covariant_sense)
local notation "rayX" => CNNA.NullScreen.ray

theorem on_edge (hk : ofQ (gain n) ≤ K) {i j k : TreeN}
    (hi : event m g K q n i) (hj : event m g K q n j)
    (ha : prior cut i = k) (hb : prior cut j = s k) (Λ : Lorentz) :
    let packet := fun t => point (tape p c (circuit m g K q n b (divider b*s t) o).2 o)
    pair (Λ.run rayX) (NullScreen.map Λ rayX (move quarter rayX rayX quarter_ray (packet i)))
      (NullScreen.map Λ rayX (packet j)) = (ffFoilAdjacentCoord o).2*D q := by
  obtain ⟨ht,hu⟩ := (event_iff m g K q n hk i).mp hi
  obtain ⟨hv,hw⟩ := (event_iff m g K q n hk j).mp hj
  dsimp only
  rw [gate,gate]
  exact covariant_sense m g K q n hk ht hv ⟨hu,ha⟩ ⟨hw,hb⟩ Λ

end CNNA.PaperELink
