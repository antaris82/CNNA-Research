import Link13Record
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink
namespace CNNA.PaperELive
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
open CNNA.NullScreen (Lorentz)
open CNNA.PaperERadar (Echo backdate emitted record from_record)
open CNNA.PaperEClock (runAt pauseSum padded_rounds)
open CNNA.PaperEPadding (variableBudget)
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)

def tap (c : Site) (g : FFLateralSite) (x y : Coupled p) : C :=
  match x.1.free with
  | [] => (𝟘,𝟘)
  | _::_ => r179ComplexScale (readout g y.1) (tape p c y.2 o)

def source (t : TreeN) :=
  tap c g (circuit m g K q n b t (extra b)) (circuit m g K q n b (s t) o)

theorem tap_full {x y : Coupled p} (hh : freshLamp g x.1 y.1) :
    tap c g x y = tape p c y.2 o := by
  have he : readout g y.1 = 𝟙 := hh.2
  rw [tap]
  split
  · rename_i h
    exact False.elim (hh.1 h)
  rw [he,r179ComplexScale,one_mul,one_mul]

theorem tap_dim {x y : Coupled p} (hh : readout g y.1 = 𝟘) :
    tap c g x y = (𝟘,𝟘) := by
  rw [tap]
  split
  · rfl
  rw [hh,r179ComplexScale,zero_mul,zero_mul]

theorem tap_idle {x y : Coupled p} (hh : x.1.free = []) :
    tap c g x y = (𝟘,𝟘) := by
  rw [tap,hh]

theorem next_gate (b k : TreeN) : s (divider b*k+extra b) = divider b*s k := by
  rw [TreeN.mul_succ,TreeN.add_comm (divider b),divider,TreeN.add_succ]

theorem release (hk : ofQ (gain n) ≤ K) {i t : TreeN}
    (hi : event m g K q n i) (he : s t = divider b*s i) :
    source m g K q n b t = turn q (prior cut i) := by
  have hh := (edges m g K q n b t).mpr ⟨i,hi,he⟩
  have ht := ((event_iff m g K q n hk i).mp hi).1
  rw [source,tap_full g hh,he,PaperELink.gate]
  exact (emits m g K q n hk ht).1 hi.2

theorem silent (hk : ofQ (gain n) ≤ K) {t : TreeN}
    (hn : ¬ edge m g K q n b t) : source m g K q n b t = (𝟘,𝟘) := by
  obtain ⟨i,j,hj,rfl⟩ := split_turn b t
  rcases TreeN.eq_or_lt_of_le hj with hj'|hj'
  · subst j
    rw [source,next_gate,PaperELink.gate,states _ _ _ _ _ _ i _ hj,PaperELink.single,ite_eq_left rfl]
    rcases TreeN.le_or_lt n i with hi|hi
    · obtain ⟨j,rfl⟩ := TreeN.exists_of_le hi
      exact tap_idle g (frozen m g K q n j)
    apply tap_dim
    have hc : cut i = false := Bool.eq_false_iff.mpr (fun h => hn
      ((PaperELink.crossing m g K q n b i).mpr ((event_iff m g K q n hk i).mpr ⟨hi,h⟩)))
    rw [independent m g K q (TreeN.succ_le_of_lt hi),value g K n hk hi,hc]
    rfl
  have hne := Ne.symm (TreeN.ne_of_lt hj')
  rw [source,states _ _ _ _ _ _ i _ hj,PaperELink.single,ite_eq_right hne]
  rfl

theorem active (hk : ofQ (gain n) ≤ K) {t : TreeN}
    (hn : source m g K q n b t ≠ (𝟘,𝟘)) : edge m g K q n b t := by
  obtain ⟨i,j,hj,rfl⟩ := split_turn b t
  rcases TreeN.eq_or_lt_of_le hj with hj'|hj'
  · subst j
    rw [PaperELink.crossing,event_iff m g K q n hk]
    by_cases h : lt i n ∧ cut i = true
    · exact h
    exact False.elim (hn (silent m g K q n b hk (fun he =>
      h ((event_iff m g K q n hk i).mp ((PaperELink.crossing m g K q n b i).mp he)))))
  have hne := Ne.symm (TreeN.ne_of_lt hj')
  rw [source,states _ _ _ _ _ _ i _ hj,PaperELink.single,ite_eq_right hne] at hn
  exact False.elim (hn rfl)

end CNNA.PaperELive
