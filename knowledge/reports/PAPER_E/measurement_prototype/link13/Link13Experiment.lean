import Link13Edge
import Time13Shift
import Rot13Synthesis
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

open CNNA.PaperELag.Long (reach)
open CNNA.PaperEHerald (Counts margin)
open CNNA.PaperEClock (runAt)
open CNNA.PaperERadar (localTape emptySlots)
open CNNA.PaperEPadding (variableBudget)
local notation "len" => CNNA.PaperERadar.distance
local notation "stampN" => CNNA.PaperEPilot.tally
local notation "caps" => CNNA.PaperEPilot.packets
local notation "fullTape" => CNNA.PaperETrigger.Live.clean
variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite)

theorem dated (K : F) (q : C) (n b : TreeN) (hk : ofQ (gain n) ≤ K)
    (h : fullTape g (system m g K q n n).1 n o)
    (i j k l : TreeN)
    (hi : event m g K q n i) (hj : event m g K q n j)
    (ha : prior cut i = k) (hb : prior cut j = k+l) :
    let a := date g (system m g K q n n).1 n h
    let d := plan a b
    edge m g K q n b (divider b*i+extra b) ∧ edge m g K q n b (divider b*j+extra b) ∧
    divider b*s j = divider b*s i + distance d k l := by
  obtain ⟨_,ei⟩ := (date_iff m g K q n hk h _ _).mp ⟨hi,ha⟩
  obtain ⟨hl,ej⟩ := (date_iff m g K q n hk h _ _).mp ⟨hj,hb⟩
  obtain ⟨he,hv⟩ := exact_pace m g K q n hk h b k l hl
  refine ⟨(crossing m g K q n b i).mpr hi,(crossing m g K q n b j).mpr hj,?_⟩
  rw [ei,ej,he,hv,← TreeN.succ_add,TreeN.left_distrib]

theorem joint_experiment (r : Setup p) (j : FFLateralSite) {e : F} (he : margin e)
    (hg : CNNA.PaperEClock.gain r) (hκ : 𝟙 < r.κ) :
    ∃ w : F, 𝟘 ≤ w ∧ 𝟙 < w*lower e ∧
      ∀ k, ∃ l, ∀ b, L l b →
        let z := coverage b reach
        ∃ n, L n (s (fiveN*z)) ∧ ∃ b₀,
          ∀ K, ofQ (gain n) ≤ K →
          let v := circuit m g K ideal n b₀ (divider b₀*n) o
          ∃ h : fullTape g v.1 n o,
            let a := date g v.1 n h
            let d := plan a b₀
            let M := stampN g v.1 n o h
            let run := bench r d (caps p c v.2 M o)
            M = z ∧ run = actual m g z r d ∧ Scheduled r z d ∧
            (∀ i t, L (len r i+t) (variableBudget r.a r.b z d) →
              (run (len r i+t)).used i = localTape r z d i t ++ emptySlots r (len r i)) ∧
            (∀ i v, L (s (i+v)) M →
              distance d i v = divider b₀ * separation a i v) ∧
            ∀ y, errorBound m g z r d y e →
              aligned M d (marked m g z r d j w y) ∧ Counts r b d (marked m g z r d j w y) k := by
  obtain ⟨w,hw,hf,hs⟩ := one_gain m g r j he hg hκ
  refine ⟨w,hw,hf,fun k => ?_⟩
  obtain ⟨l,hl⟩ := hs k
  refine ⟨l,fun b hb => ?_⟩
  obtain ⟨d₀,hd⟩ := hl b hb
  obtain ⟨n,hn,hu⟩ := CNNA.PaperEPilot.build m g (coverage b reach)
  refine ⟨n,hn,d₀,fun kg hk => ?_⟩
  rw [gate]
  obtain ⟨h,hc,ha⟩ := hu kg hk
  let a := date g (system m g kg ideal n n).1 n h
  have hh := hd (rate a d₀)
  refine ⟨h,hc,(ha r _).trans (common_state m g _ r _).symm,hh.1,?_,?_,?_⟩
  · intro i t ht
    rw [ha]
    exact (CNNA.PaperERadar.receiver r _ _ i hg.1 ht).1
  · exact fun i v hv => (exact_pace m g kg ideal n hk h d₀ i v hv).2
  · intro y hy
    rw [hc]
    exact hh.2 y hy

end CNNA.PaperELink
