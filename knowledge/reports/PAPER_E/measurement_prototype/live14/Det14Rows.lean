import Det14Margin
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
namespace CNNA.PaperELive

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "S" => ffPairedLateralStep
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "Y" => CNNA.PaperEClock.inlet
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode

open CNNA.PaperEService CNNA.PaperETrain CNNA.PaperEEmpty
open CNNA.PaperEPrototype (ideal crossing)
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "orbitOf" => CNNA.PaperERegeneration.orbit
local notation "dosed" => CNNA.PaperEEmpty.received
local notation "dst" => CNNA.PaperEEmpty.station
local notation "uniform" => CNNA.PaperEActivation.Spaced

theorem split_sample (i : Bool) {n j : TreeN} (hj : L (s j) (tick n)) :
    stock p ideal n (s j) i = stock p ideal n j i ∨
    ∃ k e, L k n ∧ stock p ideal n (s j) i = P*crossing ideal i e k := by
  obtain ⟨k,y,hk,hy,hpos⟩ := PaperELink.block_of hj
  have hh := substeps p ideal hk i
  have hl := TreeN.le_trans (TreeN.le_succ k) hk
  rw [hpos]
  cases y with
  | nil =>
    rw [show tick k+[] = tick k from TreeN.add_zero _]
    exact Or.inl hh.1
  | cons c y =>
    cases c
    cases y with
    | nil =>
      rw [show tick k+[UnitChild.only] = s (tick k) from by
          change tick k+s o = _;rw [TreeN.add_succ,TreeN.add_zero]]
      exact Or.inl (hh.2.1.trans hh.1.symm)
    | cons c y =>
      cases c
      cases y with
      | nil =>
        change stock p ideal n (s (tick k+s (s o))) i = _ ∨
            ∃ j e, L j n ∧ stock p ideal n (s (tick k+s (s o))) i = P*crossing ideal i e j
        rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]
        exact Or.inr ⟨k,true,hl,hh.2.2.1⟩
      | cons c y =>
        cases c
        cases y with
        | nil =>
          right
          refine ⟨k,false,hl,?_⟩
          change stock p ideal n (s (tick k+s (s (s o)))) i = _
          rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero,← tick_step]
          exact hh.2.2.2
        | cons c y =>
          cases c
          exact False.elim (TreeN.not_lt_of_le
            (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _
              (TreeN.PathLE.succ_le _ _ (TreeN.zero_le y))))) hy)

theorem detected_sample {n a t : TreeN} {z : TreeZ} {W : H p → H p}
    {c : Site} {i : Bool} (hc : Captures p c ideal n W z i a) (ht : lt t (dst a n)) :
    dosed p c W n z i (s t) = dosed p c W n z i t ∨
    ∃ k e, L k n ∧ dosed p c W n z i (s t) = P*crossing ideal i e k := by
  rw [PaperEEmpty.received,PaperEActivation.drive,PaperEActivation.drive,
       current_bank hc,current_bank hc]
  rcases TreeN.le_or_lt a t with ha|ha
  · obtain ⟨j,hj⟩ := TreeN.exists_of_le ha
    rw [TreeN.add_comm] at hj
    subst t
    have hu : L (s j) (tick n) := by
      have hh := TreeN.succ_le_of_lt ht
      rw [← TreeN.succ_add,PaperEEmpty.station] at hh
      rw [TreeN.add_comm (s j),TreeN.add_comm (tick n)] at hh
      exact TreeN.le_of_add_le_add_left hh
    rw [← TreeN.succ_add,PaperETrain.delay,PaperETrain.delay]
    exact split_sample i hu
  · left
    rw [PaperEActivation.before_input _ _ _ _ _ _ (TreeN.succ_le_of_lt ha),
        PaperEActivation.before_input _ _ _ _ _ _ (TreeN.le_of_lt ha)]

theorem immediate_rows {n a : TreeN} {z : TreeZ} {W : H p → H p}
    {c : Site} {i : Bool} (hc : Captures p c ideal n W z i a)
    {κ K : F} (hκ : 𝟙 ≤ κ) (hs : uniform ideal K n)
    (g : FFLateralSite) (d : TreeN → TreeN) :
    rowTests p g κ K (dosed p c W n z i) d (dst a n) := by
  intro t ht j _ hu
  apply passes g hκ
  rcases detected_sample hc ht with he|⟨k,e,hk,he⟩
  · exact Or.inl (he.symm ▸ hu)
  rw [he]
  have hb := hs.2 k hk i e
  exact immediate_margin hs.1 hb.1 hb.2 j

end CNNA.PaperELive
