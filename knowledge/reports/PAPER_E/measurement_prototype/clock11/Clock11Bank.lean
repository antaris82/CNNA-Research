import FastRun

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.NullScreen CNNA.PaperEScreen

namespace CNNA.PaperEClock
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "num" => (TreeR.natR : TreeN → F)
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "V" => R175Coordinates
local notation "W" => CNNA.PaperEScreen.total q

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Setup (p : N) where
    c : Site
    g : FFLateralSite
    T : H p → H p
    R : H p → H p
    hh : Native p c U U T R
    z : TreeZ
    a : TreeN
    b : TreeN
    κ : F
    K : F

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

def runAt := travel (CNNA.PaperERegeneration.machine p r.c r.g
    (routed p r.c r.T r.z r.a r.b) r.κ r.K)
    (CNNA.PaperEActivation.start p r.g (wire p r.c r.z n d) (variableBudget r.a r.b n d))

def ticks (x : Bench p) (i : Bool) := depth p (x.used i)
def inputAt (x : Bench p) (i : Bool) := bank p r.c i x.wire o (ticks x i)

theorem read_clock {t : TreeN} (ht : L t (variableBudget r.a r.b n d)) (i : Bool) :
    ticks (runAt r n d t) i = t ∧
    inputAt r (runAt r n d t) i = drv p r.c (routed p r.c r.T r.z r.a r.b)
        (wire p r.c r.z n d) i t := by
    obtain ⟨m,hm⟩ := TreeN.exists_of_le ht
    unfold runAt inputAt ticks
    rw [hm,CNNA.PaperERegeneration.realized]
    simp only [CNNA.PaperERegeneration.depth_tape]
    exact ⟨trivial,rfl⟩

def rowEnd (i : Bool) (k : TreeN) := path r.a r.b i + elapsed d (tick k)
def snapshot (i : Bool) (k : TreeN) := runAt r n d (rowEnd r d i k)

theorem row_epoch (i : Bool) (k : TreeN) : variableEpoch r.a r.b d i k false = rowEnd r d i (s k) := by
    simp only [variableEpoch,checkpoint,Bool.false_eq_true,ite_false,station]
    rw [TreeN.add_comm,clock_add]
    rfl

theorem saved {k : TreeN} (hk : L k n) (i : Bool) :
    L (rowEnd r d i k) (variableBudget r.a r.b n d) := by
    have h : L (path r.a r.b i) (r.a+r.b) := by
        cases i
        · exact TreeN.le_add r.a r.b
        · exact TreeN.le_add_left r.b r.a
    exact TreeN.le_trans (TreeN.add_le_add_right _ h) (TreeN.add_le_add_left _
        (clock_mono d (CNNA.DotActiveDetector.tick_mono hk)))

theorem tick_snapshot {k : TreeN} (hk : L k n) (i : Bool) :
    ticks (snapshot r n d i k) i = rowEnd r d i k :=
    (read_clock r n d (saved r n d hk i) i).1

theorem bank_projection {k : TreeN} (hk : L k n) (i : Bool)
    (Λ : Lorentz) (age : TreeN → TreeN) :
    inputAt r (snapshot r n d i k) i = arm Λ i (Λ.run (window p q age k)) := by
    have hc : Captures p r.c q n (routed p r.c r.T r.z r.a r.b) r.z i (path r.a r.b i) := by
        apply capture r.hh
        cases i
        · exact simultaneous q n r.hh r.z false r.a
        · exact simultaneous q n r.hh r.z true r.b
    rw [snapshot,(read_clock r n d (saved r n d hk i) i).2]
    have hb := fixed_bank r.hh r.z r.a r.b i d (dark p n) (CNNA.DotActiveDetector.tick_mono hk)
    refine hb.trans ?_
    change bank p r.c i (travel _ (launchAt p r.c q n r.z) _) o _ = _
    rw [current_bank hc,TreeN.add_comm (path _ _ _),meter p q hk]

def bothBanks (k : TreeN) :=
    inputAt r (snapshot r n d false k) false + inputAt r (snapshot r n d true k) true

def unitTime := Cliff.smulV4 c109Half (Cliff.addV4 NullScreen.opposite ray)

theorem axis : unitTime = line 𝟘 𝟙 := by
    simp only [unitTime,Cliff.smulV4,Cliff.addV4,NullScreen.opposite,ray,neg_add_cancel,zero_add,
        half_cancel,mul_zero]
    rfl

theorem observer (Λ : Lorentz) (x : V) :
    metric (Λ.run x) (Λ.run unitTime) = x.y1 := by
    rw [Λ.preserve,axis,formula]
    simp only [line,mul_one,mul_zero,neg_zero,add_zero]

theorem unit_observer (Λ : Lorentz) :
    metric (Λ.run unitTime) (Λ.run unitTime) = 𝟙 := by
    rw [observer,axis]
    rfl

theorem both_axes (Λ : Lorentz) (x : V) :
    arm Λ false (Λ.run x) + arm Λ true (Λ.run x) = metric (Λ.run x) (Λ.run unitTime) := by
    rw [observer,arm_extract,arm_extract]
    simp only [extractPair,CNNA.PaperEPrototype.sample,ite_true,Bool.false_eq_true,ite_false,← left_distrib,
        add_add_add_comm x.y1 x.y2 x.y1 (-x.y2),add_neg_cancel,add_zero,half_cancel]

theorem both_read {k : TreeN} (hk : L k n) (Λ : Lorentz) (age : TreeN → TreeN) :
    bothBanks r n d k = metric (Λ.run (window p q age k)) (Λ.run unitTime) ∧
    bothBanks r n d k = num k * W := by
    have he : bothBanks r n d k = metric (Λ.run (window p q age k)) (Λ.run unitTime) := by
        rw [bothBanks,bank_projection r n d hk false Λ age,bank_projection r n d hk true Λ age,both_axes]
    exact ⟨he, he.trans ((observer Λ _).trans (chain_total p q o age k).1)⟩

theorem two_clocks {k : TreeN} (hk : L k n) (Λ : Lorentz) (age : TreeN → TreeN) :
    let e := SyncOmega.timing p (journey p q o) (journey p q k)
    ∃ b t : TreeN, Tick e b ∧ bothBanks r n d k = (num t+e)*(W+W) ∧
        ∀ i, inputAt r (snapshot r n d i k) i =
            (ffDRPRecordGain apparatus u + ffDRPRecordGain apparatus u) *
            (num t * capacity q + offsetRead p q i k) := by
    obtain ⟨b,t,ht,hx,hi⟩ := clock_decomposition p q Λ age k
    exact ⟨b,t,ht, (both_read r n d hk Λ age).1.trans ((observer Λ _).trans hx),
        fun i => (bank_projection r n d hk i Λ age).trans (hi i)⟩

end CNNA.PaperEClock
