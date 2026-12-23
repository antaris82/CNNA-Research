import FiniteBench
import BinaryTrace
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 140000
set_option maxRecDepth 2000
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit CNNA.PaperETrain
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.PaperESpace CNNA.PaperECapture
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
open CNNA.PaperEExact

variable {p : N} {c : Site} {g : FFLateralSite} {W : H p → H p}
  {q : C} {K : F} {a b n l k : TreeN} {z : TreeZ} {i : Bool}

def Pattern (p : N) (g : FFLateralSite) (v : TreeN → H p) (i : Bool) (a k : TreeN) :=
  let t := tick k + a
  v t = Ready p g ∧ v (s t) = Ready p g ∧
  v (s (s t)) = symbol p g (early i k) ∧ v (s (s (s t))) = symbol p g (late i k)

def trace (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (q : C) (n : TreeN) (z : TreeZ) (l : TreeN) :=
  atRound p c g W K (launchAt p c q (s n) z) l

theorem actual (hs : Spaced q K n) (hc : Captures p c q (s n) W z i a)
    (g : FFLateralSite) (hk : L k n) (hl : L (tick (s k)+a) l) :
    Pattern p g (trace p c g W K q n z l i) i a k := by
  let x := launchAt p c q (s n) z
  have hd : drive p c W x i = integrate p q (s n) i a :=
    funext (current_bank hc)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := exact_block hs hd g hk
  let t := tick k + a
  rw [tick_step,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add] at hl
  have h₃' := TreeN.le_trans (TreeN.le_succ (s (s (s t)))) hl
  have h₂' := TreeN.le_trans (TreeN.le_succ (s (s t))) h₃'
  have h₁' := TreeN.le_trans (TreeN.le_succ (s t)) h₂'
  exact ⟨(front p c g W K x i h₁').trans h₁,(front p c g W K x i h₂').trans h₂,
    (front p c g W K x i h₃').trans h₃,(front p c g W K x i hl).trans h₄⟩

theorem lamp_symbol (p : N) (g : FFLateralSite) {d : TreeN} (h : d=o ∨ d=u) :
    lamp p g (symbol p g d) = num d := by
  rcases h with h|h
  · rw [h]
    exact lamp_ready p g
  · rw [h,TreeR.natR_one]
    exact lamp_record p g u

theorem machine_cell (p : N) (g : FFLateralSite) {d : TreeN} {b : Bool}
    (h : d=o ∨ d=u) (hc : b=true ↔ d=u) :
    symbol p g d = if b then Rec p g u else Ready p g := by
  rcases h with h|h
  · have hb : b=false := Bool.eq_false_iff.mpr (fun he => nomatch h.symm.trans (hc.mp he))
    rw [hb,h]
    rfl
  · rw [hc.mpr h,h]
    rfl

theorem executable {v : TreeN → H p} (h : Pattern p g v i a k) :
    let t := tick k+a
    v (s (s t)) = (if earlyBit (machine k) i then Rec p g u else Ready p g) ∧
    v (s (s (s t))) = (if lateBit (machine k) i then Rec p g u else Ready p g) :=
  ⟨h.2.2.1.trans (machine_cell p g (eb i k) (early_one i k)),
   h.2.2.2.trans (machine_cell p g (lb i k) (late_one i k))⟩

def light (p : N) (g : FFLateralSite) (v : TreeN → H p) (a k : TreeN) :=
  let t := tick k+a
  (lamp p g (v t)+lamp p g (v (s t))) +
    (lamp p g (v (s (s t))) + lamp p g (v (s (s (s t)))))

theorem block_light {v : TreeN → H p} (h : Pattern p g v i a k) :
    light p g v a k = num (early i k + late i k) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  simp only [light,h₁,h₂,h₃,h₄,lamp_ready,zero_add,lamp_symbol p g (eb i k),
    lamp_symbol p g (lb i k),TreeR.natR_add]

def Single (v : F) (w : F) := (v=𝟙 ∧ w=𝟘) ∨ (v=𝟘 ∧ w=𝟙)

theorem one {v w : TreeN → H p} (ha : Pattern p g v false a (s k))
    (hb : Pattern p g w true b (s k)) :
    Single (light p g v a (s k)) (light p g w b (s k)) := by
  rw [block_light ha,block_light hb]
  change Single (num (refined weight (s k)).1) (num (refined counterWeight (s k)).1)
  rw [(native_refinement apparatus.out (s k)).1,(native_refinement apparatus.out (s k)).2]
  change Single (num (pulse weight k)) (num (pulse counterWeight k))
  rcases pulse_pair apparatus.out k with h|h
  · rw [h.1,h.2,TreeR.natR_one]
    exact Or.inl ⟨rfl,rfl⟩
  · rw [h.1,h.2,TreeR.natR_one]
    exact Or.inr ⟨rfl,rfl⟩

theorem light_sum {v w : TreeN → H p} (ha : Pattern p g v false a k)
    (hb : Pattern p g w true b k) :
    light p g v a k + light p g w b k = num (Substep.earlyCount k + Substep.lateCount k) := by
  rw [block_light ha,block_light hb,← TreeR.natR_add,Substep.regroup]
  rfl

theorem silent {v w : TreeN → H p} (ha : Pattern p g v false a o)
    (hb : Pattern p g w true b o) :
    light p g v a o + light p g w b o = 𝟘 := by
  have h : Substep.earlyCount o + Substep.lateCount o = o :=
    (congrArg (fun x : TreeN => x+Substep.lateCount o)
      (Substep.startup apparatus.out).2.1).trans ((TreeN.zero_add _).trans (Substep.startup apparatus.out).2.2.1)
  exact (light_sum ha hb).trans (congrArg num h)

def Protocol (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (q : C) (n : TreeN) (z : TreeZ) (a b : TreeN) :=
  ∀ l k, L k n → L (tick (s k)+a) l → L (tick (s k)+b) l →
   let v := trace p c g W K q n z l
   Pattern p g (v false) false a k ∧ Pattern p g (v true) true b k

theorem exclusive (h : Protocol p c g W K q n z a b)
    (hk : L (s k) n) (ha : L (tick (s (s k))+a) l) (hb : L (tick (s (s k))+b) l) :
    let v := trace p c g W K q n z l
    Single (light p g (v false) a (s k)) (light p g (v true) b (s k)) :=
  one (h l (s k) hk ha hb).1 (h l (s k) hk ha hb).2

theorem two_settings {T R : H p → H p} (hh : Native p c U U T R) (hs : Spaced q K n)
    (g : FFLateralSite) (m d : TreeN) :
    let r := m+d
    let V := recordStep p c T (Z r) (-Z r)
    Protocol p c g V K q n 𝟘 r r ∧ Protocol p c g V K q n (-Z d) m (r+d) := by
  obtain ⟨ha,hb,hc,hd⟩ := capture_switch hh q (s n) m d
  exact ⟨fun _ _ hk hu hv => ⟨actual hs ha g hk hu,actual hs hb g hk hv⟩,
    fun _ _ hk hu hv => ⟨actual hs hc g hk hu,actual hs hd g hk hv⟩⟩

end CNNA.PaperEActivation
