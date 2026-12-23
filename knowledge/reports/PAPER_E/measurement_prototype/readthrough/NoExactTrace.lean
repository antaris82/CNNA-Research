import Clicks
import NeedGain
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
  {K : F} {a b n l k : TreeN} {z : TreeZ} {i : Bool} {Y : TreeN → F}

def TallyAt (p : N) (g : FFLateralSite) (K : F) (Y : TreeN → F) (t m : TreeN) :=
  settledTape p g (walk p g price K Y t) ∧ mass p g (walk p g price K Y t) = num m

theorem next_tally {t m v : TreeN} (h : TallyAt p g K Y t m) (hv : v=o ∨ v=u)
    (hy : output p g price K Y t = symbol p g v) : TallyAt p g K Y (s t) (m+v) := by
  obtain ⟨hs,hm⟩ := advance p g h.1
  constructor
  · change settledTape p g (output p g price K Y t :: shift p g (walk p g price K Y t))
    rw [settledTape,hy]
    refine ⟨?_,hs⟩
    rcases hv with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨o,rfl⟩
  · change lamp p g (output p g price K Y t) + mass p g (shift p g (walk p g price K Y t)) = _
    rw [hy,lamp_symbol p g hv,hm,h.2,TreeR.natR_add,add_comm]

theorem need_at {t m v : TreeN} (h : TallyAt p g K Y t m) (v1 : v=u)
    (hy : output p g price K Y t = symbol p g v)
    {r : F} (he : Y (s t) = num (m+v)*price + r) : 𝟙 ≤ K*r := by
  rw [output,fresh,h.2,he,v1,TreeR.natR_add,TreeR.natR_one,add_right_comm,add_neg_cancel,zero_add] at hy
  exact need_gain p g K r hy

theorem tally_one (h : TallyAt p g K Y (tick k+a) (tally i k))
    (he : Exact p g K Y i a k) :
    TallyAt p g K Y (s (s (tick k+a))) (tally i k) ∧
    TallyAt p g K Y (s (s (s (tick k+a)))) (book i true k).1 ∧
    TallyAt p g K Y (tick (s k)+a) (tally i (s k)) := by
  have ha := next_tally h (v := o) (Or.inl rfl) he.1
  rw [TreeN.add_zero] at ha
  have hb := next_tally ha (v := o) (Or.inl rfl) he.2.1
  rw [TreeN.add_zero] at hb
  have hc : TallyAt p g K Y (s (s (s (tick k+a)))) (book i true k).1 :=
    next_tally hb (eb i k) he.2.2.1
  have hd := next_tally hc (lb i k) he.2.2.2
  rw [← late_eq] at hd
  refine ⟨hb,hc,?_⟩
  rw [tick_step,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add]
  exact hd

theorem need_block (hk : 𝟘 ≤ K)
    (hy : Y = integrate p ideal (s n) i a)
    (he : ∀ j, L j n → Exact p g K Y i a j) :
    (early i n = u → 𝟙 ≤ K*(price * balance ideal i true n)) ∧
    (late i n = u → 𝟙 ≤ K*(price * balance ideal i false n)) := by
  have h (r : TreeN) (hr : L r n) : TallyAt p g K Y (tick r+a) (tally i r) := by
    induction r with
    | nil =>
      have hh := startup hk hy g a (TreeN.le_refl _)
      exact ⟨hh.1,hh.2.1⟩
    | cons x r ih =>
      cases x
      have hv := TreeN.le_of_lt (TreeN.lt_of_succ_le hr)
      exact (tally_one (ih hv) (he r hv)).2.2
  have hu := TreeN.le_refl n
  obtain ⟨h₁,h₂,_⟩ := tally_one (h n hu) (he n hu)
  have eq (b : Bool) : price * crossing ideal i b n =
      num (book i b n).1 * price + price * balance ideal i b n :=
    by
      have hx := (CNNA.PaperEScreen.scaled_gate (ideal_spec i b n)).1.symm
      rwa [mul_one] at hx
  constructor
  · intro hn
    apply need_at h₁ hn (he n hu).2.2.1
    rw [hy,← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add]
    exact (read_crossing p ideal (TreeN.le_refl (s n)) i true a).trans (eq true)
  · intro hn
    apply need_at h₂ hn (he n hu).2.2.2
    rw [hy,← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add,← late_eq]
    exact (read_crossing p ideal (TreeN.le_refl (s n)) i false a).trans (eq false)

theorem from_trace (hc : Captures p c ideal (s n) W z i a) (hl : L (tick (s k)+a) l)
    (h : Pattern p g (trace p c g W K ideal n z l i) i a k) :
    Exact p g K (integrate p ideal (s n) i a) i a k := by
  let x := launchAt p c ideal (s n) z
  have hd : drive p c W x i = integrate p ideal (s n) i a :=
    funext (current_bank hc)
  let t := tick k + a
  rw [tick_step,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add] at hl
  have h₃ := TreeN.le_trans (TreeN.le_succ (s (s (s t)))) hl
  have h₂ := TreeN.le_trans (TreeN.le_succ (s (s t))) h₃
  have h₁ := TreeN.le_trans (TreeN.le_succ (s t)) h₂
  rw [← hd]
  exact ⟨(front p c g W K x i h₁).symm.trans h.1,(front p c g W K x i h₂).symm.trans h.2.1,
    (front p c g W K x i h₃).symm.trans h.2.2.1,(front p c g W K x i hl).symm.trans h.2.2.2⟩

theorem no_exact_trace (hk : 𝟘 ≤ K)
    (hc : ∀ n, Captures p c ideal (s n) W z false a ∧ Captures p c ideal (s n) W z true b) :
    ¬∀ n, Protocol p c g W K ideal n z a b := by
  intro h
  apply no_saturation K hk
  intro i r
  have both (j : TreeN) (hj : L j r) :
      Exact p g K (integrate p ideal (s r) false a) false a j ∧
      Exact p g K (integrate p ideal (s r) true b) true b j := by
    have hl := TreeN.le_add_right (tick (s j)+a) (tick (s j)+b)
    have hr := TreeN.le_add_left (tick (s j)+b) (tick (s j)+a)
    obtain ⟨x,y⟩ := h r _ j hj hl hr
    exact ⟨from_trace (hc r).1 hl x,from_trace (hc r).2 hr y⟩
  cases i
  · exact need_block hk rfl (fun j hj => (both j hj).1)
  · exact need_block hk rfl (fun j hj => (both j hj).2)

theorem neither_setting {T R : H p → H p} (hh : Native p c U U T R) (hk : 𝟘 ≤ K)
    (g : FFLateralSite) (m d : TreeN) :
    let r := m+d
    let V := recordStep p c T (Z r) (-Z r)
    (¬∀ n, Protocol p c g V K ideal n 𝟘 r r) ∧
    (¬∀ n, Protocol p c g V K ideal n (-Z d) m (r+d)) := by
  have h := fun n => capture_switch hh ideal (s n) m d
  exact ⟨no_exact_trace hk (fun n => ⟨(h n).1,(h n).2.1⟩),
    no_exact_trace hk (fun n => (h n).2.2)⟩

end CNNA.PaperEActivation
