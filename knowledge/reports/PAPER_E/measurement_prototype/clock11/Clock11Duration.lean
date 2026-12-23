import Clock11Bank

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

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

def pauseSum (a : TreeN) : TreeN → TreeN
    | [] => o
    | _::m => pauseSum a m + d (a+m)

theorem padded_rounds (a j : TreeN) :
    elapsed d (a+j) = elapsed d a + (j + pauseSum d a j) := by
    induction j with
    | nil => change elapsed d (a+o) = elapsed d a + o; rw [TreeN.add_zero,TreeN.add_zero]
    | cons h j ih =>
        cases h
        change elapsed d (a+s j) = elapsed d a + (s j + (pauseSum d a j + d (a+j)))
        rw [TreeN.add_succ]
        change s (elapsed d (a+j)) + d (a+j) = _
        rw [ih]; simp only [TreeN.succ_add,TreeN.add_succ,TreeN.add_assoc]

theorem tick_sum (k j : TreeN) : tick (k+j) = tick k + tick j := by
    induction k with
    | nil => rfl
    | cons a k ih =>
        cases a
        change tick (s k+j) = tick (s k)+tick j
        simp only [TreeN.succ_add,tick_step,ih]

def span (k j : TreeN) := tick j + pauseSum d (tick k) (tick j)

theorem span_eq (k j : TreeN) :
    elapsed d (tick (k+j)) = elapsed d (tick k) + span d k j := by
    rw [tick_sum,padded_rounds,span]

def period (E : TreeN) := s (s (s (s (E+E))))

theorem fixed_span (E k j : TreeN) :
    span (gaps E) k j = j * period E := by
    apply TreeN.add_left_cancel (k := elapsed (gaps E) (tick k))
    rw [← span_eq]
    induction j with
    | nil =>
        change elapsed (gaps E) (tick (k+o)) = elapsed (gaps E) (tick k) + o
        rw [TreeN.add_zero,TreeN.add_zero]
    | cons h j ih =>
        cases h
        change elapsed (gaps E) (tick (k+s j)) = _
        rw [TreeN.add_succ,cadence,ih]
        change _ = _ + (s j * period E)
        rw [TreeN.succ_mul,TreeN.add_comm (period E),← TreeN.add_assoc,period]
        simp only [TreeN.add_succ,TreeN.succ_add,TreeN.add_assoc]

theorem span_inj (k : TreeN) {l j : TreeN} :
    span d k j = span d k l ↔ j = l := by
    constructor
    · intro he
      have hh := span_eq d k j
      rw [he,← span_eq] at hh
      have hp := congrArg (pointer d) hh
      rw [point_end,point_end] at hp
      exact TreeN.add_left_cancel (tick_inj (congrArg Prod.fst hp))
    · intro he
      rw [he]

def samplePoint (Λ : Lorentz) (z : V) (x : F) (i : Bool) (v : Bench p) :=
    frame Λ z (line x (num (ticks v i)))

def correctedTime (Λ : Lorentz) (z : V) (x : F) (i : Bool) (v : Bench p) :=
    metric (delta z (samplePoint Λ z x i v)) (Λ.run unitTime) + -num (path r.a r.b i)

theorem remove_origin (z v : V) : delta z (Cliff.addV4 z v) = v := by
    have e (x y : F) : x + y + (-𝟙)*x = y := by
        rw [neg_mul,one_mul,add_comm x y,add_assoc,add_neg_cancel,add_zero]
    exact Cliff.v4_ext (e _ _) (e _ _) (e _ _) (e _ _)

theorem timestamp (Λ : Lorentz) (z : V) (x : F) (i : Bool) {k : TreeN} (hk : L k n) :
    correctedTime r Λ z x i (snapshot r n d i k) = num (elapsed d (tick k)) := by
    rw [correctedTime,samplePoint,CNNA.PaperESpace.frame,remove_origin,observer,tick_snapshot r n d hk,rowEnd]
    change num (_+_) + -num _ = _
    rw [natR_add,add_comm,← add_assoc,neg_add_cancel,zero_add]

def delayFrom (Λ : Lorentz) (z : V) (x y : F) (k l : TreeN) :=
    correctedTime r Λ z x false (snapshot r n d false (k+l)) +
    -correctedTime r Λ z y true (snapshot r n d true k)

theorem delayed (Λ : Lorentz) (z : V) (x y : F) {k l : TreeN} (hk : L (k+l) n) :
    delayFrom r n d Λ z x y k l = num (span d k l) := by
    rw [delayFrom,timestamp r n d Λ z x false hk,
        timestamp r n d Λ z y true (TreeN.le_trans (TreeN.le_add k l) hk),
        span_eq,natR_add,add_comm _ (num (span d k l)),add_assoc,add_neg_cancel,add_zero]

theorem unique_lag (Λ : Lorentz) (z : V) (x y : F) {k l : TreeN} (hk : L (k+l) n)
    (j : TreeN) : delayFrom r n d Λ z x y k l = num (span d k j) ↔ l = j := by
    rw [delayed r n d Λ z x y hk]
    exact ⟨fun h => (span_inj d k).mp (TreeR.natR_injective h),fun h => h ▸ rfl⟩

theorem duration (Λ : Lorentz) (z : V) (x : F) (i : Bool)
    {k l : TreeN} (hk : L (k+l) n) :
    let point := fun j => samplePoint Λ z x i (snapshot r n d i j)
    interval (point k) (point (k+l)) = num (span d k l)*num (span d k l) := by
    dsimp only [samplePoint]
    rw [covariance,CNNA.PaperESpace.axial,add_neg_cancel,neg_zero,add_zero,
        tick_snapshot r n d hk,tick_snapshot r n d (TreeN.le_trans (TreeN.le_add k l) hk),
        rowEnd,rowEnd,span_eq,← TreeN.add_assoc,natR_add (_+_) _,
        add_comm _ (num (span d k l)),add_assoc,add_neg_cancel,add_zero]

theorem synchronized (Λ : Lorentz) (z : V) (x y : F) (E : TreeN)
    {k l : TreeN} (hk : L (k+l) n) (age : TreeN → TreeN) :
    delayFrom r n (gaps E) Λ z x y k l * W =
        num (period E) * (bothBanks r n (gaps E) (k+l) + -bothBanks r n (gaps E) k) ∧
    delayFrom r n (gaps E) Λ z x y k l * W =
        num (period E) * metric (Λ.run (segment (chain p q k age) l)) (Λ.run unitTime) := by
    rw [delayed r n (gaps E) Λ z x y hk,fixed_span,natR_mul,mul_comm (num l),
        mul_assoc,observer,(chain_total p q k age l).1,
        (both_read r n (gaps E) hk Λ age).2,
        (both_read r n (gaps E) (TreeN.le_trans (TreeN.le_add k l) hk) Λ age).2,
        natR_add,right_distrib,add_comm (num k*W),add_assoc,add_neg_cancel,add_zero]
    exact ⟨rfl,rfl⟩

end CNNA.PaperEClock
