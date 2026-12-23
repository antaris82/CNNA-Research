import Herald12Order

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.PaperEClock
namespace CNNA.PaperEHerald

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "Q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "P" => CNNA.PaperEActivation.price
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "zN" => TreeZ.ofN
local notation "w" => CNNA.PaperESpace.stream
local notation "G" => ffDRPRecordGain apparatus u
local notation "D" => ffDRPRecordCoordinates

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

open CNNA.NullScreen CNNA.PaperEScreen
local notation "V" => R175Coordinates
local notation "num" => (TreeR.natR : TreeN → F)
local notation "scale" => MemoryDuration.elapsed

def sourceTag (t : TreeN) := band (level r (runAt r n d t))

theorem frozen (t : TreeN) :
    let b := variableBudget r.a r.b n d
    runAt r n d (b+t) = runAt r n d b := by
  let b := variableBudget r.a r.b n d
  let g := CNNA.PaperERegeneration.machine p r.c r.g (routed p r.c r.T r.z r.a r.b) r.κ r.K
  have stop : g (runAt r n d b) = runAt r n d b := by
    have e := CNNA.PaperERegeneration.realized p r.c r.g
      (routed p r.c r.T r.z r.a r.b) r.κ r.K (wire p r.c r.z n d) b o
    rw [TreeN.add_zero] at e
    change runAt r n d b = _ at e
    rw [e]
    rfl
  change runAt r n d (b+t) = runAt r n d b
  induction t with
  | nil => change runAt r n d (b+o) = _; rw [TreeN.add_zero]
  | cons a t ih =>
    cases a
    change runAt r n d (b+s t) = _
    rw [TreeN.add_succ]
    exact (congrArg g ih).trans stop

theorem available {k : TreeN} (hk : L (s k) n) :
    L (s (lead d k)) (variableBudget r.a r.b n d) :=
  TreeN.le_trans (lead_prior d (TreeN.lt_of_succ_le hk)) (TreeN.le_add_left _ _)

theorem no_clock : aligned n d (sourceTag r n d) := by
  intro t
  rcases TreeN.le_or_lt t (variableBudget r.a r.b n d) with ht|ht
  · exact exact_tag r n d ht
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := TreeN.exists_of_le (TreeN.le_of_lt ht)
    rw [sourceTag,hj,frozen] at hm
    obtain ⟨k,hk,h⟩ := (exact_tag r n d (TreeN.le_refl _)).mp hm
    have hu := TreeN.lt_of_succ_le (available r n d hk)
    rw [h] at hu
    exact False.elim (TreeN.lt_irrefl _ hu)
  · rintro ⟨k,hk,rfl⟩
    exact False.elim (TreeN.not_lt_of_le (TreeN.le_trans (TreeN.le_succ _) (available r n d hk)) ht)

def hold (k : TreeN) := s (d (s (s (tick k))) + d (s (s (s (tick k)))))

theorem to_end (k : TreeN) : s (lead d k) + hold d k = elapsed d (tick (s k)) := by
  change _ = s (s (lead d k) + d (s (s (tick k)))) + d (s (s (s (tick k))))
  rw [hold,TreeN.add_succ,← TreeN.add_assoc,← TreeN.succ_add]

def distance (k l : TreeN) := tick l + pauseSum d (s (s (tick k))) (tick l)

theorem source_delay (k l : TreeN) :
    s (lead d (k+l)) = s (lead d k) + distance d k l := by
  rw [lead,lead,distance,tick_sum,← TreeN.succ_add,← TreeN.succ_add,
    padded_rounds,TreeN.succ_add]

theorem fixed_delay (E k l : TreeN) :
    distance (gaps E) k l = l * period E := by
  have h (i : TreeN) : lead (gaps E) i = s (s (elapsed (gaps E) (tick i))) := by
    change s (s (elapsed (gaps E) (tick i)) + gaps E (tick i)) + gaps E (s (tick i)) = _
    rw [(pattern E i).1,(pattern E i).2.1,TreeN.add_zero,TreeN.add_zero]
  have he := source_delay (gaps E) k l
  rw [h,h,span_eq,fixed_span,← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add] at he
  exact TreeN.add_left_cancel he.symm

def point (Λ : Lorentz) (z : V) (x : F) (i : Bool) (t : TreeN) :=
  samplePoint Λ z x i (runAt r n d (s t))

theorem time_from_tags {E : TreeN → Prop} (he : aligned n d E)
    {k l t v : TreeN} (hk : ordinal E k t) (hl : ordinal E (k+l) v)
    (Λ : Lorentz) (z : V) (x : F) (i : Bool)
    (f : TreeN → F) (hf : ∀ a b, f (a+b) = f a+f b) :
    let Y := point r n d Λ z x i
    interval (Y t) (Y v) = num (distance d k l)*num (distance d k l) ∧
    f u * (metric (delta z (Y v)) (Λ.run unitTime) + -metric (delta z (Y t)) (Λ.run unitTime)) = f (distance d k l) := by
  obtain ⟨hb,rfl⟩ := (indexed n d he _ _).mp hk
  obtain ⟨hc,rfl⟩ := (indexed n d he _ _).mp hl
  have bt := (read_clock r n d (available r n d hb) i).1
  have ct := (read_clock r n d (available r n d hc) i).1
  dsimp only [point,samplePoint]
  constructor
  · rw [covariance,CNNA.PaperESpace.axial,add_neg_cancel,neg_zero,add_zero,bt,ct,source_delay,natR_add,
        add_comm _ (num (distance d k l)),add_assoc,add_neg_cancel,add_zero]
  · rw [CNNA.PaperESpace.frame,CNNA.PaperESpace.frame,remove_origin,remove_origin,
      observer,observer,one_factor f hf (distance d k l),units]
    change f u * (num (ticks _ i) + -num (ticks _ i)) = _
    rw [bt,ct,source_delay,natR_add,add_comm _ (num (distance d k l)),add_assoc,add_neg_cancel,add_zero]

end CNNA.PaperEHerald
