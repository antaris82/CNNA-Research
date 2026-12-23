import PadWire
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion
open CNNA.PaperEService
namespace CNNA.PaperEPadding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "Ready" => ffDRPPhaseReady
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)

open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
variable {p} {c : Site} {W : H p → H p} {z : TreeZ} {n a b k t u : TreeN} {i : Bool} {κ K : F}
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
local notation "loc" => CNNA.PaperESpace.port
local notation "w" => CNNA.PaperESpace.stream
variable {T R : H p → H p} {d : TreeN → TreeN} {f : TreeN → C} {J : TreeN}

def lag : TreeN → (TreeN → TreeN) → TreeN → TreeN
    | [],d,t => d t
    | _::_,_,[] => o
    | _::a,d,_::t => lag a d t

theorem lag_zero (d : TreeN → TreeN) (hl : TreeN.PathLT t a) : lag a d t = o := by
    induction a generalizing t with
    | nil => exact False.elim (TreeN.not_lt_of_le (TreeN.zero_le _) hl)
    | cons h a ih =>
        cases h
        cases t with
        | nil => rfl
        | cons b t =>
            cases b
            exact ih (TreeN.lt_of_succ_le (TreeN.le_of_lt_succ hl))

theorem lag_add (a : TreeN) (d : TreeN → TreeN) (t : TreeN) : lag a d (a+t) = d t := by
    induction a with
    | nil => change lag o d (o+t) = _; rw [TreeN.zero_add]; rfl
    | cons h a ih =>
        cases h
        change lag (s a) d (s a+t) = _
        rw [TreeN.succ_add]
        exact ih

theorem clock_pre (d : TreeN → TreeN) (hl : L t a) : clock (lag a d) t = t := by
    induction t with
    | nil => rfl
    | cons h t ih =>
        cases h
        change s (clock (lag a d) t) + lag a d t = _
        rw [lag_zero d (TreeN.lt_of_succ_le hl),TreeN.add_zero,ih (TreeN.le_trans (TreeN.le_succ _) hl)]
        rfl

theorem clock_add (a : TreeN) (d : TreeN → TreeN) (t : TreeN) :
    clock (lag a d) (a+t) = a+clock d t := by
    induction t with
    | nil =>
        change clock (lag a d) (a+o) = a+o
        rw [TreeN.add_zero,clock_pre d (TreeN.le_refl _)]
    | cons b t ih =>
        cases b
        change clock (lag a d) (a+s t) = a+(s (clock d t)+d t)
        rw [TreeN.add_succ]
        change s (clock (lag a d) (a+t)) + lag a d (a+t) = _
        rw [ih,lag_add,← TreeN.add_succ,TreeN.add_assoc]

theorem clock_mono (d : TreeN → TreeN) (h : L t n) : L (clock d t) (clock d n) := by
    induction n with
    | nil =>
        rw [TreeN.le_antisymm h (TreeN.zero_le _)]
        exact TreeN.le_refl _
    | cons b n ih =>
        cases b
        rcases TreeN.eq_or_lt_of_le h with eq|lt
        · rw [eq]; exact TreeN.le_refl _
        · exact TreeN.le_trans (ih (TreeN.le_of_lt_succ lt))
            (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_add (s (clock d n)) (d n)))

variable (hh : Native p c U U T R)
include hh

theorem stretch (z : TreeZ) (a b : TreeN) (f : TreeN → C) (i : Bool)
    (d : TreeN → TreeN) {m : TreeN} (hl : L (s t) n) (hm : L m (d t)) :
    signal p c T z a b (clock d n) (paddedStream d f) i
        (path a b i + (s (clock d t) + m)) =
    dose (mode (f (s t)) i) +
        signal p c T z a b (clock d n) (paddedStream d f) i (path a b i + clock d t) := by
    have hu : L (s (clock d t) + d t) (clock d n) := clock_mono d hl
    induction m with
    | nil =>
        change signal p c T z a b _ _ i (path a b i + (s (clock d t) + o)) = _
        rw [TreeN.add_zero,TreeN.add_succ,arrives hh z a b _ i
            (TreeN.le_trans (TreeN.le_add _ _) hu),at_tick]
    | cons h m ih =>
        cases h
        have hle := TreeN.le_trans (TreeN.add_le_add_left (s (clock d t)) hm) hu
        change L (s (clock d t)+s m) (clock d n) at hle
        rw [TreeN.add_succ] at hle
        change signal p c T z a b _ _ i (path a b i + (s (clock d t) + s m)) = _
        rw [TreeN.add_succ,TreeN.add_succ,arrives hh z a b _ i hle,in_gap f hm,
            ih (TreeN.le_trans (TreeN.le_succ _) hm)]
        have hz : mode (𝟘,𝟘) i = 𝟘 := by cases i <;> rfl
        rw [hz,dose,zero_mul,zero_mul,zero_add]

theorem fixed_bank (z : TreeZ) (a b : TreeN) (i : Bool) (d : TreeN → TreeN)
    (hf : f o = (𝟘,𝟘)) (hl : L t n) :
    signal p c T z a b (clock d n) (paddedStream d f) i (path a b i + clock d t) =
    signal p c T z a b n f i (path a b i + t) := by
    induction t with
    | nil =>
        change signal p c T z a b _ _ i (path a b i + o) =
            signal p c T z a b _ _ i (path a b i + o)
        rw [TreeN.add_zero,pre hh z _ _ (TreeN.le_refl _) rfl,pre hh z _ _ (TreeN.le_refl _) hf]
    | cons h t ih =>
        cases h
        change L (s t) n at hl
        change signal p c T z a b _ _ i (path a b i + (s (clock d t)+d t)) =
            signal p c T z a b _ _ i (path a b i + s t)
        rw [stretch hh z a b f i d hl (TreeN.le_refl _),TreeN.add_succ,arrives hh z a b f i hl,
            ih (TreeN.le_trans (TreeN.le_succ _) hl)]

theorem inserted (z : TreeZ) (a b n : TreeN) (i : Bool) (d : TreeN → TreeN)
    (hf : f o = (𝟘,𝟘)) :
    Flat (signal p c T z a b n f i)
      (signal p c T z a b (clock d n) (paddedStream d f) i)
      (lag (path a b i) d) (path a b i + n) := by
    intro t ht r hr
    rcases TreeN.le_or_lt (path a b i) t with he|he
    · obtain ⟨k,rfl⟩ := TreeN.exists_of_le he
      rw [lag_add] at hr
      rw [← TreeN.add_succ] at ht
      have hk := TreeN.le_of_add_le_add_left ht
      rw [clock_add,← TreeN.add_succ,TreeN.add_assoc,stretch hh z a b f i d hk hr,
          fixed_bank hh z a b i d hf (TreeN.le_trans (TreeN.le_succ _) hk),arrives hh z a b f i hk]
    · rw [lag_zero d he] at hr
      have he' := TreeN.succ_le_of_lt he
      rw [TreeN.le_antisymm hr (TreeN.zero_le _),TreeN.add_zero,clock_pre d (TreeN.le_of_lt he),
          pre hh z _ _ he' rfl,pre hh z _ _ he' hf]

end CNNA.PaperEPadding
