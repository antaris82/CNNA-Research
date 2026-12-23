import PadPair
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

def paddedStream (d : TreeN → TreeN) (f : TreeN → C) : TreeN → C
    | [] => (𝟘,𝟘)
    | _::r => match pointer d r with
        | (j,[]) => f (s j)
        | (_,_::_) => (𝟘,𝟘)

theorem at_tick (d : TreeN → TreeN) (f : TreeN → C) (t : TreeN) :
    paddedStream d f (s (clock d t)) = f (s t) := by
    change paddedStream d f (UnitChild.only::clock d t) = _
    rw [paddedStream,point_end]
    rfl

theorem in_gap (f : TreeN → C) (h : L (s u) (d t)) :
    paddedStream d f (s (s (clock d t)+u)) = (𝟘,𝟘) := by
    obtain ⟨b,hb⟩ := TreeN.exists_of_le h
    have e : pointer d (s (clock d t)) = (s t,u+s b) := by
        rw [point_next,point_end,TreeN.add_succ,← TreeN.succ_add,← hb]; rfl
    change paddedStream d f (UnitChild.only::(s (clock d t)+u)) = _
    rw [paddedStream,point_add u (s b) e]
    rfl

def routed (p : N) (c : Site) (T : H p → H p) (z : TreeZ) (a b : TreeN) :=
    recordStep p c T (loc z true b) (loc z false a)

def path (a b : TreeN) (i : Bool) := if i then b else a

def mode (v : C) (i : Bool) : F := if i then v.1 else v.2

def field (p : N) (c : Site) (T : H p → H p) (z : TreeZ) (a b : TreeN)
    (x : H p) (i : Bool) (t : TreeN) :=
    mode (cell p c (travel T x t) (loc z i (path a b i))) i

def signal (p : N) (c : Site) (T : H p → H p) (z : TreeZ) (a b : TreeN)
    (J : TreeN) (f : TreeN → C) (i : Bool) :=
    drv p c (routed p c T z a b) (shifted p c z J f) i

variable (hh : Native p c U U T R)
include hh

theorem across (z : TreeZ) (a b : TreeN) (x : H p) (i : Bool) (t r : TreeN) :
    bank p c i (travel (routed p c T z a b) x (t+r)) r t =
    drv p c (routed p c T z a b) x i t := by
    induction t generalizing r with
    | nil => rfl
    | cons h t ih =>
        cases h
        have hfield (l : TreeN) :
            read p c i l (travel (routed p c T z a b) x (s t+l)) =
              field p c T z a b x i (s t) := by
            have he := history hh (loc z true b) (loc z false a) x t l
            cases i
            · exact he.2
            · exact he.1
        have he (l : TreeN) :
            bank p c i (travel (routed p c T z a b) x (s t+l)) l (s t) =
              dose (field p c T z a b x i (s t)) + drv p c (routed p c T z a b) x i t := by
            change dose (read p c i l (travel (routed p c T z a b) x (s t+l))) +
              bank p c i (travel (routed p c T z a b) x (s t+l)) (s l) t = _
            rw [hfield,TreeN.succ_add,← TreeN.add_succ,ih]
        have hz := he o
        rw [TreeN.add_zero] at hz
        exact (he r).trans hz.symm

theorem input_step (z : TreeZ) (a b J : TreeN) (f : TreeN → C) (i : Bool) (t : TreeN) :
    signal p c T z a b J f i (s t) =
      dose (field p c T z a b (shifted p c z J f) i (s t)) + signal p c T z a b J f i t := by
    let x := shifted p c z J f
    change dose (read p c i o (travel (routed p c T z a b) x (s t))) +
        bank p c i (travel (routed p c T z a b) x (s t)) (s o) t = _
    have hz := history hh (loc z true b) (loc z false a) x t o
    rw [TreeN.add_zero] at hz
    have he := across hh z a b x i t (s o)
    rw [TreeN.add_succ,TreeN.add_zero] at he
    rw [he]
    cases i
    · rw [show read p c false o (travel (routed p c T z a b) x (s t)) = _ from hz.2]
      rfl
    · rw [show read p c true o (travel (routed p c T z a b) x (s t)) = _ from hz.1]
      rfl

theorem arrives (z : TreeZ) (a b : TreeN) (f : TreeN → C) (i : Bool) (hl : L (s t) J) :
    signal p c T z a b J f i (s (path a b i+t)) = dose (mode (f (s t)) i) +
        signal p c T z a b J f i (path a b i+t) := by
    rw [input_step hh]
    have he : field p c T z a b (shifted p c z J f) i (s (path a b i+t)) =
        mode (f (s t)) i := by
        rw [← TreeN.add_succ]
        have ha := shift_deliver hh z f b a hl
        cases i
        · have hr := congrArg Prod.snd ha; exact hr
        · have hr := congrArg Prod.fst ha; exact hr
    rw [he]

theorem pre (z : TreeZ) (J : TreeN) (f : TreeN → C) (hl : L t (path a b i))
    (hf : f o = (𝟘,𝟘)) : signal p c T z a b J f i t = 𝟘 := by
    induction t with
    | nil => rfl
    | cons h t ih =>
        cases h
        change signal p c T z a b J f i (s t) = _
        rw [input_step hh,ih (TreeN.le_trans (TreeN.le_succ _) hl)]
        have he : field p c T z a b (shifted p c z J f) i (s t) = 𝟘 := by
            rcases TreeN.eq_or_lt_of_le (show L (s t) (path a b i) from hl) with eq|lt
            · rw [eq,← TreeN.add_zero (path a b i)]
              have h₀ := shift_deliver hh z f b a (TreeN.zero_le J)
              rw [hf] at h₀
              cases i
              · exact congrArg Prod.snd h₀
              · exact congrArg Prod.fst h₀
            · have h₀ := shift_early hh z J f lt
              cases i
              · exact h₀.2
              · exact h₀.1
        rw [he,dose,zero_mul,zero_mul,zero_add]

end CNNA.PaperEPadding
