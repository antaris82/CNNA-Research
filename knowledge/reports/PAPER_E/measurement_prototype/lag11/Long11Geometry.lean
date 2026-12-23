import Long11Together
import Clock11Scale
import UniformSign

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag.Long

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "p" => D u
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 120000
set_option maxRecDepth 8192

open CNNA.PaperEClock CNNA.PaperEPadding CNNA.NullScreen CNNA.PaperEFront CNNA.SixArm
open CNNA.PaperESpace CNNA.OmegaCellTreeN
local notation "L" => TreeN.PathLE
local notation "V" => R175Coordinates
local notation "N" => OmegaNode o
local notation "Z" => TreeZ
local notation "zN" => TreeZ.ofN
local notation "el" => CNNA.PaperEPadding.clock
local notation "pathAt" => CNNA.PaperEPadding.path
variable {root : N}

theorem instance_exists (c : Site) (g : FFLateralSite) :
    ∃ r : Setup root, r.c = c ∧ r.g = g ∧ gain r ∧ 𝟙 < r.κ := by
  obtain ⟨T,R,h,_⟩ := ballistic_exists root c
  obtain ⟨a,t⟩ := CNNA.PaperEActivation.enough CNNA.PaperEActivation.price_pos
  exact ⟨⟨c,g,T,R,h,𝟘,u,u,𝟙+𝟙,num a⟩,rfl,rfl,
    ⟨CNNA.PaperEActivation.nonneg a,TreeR.le_of_lt t⟩,above TreeR.zero_lt_one⟩

def equalRun (r : Setup root) (m d : TreeN) : Setup root :=
  { r with z := 𝟘, a := m+d, b := m+d }

def movedRun (r : Setup root) (m d : TreeN) : Setup root :=
  { r with z := -zN d, a := m, b := (m+d)+d }

def station (r : Setup root) (i : Bool) :=
  port r.z i (pathAt r.a r.b i)

theorem locations (r : Setup root) (m d : TreeN) :
    station (equalRun r m d) false = -zN (m+d) ∧ station (equalRun r m d) true = zN (m+d) ∧
    station (movedRun r m d) false = -zN (m+d) ∧ station (movedRun r m d) true = zN (m+d) := by
  simp only [station,CNNA.PaperESpace.port,CNNA.PaperEPadding.path,equalRun,movedRun,Bool.false_eq_true,ite_true,ite_false,zero_add]
  refine ⟨trivial,trivial,?_,?_⟩
  · rw [add_comm (-zN d),← neg_add,← TreeZ.ofN_add]
  rw [TreeZ.ofN_add (m+d) d,add_comm (zN (m+d)),← add_assoc,neg_add_cancel,zero_add]

def firstInterval (r : Setup root) (n : TreeN) (pauses : TreeN → TreeN) (f : Z → F)
    (Λ : Lorentz) (z : V) :=
  let point := fun i => samplePoint Λ z (f (station r i)) i
    (runAt r n pauses (pilot r pauses i))
  interval (point false) (point true)

theorem at_start (r : Setup root) (n : TreeN) (hn : L u n) (pauses : TreeN → TreeN)
    (f : Z → F) (Λ : Lorentz) (z : V) (m : TreeN)
    (ha : station r false = -zN m) (hb : station r true = zN m) :
    firstInterval r n pauses f Λ z =
    CNNA.PaperESpace.pairAt f m r.a r.b (num (s (el pauses TreeN.two)))
      (num (s (el pauses TreeN.two))) Λ z := by
  have t (i : Bool) : ticks (runAt r n pauses (pilot r pauses i)) i = pilot r pauses i :=
    (read_clock r n pauses (pilot_saved r n pauses hn i) i).1
  unfold firstInterval
  dsimp only [samplePoint]
  rw [t,t,ha,hb,pilot,pilot,natR_add,natR_add,add_comm (num (pathAt _ _ false)),
    add_comm (num (pathAt _ _ true))]
  rfl

theorem signs_at_first (r : Setup root) (n : TreeN) (hn : L u n)
    (pauses : TreeN → TreeN) (f : Z → F) (m d : TreeN)
    (fixed : Fixed f d) (sep : 𝟘 < baseline f (m+d)) (short : TreeN.PathLT (m+m) d)
    (Λ : Lorentz) (z : V) :
    firstInterval (equalRun r m d) n pauses f Λ z < 𝟘 ∧
    𝟘 < firstInterval (movedRun r m d) n pauses f Λ z := by
  obtain ⟨ha,hb,hc,hd⟩ := locations r m d
  rw [at_start _ n hn _ _ _ _ _ ha hb,at_start _ n hn _ _ _ _ _ hc hd]
  have e := cast_lt short
  rw [natR_add] at e
  let t := num (s (el pauses TreeN.two))
  exact CNNA.PaperESpace.sufficient (x:=t) (y:=t) fixed (TreeR.le_refl 𝟘)
    (by rw [neg_zero,add_neg_cancel];exact TreeR.le_refl _)
    (by rw [add_neg_cancel];exact TreeR.le_refl _) sep (by rw [add_zero];exact e) Λ z

end CNNA.PaperELag.Long
