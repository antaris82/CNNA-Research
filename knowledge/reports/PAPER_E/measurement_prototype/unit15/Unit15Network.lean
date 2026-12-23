import Unit15Reversal
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)

def Bank (p : N) : TreeN → Type
  | [] => V p
  | _::n => Bank p n × Bank p n

def scan (p : N) (g : FFLateralSite) :
    (n : TreeN) → (V p → V p) → Bank p n → Bank p n
  | [],h,x => h x
  | _::n,h,x => (scan p g n (wire p g 𝟙 𝟘 ∘ h) x.1,scan p g n (wire p g 𝟙 𝟙 ∘ h) x.2)

def recover (p : N) (g : FFLateralSite) :
    (n : TreeN) → (V p → V p) → Bank p n → Bank p n
  | [],h,x => h x
  | _::n,h,x => (recover p g n (h ∘ unwire p g 𝟙 𝟘) x.1,recover p g n (h ∘ unwire p g 𝟙 𝟙) x.2)

def scale (q : C) : (n : TreeN) → Bank p n → Bank p n
  | [], x => externalScalar p q x
  | _::n, x => (scale q n x.1,scale q n x.2)

def addBank : (n : TreeN) → Bank p n → Bank p n → Bank p n
  | [],x,y => plus p x y
  | _::n,x,y => (addBank n x.1 y.1,addBank n x.2 y.2)

def join (q r : C) : C := (q.1+r.1,q.2+r.2)

def form : (n : TreeN) → Bank p n → Bank p n → C
  | [],x,y => externalHermitian p x y
  | _::n,x,y => join (form n x.1 y.1) (form n x.2 y.2)

def meter : (n : TreeN) → Bank p n → F
  | [],x => lamp p g x.1 + lamp p g x.2
  | _::n,x => meter n x.1 + meter n x.2

structure Iso (n : TreeN) (f h : Bank p n → Bank p n) : Prop where
  back : ∀ x, h (f x) = x
  forth : ∀ x, f (h x) = x
  sum : ∀ x y, f (addBank p n x y) = addBank p n (f x) (f y)
  scalar : ∀ q x, f (scale p q n x) = scale p q n (f x)
  inner : ∀ x y, form p n (f x) (f y) = form p n x y

theorem next_iso {h r : V p → V p} (hh : Iso p o h r) (z : F) :
    Iso p o (wire p g 𝟙 z ∘ h) (r ∘ unwire p g 𝟙 z) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
  · exact (congrArg r (wire_inverse p g 𝟙 z (h x)).1).trans (hh.back x)
  · exact (congrArg (wire p g 𝟙 z) (hh.forth (unwire p g 𝟙 z x))).trans (wire_inverse p g 𝟙 z x).2
  · exact (congrArg (wire p g 𝟙 z) (hh.sum x y)).trans (wire_add p g _ _ _ _)
  · exact (congrArg (wire p g 𝟙 z) (hh.scalar q x)).trans (wire_scalar p g _ _ _ _)
  · exact (wire_pair p g _ _ (h x) (h y)).trans (hh.inner x y)

theorem cascade (n : TreeN) (h r : V p → V p) (hh : Iso p o h r) :
    Iso p n (scan p g n h) (recover p g n r) := by
  induction n generalizing h r with
  | nil => exact hh
  | cons i n ih =>
    have l := ih _ _ (next_iso p g hh 𝟘)
    have t := ih _ _ (next_iso p g hh 𝟙)
    refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
    · exact Prod.ext (l.back x.1) (t.back x.2)
    · exact Prod.ext (l.forth x.1) (t.forth x.2)
    · exact Prod.ext (l.sum x.1 y.1) (t.sum x.2 y.2)
    · exact Prod.ext (l.scalar q x.1) (t.scalar q x.2)
    · have e := congr (congrArg join (l.inner x.1 y.1)) (t.inner x.2 y.2)
      exact e

theorem unitary (n : TreeN) : Iso p n (scan p g n id) (recover p g n id) :=
  cascade p g n id id ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end CNNA.PaperEUnit
