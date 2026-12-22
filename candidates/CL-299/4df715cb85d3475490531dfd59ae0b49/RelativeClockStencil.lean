import NativeClockFilter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NativeClockFilter CNNA.TreeCellCoordinates CNNA.ClockAxis CNNA.PaperFNativeSampling
namespace CNNA.RelativeClockStencil

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
abbrev Profile := TreeZ → F

def doubled (j r : TreeZ) : TreeZ := j+j+r
def pull (r : TreeZ) (f : Profile) : Profile := fun j => f (doubled j r)

theorem doubled_next (j r : TreeZ) : doubled (j+𝟙) r = doubled j r+𝟙+𝟙 := by
    unfold doubled
    rw [add_add_add_comm,add_assoc (j+j),add_comm (𝟙+𝟙) r,← add_assoc (j+j),← add_assoc]

theorem doubled_prev (j r : TreeZ) : doubled (j+ -𝟙) r = doubled j r+ -𝟙+ -𝟙 := by
    unfold doubled
    rw [add_add_add_comm,add_assoc (j+j),add_comm ((-𝟙)+(-𝟙)) r,← add_assoc (j+j),← add_assoc]

def fullStep (a : F) (f : Profile) : Profile := fun j =>
    a*(f (j+ -𝟙+ -𝟙)+(f j+f j)+f (j+𝟙+𝟙))

def halfStep (a : F) (f : Profile) : Profile := fun j =>
    a*(f (j+ -𝟙)+(f j+f j)+f (j+𝟙))

theorem step_pull (a : F) (r : TreeZ) (f : Profile) :
        pull r (fullStep a f) = halfStep a (pull r f) := by
    funext j
    unfold pull fullStep halfStep
    dsimp only
    rw [doubled_next,doubled_prev]

def fullPower (a : F) (f : Profile) : TreeN → Profile
    | [] => f
    | _::n => fullStep a (fullPower a f n)

def halfPower (a : F) (f : Profile) : TreeN → Profile
    | [] => f
    | _::n => halfStep a (halfPower a f n)

theorem power_pull (a : F) (r : TreeZ) (f : Profile) (n : TreeN) :
        pull r (fullPower a f n) = halfPower a (pull r f) n := by
    induction n with
    | nil => rfl
    | cons c n ih => rw [fullPower,halfPower,step_pull,ih]

def fullFilter (a : F) (f : Profile) : TreeN → Profile
    | [] => f
    | _::n => fun j => fullFilter a f n j+scaleCoeff (s n)*fullPower a f (s n) j

def halfFilter (a : F) (f : Profile) : TreeN → Profile
    | [] => f
    | _::n => fun j => halfFilter a f n j+scaleCoeff (s n)*halfPower a f (s n) j

theorem filter_pull (a : F) (r : TreeZ) (f : Profile) (n : TreeN) :
        pull r (fullFilter a f n) = halfFilter a (pull r f) n := by
    induction n with
    | nil => rfl
    | cons c n ih =>
      funext j
      change fullFilter a f n (doubled j r)+scaleCoeff (s n)*fullPower a f (s n) (doubled j r) =
        halfFilter a (pull r f) n j+scaleCoeff (s n)*halfPower a (pull r f) (s n) j
      rw [show fullFilter a f n (doubled j r) = halfFilter a (pull r f) n j from congrFun ih j,
        show fullPower a f (s n) (doubled j r) = halfPower a (pull r f) (s n) j from congrFun (power_pull a r f (s n)) j]

def mask (q : TreeZ → Bool) (f : Profile) : Profile :=
    fun j => if q j then f j else 𝟘

theorem mask_pull (q : TreeZ → Bool) (r : TreeZ) (f : Profile) :
        pull r (mask q f) = mask (fun j => q (doubled j r)) (pull r f) := rfl

def compressed (a : F) (q : TreeZ → Bool) (f : Profile) (n : TreeN) : Profile :=
    mask q (fullFilter a (mask q f) n)

theorem compressed_pull (a : F) (q : TreeZ → Bool) (r : TreeZ) (f : Profile) (n : TreeN) :
        pull r (compressed a q f n) =
        mask (fun j => q (doubled j r))
          (halfFilter a (mask (fun j => q (doubled j r)) (pull r f)) n) := by
    rw [compressed,mask_pull,filter_pull,mask_pull]

def supported (J : TreeN) (f : Profile) : Prop := ∀ j, TreeN.PathLT J (TreeZ.absN j) → f j=𝟘

theorem half_support (a : F) (J : TreeN) (f : Profile) (h : supported J f) :
        supported (s J) (halfStep a f) := by
    intro j hj
    have hc : TreeN.PathLT J (TreeZ.absN j) := TreeN.lt_trans (TreeN.lt_succ_self _) hj
    have hp : TreeN.PathLT J (TreeZ.absN (j+ -𝟙)) := by
      exact TreeN.lt_of_succ_le (TreeN.le_of_lt_succ (TreeN.lt_of_lt_of_le hj (radius_from_prev j)))
    have hn : TreeN.PathLT J (TreeZ.absN (j+𝟙)) := by
      exact TreeN.lt_of_succ_le (TreeN.le_of_lt_succ (TreeN.lt_of_lt_of_le hj (radius_from_next j)))
    rw [halfStep,h _ hc,h _ hp,h _ hn,add_zero,add_zero,add_zero,mul_zero]

theorem half_power_support (a : F) (J : TreeN) (f : Profile) (h : supported J f) (n : TreeN) :
        supported (J+n) (halfPower a f n) := by
    induction n with
    | nil =>
      change supported (J+o) f
      rwa [TreeN.add_zero]
    | cons c n ih =>
      cases c
      change supported (J+s n) (halfStep a (halfPower a f n))
      rw [TreeN.add_succ]
      exact half_support a _ _ ih

theorem half_filter_support (a : F) (J : TreeN) (f : Profile) (h : supported J f) (n : TreeN) :
        supported (J+n) (halfFilter a f n) := by
    induction n with
    | nil =>
      change supported (J+o) f
      rwa [TreeN.add_zero]
    | cons c n ih =>
      cases c
      intro j hj
      change TreeN.PathLT (J+s n) (TreeZ.absN j) at hj
      have hh : TreeN.PathLT (J+n) (TreeZ.absN j) :=
        TreeN.lt_trans (TreeN.lt_succ_self _) (by rwa [← TreeN.add_succ])
      change halfFilter a f n j+scaleCoeff (s n)*halfPower a f (s n) j = 𝟘
      rw [ih j hh,half_power_support a J f h (s n) j hj,mul_zero,add_zero]

def evenCut (x : C) : C := (x.1,𝟘)

theorem boundary_order_mismatch (x : C) :
        evenCut (B (B (evenCut x))) = evenCut x ∧
        evenCut (B (evenCut (B (evenCut x)))) = czero := by
    exact ⟨rfl,rfl⟩

theorem noncommuting_boundary (x : C) (h : x.1 ≠ 𝟘) :
        evenCut (B (B (evenCut x))) ≠ evenCut (B (evenCut (B (evenCut x)))) := by
    intro eq
    exact h (congrArg Prod.fst eq)

end CNNA.RelativeClockStencil
