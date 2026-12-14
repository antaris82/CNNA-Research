import Phase3_0154.ExteriorComputablePhases
-- CL-45 (claim cbff6d08cd9541f3ade81ae76e726d0d): accepted candidate C45Trail.lean, body verbatim.

open CSR CRing TField TreeR ListOps

namespace LocalStar.Rootless

local notation "W" => R248Word TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "ℓ" => LocalStar.countL
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def c45Suffix (v w : W) : Prop := ∃ s : W, w = appL s v

theorem c45_suffix_refl (v : W) : c45Suffix v v := ⟨[],rfl⟩

theorem c45_suffix_trans {u v w : W} (h : c45Suffix u v) (g : c45Suffix v w) : c45Suffix u w := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨appL t s,(appL_assoc t s u).symm⟩

theorem c45_suffix_depth {u v : W} (h : c45Suffix u v) : TreeN.PathLE (ℓ u) (ℓ v) := by
  obtain ⟨s,rfl⟩ := h
  rw [LocalStar.countL_appL, TreeN.add_comm]
  exact TreeN.le_add _ _

theorem c45_suffix_eq_of_depth {u v : W} (h : c45Suffix u v) (d : ℓ u = ℓ v) : u = v := by
  obtain ⟨s,rfl⟩ := h
  cases s with
  | nil => rfl
  | cons c s =>
    rw [LocalStar.countL_appL, TreeN.add_comm] at d
    have hle : TreeN.PathLE (ℓ u + ℓ (c::s)) (ℓ u) := by rw [← d]; exact TreeN.le_refl _
    exact (TreeN.not_lt_of_le hle (TreeN.lt_add_succ _ _)).elim

theorem c45_suffix_laminar (o : N) {u v w : W} (h : c45Suffix u w) (g : c45Suffix v w) :
    c45Suffix u v ∨ c45Suffix v u := by
  have he := omegaSelectedCone_iff_suffix TreeN.zero o u w
  have ge := omegaSelectedCone_iff_suffix TreeN.zero o v w
  rcases omegaSelectedCone_overlap_comparable TreeN.zero o u v
    (omegaSelectedWordNode TreeN.zero o w) (he.mpr h) (ge.mpr g) with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem c45_incomp_extend (o : N) {u v u' v' : W} (h : ffIncomparable u v)
    (hu : c45Suffix u u') (hv : c45Suffix v v') : ffIncomparable u' v' := by
  constructor
  · intro hu'
    rcases c45_suffix_laminar o hu (c45_suffix_trans hv hu') with h' | h'
    · exact h.2 h'
    · exact h.1 h'
  · intro hv'
    rcases c45_suffix_laminar o (c45_suffix_trans hu hv') hv with h' | h'
    · exact h.2 h'
    · exact h.1 h'

theorem c45_incomp_eqdepth {u v : W} (d : ℓ u = ℓ v) (h : u ≠ v) : ffIncomparable u v :=
  ⟨fun g => h (c45_suffix_eq_of_depth g d.symm).symm, fun g => h (c45_suffix_eq_of_depth g d)⟩

local notation "L" => Child (r248Arity TreeN.zero)

theorem c45_letter_cases (c : L) : c = c₀ ∨ c = c₁ := by
  cases Child.zeroOrShift UnitChild.only c with
  | zero h => exact Or.inl h
  | shifted j h =>
    cases Child.zeroOrShift UnitChild.only j with
    | zero hj => exact Or.inr (h.trans (congrArg (Child.shift UnitChild.only) hj))
    | shifted k _ => exact (Child.zero_empty k).elim

def c45Bit (c : L) : Bool := decide (c = c₁)

theorem c45_below_cons (x : L) (v : W) : ffBelow v (c45Bit x) = x::v := by
  rcases c45_letter_cases x with rfl | rfl <;> rfl

inductive C45Trail : W → W → List FFHop → Prop
  | nil (v : W) : C45Trail v v []
  | cons (h : FFHop) {z : W} {ms : List FFHop} :
      C45Trail h.to z ms → C45Trail h.from z (h::ms)

theorem c45_trail_append {u v w : W} {xs ys : List FFHop}
    (h : C45Trail u v xs) (g : C45Trail v w ys) : C45Trail u w (xs++ys) := by
  induction h with
  | nil => exact g
  | cons h ht ih => exact C45Trail.cons h (ih g)

def c45Down : W → W → List FFHop
  | [], _ => []
  | c::s, v => c45Down s v ++ [⟨appL s v,c45Bit c,false⟩]

def c45Up : W → W → List FFHop
  | [], _ => []
  | c::s, v => ⟨appL s v,c45Bit c,true⟩ :: c45Up s v

theorem c45_down_trail (s v : W) : C45Trail v (appL s v) (c45Down s v) := by
  induction s with
  | nil => exact C45Trail.nil v
  | cons c s ih =>
    let h : FFHop := ⟨appL s v,c45Bit c,false⟩
    have hh := C45Trail.cons h (C45Trail.nil h.to)
    change C45Trail (appL s v) (ffBelow (appL s v) (c45Bit c)) [h] at hh
    rw [c45_below_cons] at hh
    exact c45_trail_append ih hh

theorem c45_up_trail (s v : W) : C45Trail (appL s v) v (c45Up s v) := by
  induction s with
  | nil => exact C45Trail.nil v
  | cons c s ih =>
    let h : FFHop := ⟨appL s v,c45Bit c,true⟩
    have hh := C45Trail.cons h ih
    change C45Trail (ffBelow (appL s v) (c45Bit c)) v (h::c45Up s v) at hh
    rw [c45_below_cons] at hh
    exact hh

theorem c45_down_count (s v : W) : ℓ (c45Down s v) = ℓ s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [c45Down,p3ps_count_append,ih]
    exact TreeN.add_one _

theorem c45_up_count (s v : W) : ℓ (c45Up s v) = ℓ s := by
  induction s with
  | nil => rfl
  | cons c s ih => exact congrArg TreeN.succ ih

theorem c45_down_station {s v : W} {m : FFHop} (h : m ∈ c45Down s v) :
    c45Suffix v m.station ∧ c45Suffix m.station (appL s v) ∧
      TreeN.PathLT (ℓ m.station) (ℓ (appL s v)) := by
  induction s with
  | nil => exact (List.not_mem_nil h).elim
  | cons c s ih =>
    rw [c45Down,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h₁,h₂,h₃⟩ := ih h
      exact ⟨h₁,c45_suffix_trans h₂ ⟨[c],rfl⟩,TreeN.lt_trans h₃ (TreeN.lt_succ_self _)⟩
    · have he := List.mem_singleton.mp h
      subst m
      exact ⟨⟨s,rfl⟩,⟨[c],rfl⟩,TreeN.lt_succ_self _⟩

theorem c45_up_station {s v : W} {m : FFHop} (h : m ∈ c45Up s v) :
    c45Suffix v m.station ∧ c45Suffix m.station (appL s v) ∧
      TreeN.PathLT (ℓ m.station) (ℓ (appL s v)) := by
  induction s with
  | nil => exact (List.not_mem_nil h).elim
  | cons c s ih =>
    rw [c45Up,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨⟨s,rfl⟩,⟨[c],rfl⟩,TreeN.lt_succ_self _⟩
    · obtain ⟨h₁,h₂,h₃⟩ := ih h
      exact ⟨h₁,c45_suffix_trans h₂ ⟨[c],rfl⟩,TreeN.lt_trans h₃ (TreeN.lt_succ_self _)⟩

end LocalStar.Rootless

