import StrictHistory
import Phase3_0236.CL234SwitchFutureEquivalence

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.JoinedStar
open LocalStar.Rootless.SharedTicks LocalStar.Rootless.SwitchFutureEquivalence
open CNNA.SignedResponseRead

namespace CNNA.PreferenceMargin

local notation "o" => TreeN.zero
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_energy p
local notation "M" => keep p i
local notation "run" => Alternate.execute p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "g" => value p i
local notation "rel" => SameFuture p i
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def switchRead (x y : H) :=
    (M x = M y ∧ M (U x) = M (U y) ∧ M (V (U x)) = M (V (U y))) ∨
    (M x = M y ∧ M (V x) = M (V y) ∧ M (U (V x)) = M (U (V y)))

theorem shifted (x y : H) (h : rel x y) (b : Bool) :
    rel (run x [b]) (run y [b]) := by
    intro w
    have hu (z : H) (v : List Bool) : run (run z [b]) v = run z (v ++ [b]) := by
        induction v with
        | nil => rfl
        | cons a t ih =>
            cases a <;> rw [List.cons_append,Alternate.execute,Alternate.execute,ih]
    rw [hu,hu]
    exact h _

theorem unshift (x y : H) (b : Bool) (h : rel (run x [b]) (run y [b])) :
    rel x y := by
    have h₁ := shifted p i _ _ h b
    have h₂ := shifted p i _ _ h₁ b
    have h₃ := shifted p i _ _ h₂ b
    have h₄ := shifted p i _ _ h₃ b
    have h₅ := shifted p i _ _ h₄ b
    cases b
    · change rel (first p (first p x)) (first p (first p y)) at h₅
      rwa [first_square,first_square] at h₅
    · change rel (second p i (second p i x)) (second p i (second p i y)) at h₅
      rwa [second_square,second_square] at h₅

theorem after_word (x y : H) (w : List Bool) : rel (run x w) (run y w) ↔ rel x y := by
    induction w with
    | nil => exact Iff.rfl
    | cons b w ih =>
        refine Iff.trans ?_ ih
        cases b
        · exact ⟨unshift p i _ _ false,fun h => shifted p i _ _ h false⟩
        · exact ⟨unshift p i _ _ true,fun h => shifted p i _ _ h true⟩

theorem sufficient (x y : H) (w : List Bool) :
    switchRead p i (run x w) (run y w) ↔ rel x y := by
    rw [switchRead,parent_child_iff,child_parent_iff,after_word]
    exact ⟨fun h => h.elim id id,Or.inl⟩

theorem gap_same (x y : H) (h : rel x y) (w : List Bool) : g (run x w) = g (run y w) := by
    have hg (z : H) : g z = E (M (U z)) + -E (M (V z)) := by
        rw [value,score,parent_read,child_read]
    have hu : M (U (run x w)) = M (U (run y w)) := h (false::w)
    have hv : M (V (run x w)) = M (V (run y w)) := h (true::w)
    rw [hg,hg,hu,hv]

theorem same_choices (x y : H) (h : rel x y) (e : F) (w : List Bool) :
    valid p i x e w ↔ valid p i y e w := by
    induction w with
    | nil => exact Iff.rfl
    | cons a t ih =>
        cases a <;> rw [valid,valid,ih,gap_same p i x y h t]

theorem retrospective (x y : H) (w : List Bool)
    (obs : switchRead p i (run x w) (run y w)) :
    (∀ v, g (run x v) = g (run y v)) ∧
    (∀ e v, valid p i x e v ↔ valid p i y e v) ∧
    (∀ u v, valid p i x 𝟘 u → valid p i y 𝟘 v → u.length = v.length → u = v) := by
    have h := (sufficient p i x y w).mp obs
    exact ⟨gap_same p i x y h,same_choices p i x y h,
        fun u v hu hv => unique p i y u v ((same_choices p i x y h 𝟘 u).mp hu) hv⟩

end CNNA.PreferenceMargin
