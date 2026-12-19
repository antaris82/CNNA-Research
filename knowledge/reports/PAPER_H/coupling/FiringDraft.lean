import MutualReadDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.Firing
open JoinedStar JoinedMean SharedTicks MutualRead

local notation "I" => Child (r248Arity TreeN.zero)
variable (p : OmegaNode TreeN.zero) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "M" => keep p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "u" => M (U (Interleave.lost p i))
local notation "v" => M (V (ReverseRead.lost p i))

variable (f g : OmegaHaarNamedEnergyCompletion p → Prop) (c d : Bool)

def state (j k : Bool) := prep p i (j ^^ c) (k ^^ d)

def act (j : Bool) (x y : H) :=
    if j then f (M (U x)) ∧ y = first p x
    else g (M (V x)) ∧ y = second p i x

local notation "X" => state p i c d
local notation "Act" => act p i f g

theorem upper (hf : Responds p i f u c) (j k : Bool) (y : H) :
    Act true (X j k) y ↔ j = true ∧ y = X j (!k) := by
    change (f _ ∧ y = first p _) ↔ _
    rw [state,state,upper_output,hf,upper_block]
    cases j <;> cases k <;> cases c <;> cases d <;> rfl

theorem lower (hg : Responds p i g v d) (j k : Bool) (y : H) :
    Act false (X j k) y ↔ k = true ∧ y = X (!j) k := by
    change (g _ ∧ y = second p i _) ↔ _
    rw [state,state,lower_output,hg,lower_block]
    cases j <;> cases k <;> cases c <;> cases d <;> rfl

theorem ready (hf : Responds p i f u c) (hg : Responds p i g v d)
    (j : Bool) (y : H) :
    Act j (X true true) y ↔ y = X j (!j) := by
    cases j
    · rw [lower p i f g c d hg,eq_self,true_and]
      <;> rfl
    · rw [upper p i f g c d hf,eq_self,true_and]

theorem forced (hf : Responds p i f u c) (hg : Responds p i g v d)
    (j k : Bool) (y : H) :
    Act k (X j (!j)) y ↔ k = j ∧ y = X true true := by
    cases k <;> cases j <;>
      simp only [upper p i f g c d hf,lower p i f g c d hg,Bool.not_true,Bool.not_false,
        Bool.true_eq_false,Bool.false_eq_true,false_and,true_and]

theorem silent (hf : Responds p i f u c) (hg : Responds p i g v d)
    (j : Bool) (y : H) :
    ¬ Act j (X false false) y := by
    cases j
    · rw [lower p i f g c d hg]
      exact fun h => Bool.noConfusion h.1
    · rw [upper p i f g c d hf]
      exact fun h => Bool.noConfusion h.1

theorem two_actions (hf : Responds p i f u c) (hg : Responds p i g v d)
    (j k : Bool) (y : H) :
    (∃ w, Act j (X true true) w ∧ Act k w y) ↔ k = j ∧ y = X true true := by
    constructor
    · rintro ⟨w,hw,hy⟩
      rw [(ready p i f g c d hf hg j w).mp hw] at hy
      exact (forced p i f g c d hf hg j k y).mp hy
    · intro h
      exact ⟨_,(ready p i f g c d hf hg j _).mpr rfl,
        (forced p i f g c d hf hg j k y).mpr h⟩

theorem no_change (hf : Responds p i f u c) (hg : Responds p i g v d)
    (choose : H → Bool) (w y : H)
    (h : Act (choose (X true true)) (X true true) w)
    (k : Act (choose w) w y) :
    y = X true true ∧ choose w = choose (X true true) ∧ choose y = choose w := by
    have e := (two_actions p i f g c d hf hg _ _ _).mp ⟨w,h,k⟩
    exact ⟨e.2,e.1,(congrArg choose e.2).trans e.1.symm⟩

theorem four_actions (hf : Responds p i f u c) (hg : Responds p i g v d) (j : Bool) :
    Act j (X true true) (X j (!j)) ∧ Act j (X j (!j)) (X true true) ∧
    Act (!j) (X true true) (X (!j) j) ∧ Act (!j) (X (!j) j) (X true true) := by
    have h := (ready p i f g c d hf hg (!j) (X (!j) j))
    have k := (forced p i f g c d hf hg (!j) (!j) (X true true))
    rw [Bool.not_not] at h k
    exact ⟨(ready p i f g c d hf hg j _).mpr rfl,
      (forced p i f g c d hf hg j j _).mpr ⟨rfl,rfl⟩,h.mpr rfl,k.mpr ⟨rfl,rfl⟩⟩

end LocalStar.Rootless.Firing
