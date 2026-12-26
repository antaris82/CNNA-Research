import Rootless_F0_A0.PrimitiveOmegaCore

open LocalStar.Rootless

namespace CNNA.SignedBranches

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def even : TreeN → TreeN
    | [] => o
    | _ :: m => s (s (even m))

def nonnegative (n : TreeN) : TreeZ := ⟨n,o,Or.inr rfl⟩
def negative (n : TreeN) : TreeZ := ⟨o,s n,Or.inl rfl⟩

def encode (z : TreeZ) : TreeN :=
    match z.neg with
    | [] => even z.pos
    | _ :: m => s (even m)

def away (z : TreeZ) : TreeZ :=
    match z.neg with
    | [] => nonnegative (s z.pos)
    | _ :: m => negative (s m)

def decode : TreeN → TreeZ
    | [] => nonnegative o
    | _ :: [] => negative o
    | _ :: _ :: m => away (decode m)

theorem advance (z : TreeZ) : encode (away z) = s (s (encode z)) := by
    obtain ⟨u,v,_⟩ := z
    cases v <;> rfl

theorem encode_decode : ∀ n : TreeN, encode (decode n) = n
    | [] => rfl
    | UnitChild.only :: [] => rfl
    | UnitChild.only :: UnitChild.only :: m => by
        change encode (away (decode m)) = s (s m)
        rw [advance,encode_decode m]

theorem decode_even (n : TreeN) : decode (even n) = nonnegative n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change away (decode (even n)) = nonnegative (s n)
        rw [ih]
        rfl

theorem decode_odd (n : TreeN) : decode (s (even n)) = negative n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change away (decode (s (even n))) = negative (s n)
        rw [ih]
        rfl

theorem decode_encode (z : TreeZ) : decode (encode z) = z := by
    obtain ⟨u,v,h⟩ := z
    cases v with
    | nil => exact decode_even u
    | cons d n =>
        cases d
        have hu : u = o := h.resolve_right (TreeN.succ_ne_zero n)
        subst u
        exact decode_odd n

variable (axis : TreeN)
local notation "V" => OmegaNode axis

def child (v : V) (z : TreeZ) : V := omegaStep axis v (encode z)

def label (w : V) : TreeZ := decode (omegaIncoming axis w)

theorem parent_child (v : V) (z : TreeZ) : omegaParent axis (child axis v z) = v :=
    omegaParent_step axis v (encode z)

theorem label_child (v : V) (z : TreeZ) : label axis (child axis v z) = z := by
    rw [label,child,omegaIncoming_step,decode_encode]

theorem child_parent (w : V) : child axis (omegaParent axis w) (label axis w) = w := by
    rw [child,label,encode_decode,omegaStep_parent]

theorem child_injective (v : V) {z u : TreeZ} (h : child axis v z = child axis v u) :
    z = u := by
    have hh := congrArg (label axis) h
    rwa [label_child,label_child] at hh

theorem all_children (v w : V) :
    omegaParent axis w = v ↔ ∃ z, child axis v z = w ∧ ∀ u, child axis v u = w → u = z := by
    constructor
    · intro h
      subst v
      refine ⟨label axis w,child_parent axis w,?_⟩
      intro u hu
      exact child_injective axis _ (hu.trans (child_parent axis w).symm)
    · rintro ⟨z,h,_⟩
      rw [← h,parent_child]

theorem height_child (v : V) (z : TreeZ) :
    omegaHeight axis (child axis v z) = omegaHeight axis v + TreeZ.oneZ :=
    omegaHeight_step axis v (encode z)

theorem all_heights (d : TreeZ) : ∃ v : V, omegaHeight axis v = d :=
    ⟨OmegaNode.spine d,rfl⟩

end CNNA.SignedBranches
