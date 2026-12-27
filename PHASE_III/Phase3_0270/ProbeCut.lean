import Phase3_0270.ProbeFinite

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFOutletLimit CNNA.PaperEActual CNNA.JointStep CNNA.JointReduction
open CNNA.ReducedScores
open CNNA.BornApprox (restrictInput)
open CNNA.BornBoth (residual residual_add)
open CNNA.BornEffect (effect)
namespace CNNA.PaperEProbe.Cut

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "H" => c109Half

theorem retained_add (p : N) (c : SixArm.Site) (l : TreeN) (x y : V p) :
    restrictInput p c l (A p x y) = A p (restrictInput p c l x) (restrictInput p c l y) := by
  have he : D p (A p x y) y = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      add_assoc,add_neg_cancel,add_zero]
  have h := BornWindow.sub p c l (A p x y) y
  rw [he] at h
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [h,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    add_assoc,neg_add_cancel,add_zero]

theorem split (p : N) (c : SixArm.Site) (l : TreeN) (x y : V p) :
    polar p (residual p c l x) (residual p c l y) +
    polar p (restrictInput p c l x) (restrictInput p c l y) = polar p x y := by
  have h (z : V p) : E p (residual p c l z) + E p (restrictInput p c l z) = E p z :=
    BornWindow.balance p c l z
  unfold polar
  rw [← right_distrib,← residual_add,← retained_add,add_add_add_comm,h,← neg_add,
    add_add_add_comm (E p (residual p c l x)),h,h]

def full (p : N) (n : TreeN → TreeN) (d : Bool) (j : TreeN) :=
  effect p SixArm.six j (rotor j) d (r248Arity j + n j) (source p)

def retained (p : N) (n : TreeN → TreeN) (d : Bool) (j : TreeN) :=
  restrictInput p SixArm.six (r248Arity j) (full p n d j)

def drift (p : N) (n : TreeN → TreeN) (j : TreeN) : F :=
  SixArm.score p SixArm.six j (rotor j) (weight false) (source p) (r248Arity j + n j) +
    -E p (retained p n false j)

def cross (p : N) (n : TreeN → TreeN) (j : TreeN) : F :=
  -polar p (retained p n false j) (retained p n true j)

theorem exact_input (p : N) (n : TreeN → TreeN) (j : TreeN) :
    polar p (cal p n j) (finiteTail p n false j) = drift p n j ∧
    polar p (cal p n j) (finiteTail p n true j) = cross p n j := by
  have h (d : Bool) :
      polar p (cal p n j) (finiteTail p n d j) + polar p (retained p n false j) (retained p n d j) =
        polar p (full p n false j) (full p n d j) :=
    split p SixArm.six (r248Arity j) (full p n false j) (full p n d j)
  constructor
  · have hh := h false
    rw [polar_eq p (retained p n false j),polar_eq p (full p n false j),
      omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,full,
      BornEffect.energy p SixArm.six j (rotor j) (rotor_unit j)] at hh
    rw [drift,← hh,add_assoc,add_neg_cancel,add_zero]
  · have hh := h true
    have ho : omegaHaarCompletion_pair p (full p n false j) (full p n true j) = 𝟘 :=
      BornEffect.orthogonal p SixArm.six j (rotor j) (rotor_unit j) false _ (source p) (source p)
    rw [polar_eq p (full p n false j),ho] at hh
    unfold cross
    exact add_right_cancel (hh.trans (neg_add_cancel _).symm)

theorem retained_signals (p : N) (n : TreeN → TreeN) (hn : Adequate p n) :
    ConvergesTo (drift p n) (H*H) ∧ ConvergesTo (cross p n) (-(H*H)) := by
  have h := finite_signals p n n hn hn
  exact ⟨BornLimit.change_limit h.1 (fun j => (exact_input p n j).1.symm),
    BornLimit.change_limit h.2 (fun j => (exact_input p n j).2.symm)⟩

end CNNA.PaperEProbe.Cut
