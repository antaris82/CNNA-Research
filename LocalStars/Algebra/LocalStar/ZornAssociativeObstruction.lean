module

public import LocalStar.ZornProperties
public import LocalStar.ZornTransport
public import LocalStar.ZornLinearDerivations

@[expose] public section

open CSR CRing TField TOField FinSum ChildModule
namespace LocalStar
namespace Zorn
open PolyId

class AdvAssocRing (R : Type) extends Add R, Mul R, Neg R, Zero R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  neg_add_cancel : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

namespace AdvAssocRing
variable {R : Type} [AdvAssocRing R]
theorem cancel_self {a : R} (h : a + a = a) : a = 0 := by
  have h2 : -a + (a + a) = -a + a := by rw [h]
  rw [← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2
theorem mul_zero' (a : R) : a * 0 = 0 := by
  apply cancel_self
  rw [← left_distrib, zero_add]
end AdvAssocRing

def uPE : Z8 PE := ⟨-PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩
def onePE : Z8 PE := ⟨PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩
theorem c_usq : checkZ (zmulG uPE uPE) onePE = true := by decide +kernel

theorem adv_assoc_sq : zmul (assocZ X1 X2 X3) (assocZ X1 X2 X3) = oneZ := by
  apply toZ8_injective
  rw [toZ8_zmul, (assoc_witness).1, toZ8_one]
  exact eqZ_of_check (K := QStar) (lookup []) c_usq

theorem adv_no_additive_multiplicative {R : Type} [AdvAssocRing R] (F : Z4 → R)
    (hadd : ∀ x y, F (addZ x y) = F x + F y) (hmul : ∀ x y, F (zmul x y) = F x * F y) :
    ∀ z, F z = 0 := by
  have hneg : ∀ a, F (negZ a) = -F a := by
    intro a
    have h1 : F a + F (negZ a) = 0 := by
      rw [← hadd, addZ_negZ]
      apply AdvAssocRing.cancel_self
      rw [← hadd, addZ_zeroZ_self]
    have h2 : -F a + (F a + F (negZ a)) = -F a + 0 := congrArg (fun t => -F a + t) h1
    rw [← AdvAssocRing.add_assoc, AdvAssocRing.neg_add_cancel, AdvAssocRing.zero_add] at h2
    rw [h2]
    have h3 : -F a + 0 = -F a := by
      rw [AdvAssocRing.add_comm, AdvAssocRing.zero_add]
    exact h3
  have hu : F (assocZ X1 X2 X3) = 0 := by
    unfold assocZ
    rw [hadd, hneg, hmul, hmul, hmul, hmul, AdvAssocRing.mul_assoc, AdvAssocRing.add_comm,
      AdvAssocRing.neg_add_cancel]
  have h1 : F oneZ = 0 := by
    rw [← adv_assoc_sq, hmul, hu, AdvAssocRing.mul_zero']
  intro z
  rw [← zmul_one_right z, hmul, h1, AdvAssocRing.mul_zero']

end Zorn
end LocalStar

end
