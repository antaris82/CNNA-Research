import Rootless_Global.G696HaarCriticalGreenResistance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def r185SubalphabetMass (q r n : TreeN) : QStar :=
  omegaWordLevelCount q n * omegaSectorCylinderWeight r n

theorem r185SubalphabetMass_zero (q r : TreeN) : r185SubalphabetMass q r TreeN.zero = 𝟙 := by
  change (𝟙 : QStar)*inv 𝟙 = 𝟙
  rw [inv_one,mul_one]

theorem r185SubalphabetMass_self (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    r185SubalphabetMass q q n = 𝟙 := by
  unfold r185SubalphabetMass
  rw [mul_comm]
  exact r182GreenWeight_same q n hq

theorem r185SubalphabetMass_step (q r n : TreeN) (hr : (𝟘 : QStar) < natCast r) :
    natCast r * r185SubalphabetMass q r (TreeN.succ n) = natCast q * r185SubalphabetMass q r n := by
  change natCast r * ((natCast q * omegaWordLevelCount q n)*omegaSectorCylinderWeight r (TreeN.succ n)) = _
  let x := omegaWordLevelCount q n
  let y := omegaSectorCylinderWeight r (TreeN.succ n)
  calc
    natCast r * ((natCast q*x)*y) = natCast q * (x*(natCast r*y)) := by
      rw [mul_assoc (natCast q : QStar) x y,mul_left_comm (natCast r : QStar) (natCast q),
        mul_left_comm (natCast r : QStar) x y]
    _ = _ := by rw [show natCast r*y = omegaSectorCylinderWeight r n from omegaSectorCylinderWeight_step r hr n] <;> rfl

theorem r185SubalphabetMass_pos (q r n : TreeN) (hq : (𝟘 : QStar) < natCast q) (hr : (𝟘 : QStar) < natCast r) :
    (𝟘 : QStar) < r185SubalphabetMass q r n :=
  mul_pos (omegaCylinderLevelCount_pos q n hq) (omegaSectorCylinderWeight_pos r hr n)

theorem r185SubalphabetMass_ratio (q r n : TreeN) (hr : (𝟘 : QStar) < natCast r) :
    r185SubalphabetMass q r (TreeN.succ n) = inv (natCast r) * (natCast q * r185SubalphabetMass q r n) := by
  apply TField.mul_left_cancel' (ne_zero_of_pos hr)
  rw [r185SubalphabetMass_step q r n hr,← mul_assoc,TField.mul_inv_cancel' (ne_zero_of_pos hr),one_mul]

theorem r185SubalphabetMass_first_incompatible (q r : TreeN) (hr : (𝟘 : QStar) < natCast r)
    (hne : (natCast q : QStar) ≠ natCast r) : r185SubalphabetMass q r TreeN.one ≠ 𝟙 := by
  intro h
  change r185SubalphabetMass q r (TreeN.succ TreeN.zero) = 𝟙 at h
  have he := r185SubalphabetMass_step q r TreeN.zero hr
  rw [h,r185SubalphabetMass_zero,mul_one,mul_one] at he
  exact hne he.symm

theorem r185CommonChildWeight_incompatible (q r : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hr : (𝟘 : QStar) < natCast r) (hne : (natCast q : QStar) ≠ natCast r) :
    omegaSectorCylinderWeight q TreeN.one ≠ omegaSectorCylinderWeight r TreeN.one := by
  intro h
  change omegaSectorCylinderWeight q (TreeN.succ TreeN.zero) = omegaSectorCylinderWeight r (TreeN.succ TreeN.zero) at h
  have hm : r185SubalphabetMass q r (TreeN.succ TreeN.zero) = 𝟙 := by
    unfold r185SubalphabetMass
    rw [← h,mul_comm]
    exact r182GreenWeight_same q _ hq
  exact r185SubalphabetMass_first_incompatible q r hr hne hm

end Rootless
end LocalStar
