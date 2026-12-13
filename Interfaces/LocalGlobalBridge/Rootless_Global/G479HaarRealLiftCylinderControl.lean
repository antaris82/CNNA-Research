import Rootless_Global.G478HaarRealLiftExactEnergy
import Rootless_Global.G414RealCylinderTransfer
import Rootless_Global.G0j47StrongEnergyLimitUniqueness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealCylinderPair_triangle (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → TreeR QStar) :
    omegaRealCylinderPair q n (fun w => f w + g w) (fun w => f w + g w) ≤
      omegaRealTwo * omegaRealCylinderPair q n f f + omegaRealTwo * omegaRealCylinderPair q n g g := by
  unfold omegaRealCylinderPair
  have h := SComplex.sumRL_le (f := fun w => (f w + g w)*(f w + g w))
    (g := fun w => omegaRealTwo * (f w*f w) + omegaRealTwo * (g w*g w))
    (omegaSectorWords q n) (fun w _ => omegaReal_square_triangle (f w) (g w))
  rw [SComplex.sumRL_add,SComplex.sumRL_mul_left omegaRealTwo (fun w => f w*f w),
    SComplex.sumRL_mul_left omegaRealTwo (fun w => g w*g w)] at h
  have hh := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.ofQ_le_ofQ (omegaSectorCylinderWeight_nonneg q hq n)) h
  rw [left_distrib] at hh
  simp only [mul_left_comm (TreeR.ofQ (omegaSectorCylinderWeight q n)) omegaRealTwo] at hh
  exact hh

theorem omegaRealCylinderPair_neg_self (q n : TreeN) (f : Word (Child q) → TreeR QStar) :
    omegaRealCylinderPair q n (fun w => -f w) (fun w => -f w) = omegaRealCylinderPair q n f f := by
  unfold omegaRealCylinderPair
  apply congrArg (fun t : TreeR QStar => TreeR.ofQ (omegaSectorCylinderWeight q n) * t)
  apply SComplex.sumRL_congr
  intro w _
  exact neg_mul_neg _ _

theorem omegaRealCylinder_uniform_small (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) < natCast q + -𝟙) (root : OmegaNode TreeN.zero) (k : TreeN) :
    ∃ j, ∀ U : OmegaNode TreeN.zero → TreeR QStar,
      U root * U root ≤ TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) →
      (∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F → omegaRealEnergyOn U F ≤ TreeR.ofQ (eps (K := QStar) j)) →
      ∀ H, omegaRealCylinderPair q H (fun w => U (omegaSelectedWordNode TreeN.zero root w))
        (fun w => U (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let l := TreeN.succ (TreeN.succ k)
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps (inv (natCast q + -(𝟙 : QStar))) (le_of_lt (inv_pos hp)) l
  refine ⟨j,?_⟩
  intro U hu hE H
  let g := fun w : Word (Child q) => U root + -U (omegaSelectedWordNode TreeN.zero root w)
  have hd := omegaRealCylinder_rootDifference_window_bound q hq root U H
  have hw := omegaSectorWindowWeight_bound q hq hp TreeN.zero H
  have hz : omegaSectorCylinderWeight q TreeN.zero = 𝟙 := inv_one
  rw [hz,one_mul] at hw
  have hE' := hE (omegaSectorWindowEdges q TreeN.zero root TreeN.zero H) (omegaSectorWindowEdges_nodup _ _ _ _ _)
  have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (omegaSectorWindowWeight_nonneg q hq TreeN.zero H)) hE'
  have h₂ := TreeR.ofQ_le_ofQ (TOField.mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) j) hw)
  rw [TreeR.ofQ_mul (omegaSectorWindowWeight q TreeN.zero H) (eps j),
    TreeR.ofQ_mul (inv (natCast q + -(𝟙 : QStar))) (eps j)] at h₂
  have hg : omegaRealCylinderPair q H g g ≤ TreeR.ofQ (eps (K := QStar) l) :=
    TreeR.le_trans hd (TreeR.le_trans h₁ (TreeR.le_trans h₂ (TreeR.ofQ_le_ofQ hj)))
  have he : (fun w : Word (Child q) => U (omegaSelectedWordNode TreeN.zero root w)) = fun w => U root + -g w := by
    funext w
    dsimp only [g]
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  rw [he]
  have ht := omegaRealCylinderPair_triangle q H hq (fun _ => U root) (fun w => -g w)
  rw [omegaRealCylinderPair_constant q H hq,omegaRealCylinderPair_neg_self] at ht
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hu)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hg)
  have hh := TreeR.le_trans ht hb
  rw [omegaRealFourEps_shift k] at hh
  exact hh

theorem omegaHaarRealLiftMC_cylinder_stage_uniform (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (k : TreeN) :
    ∃ N, ∀ n, TreeN.PathLE N n → ∀ H,
      let q := TreeN.succ (TreeN.succ b)
      let f := fun w : Word (Child q) => omegaHaarRealLiftMC b root hq hp X hX z label hl (omegaSelectedWordNode TreeN.zero root w) +
        -TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) (omegaSelectedWordNode TreeN.zero root w))
      omegaRealCylinderPair q H f f ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let q := TreeN.succ (TreeN.succ b)
  let l := TreeN.succ (TreeN.succ k)
  let V := omegaHaarRealLiftMC b root hq hp X hX z label hl
  let A := fun n v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)
  obtain ⟨j,hj⟩ := omegaRealCylinder_uniform_small q hq hpos root k
  obtain ⟨R,hR⟩ := (omegaHaarRealLiftMC_pointwise b root hq hp X hX z label hl root) (TreeN.succ l)
  refine ⟨TreeN.maxN (X.mod j) R,fun n hn H => ?_⟩
  let U := fun v => V v + -A n v
  have hr := hR n (TreeN.le_of_maxN_le_right hn)
  have hc : TreeR.RClose (V root) (A n root) (eps (K := QStar) (TreeN.succ l)) := ⟨hr.2,hr.1⟩
  have hsq := omegaRealClose_residual_square (V root) (A n root) l hc
  have hsq' : U root * U root ≤ TreeR.ofQ (eps (K := QStar) l) :=
    TreeR.le_trans hsq (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_add l l)))
  exact hj U hsq' (fun F hF => omegaHaarRealLiftMC_strong b root hq hp X hX z label hl j n
    (TreeN.le_of_maxN_le_left hn) F hF) H

end Rootless
end LocalStar
