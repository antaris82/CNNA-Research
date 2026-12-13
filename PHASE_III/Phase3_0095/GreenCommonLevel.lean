import Phase3_0095.GreenOrthogonality
import LocalStar.GroundLevels

open CSR CRing TField TOField FinSum ListOps
namespace LocalStar.Rootless

abbrev p3csKernel (q : TreeN) := Word (Child q) → Word (Child q) → QStar

def p3csKernelPair (q n : TreeN) (F G : p3csKernel q) : QStar :=
  (omegaSectorCylinderWeight q n * omegaSectorCylinderWeight q n) *
    sumL (Ground.levelL q n) (fun x => sumL (Ground.levelL q n) (fun y => F x y * G x y))

def p3csKernelLift {q : TreeN} (F : p3csKernel q) : p3csKernel q
  | _::u, _::v => F u v
  | _, _ => 𝟘

def p3csKernelLiftN {q : TreeN} : TreeN → p3csKernel q → p3csKernel q
  | [], F => F
  | _::j, F => p3csKernelLift (p3csKernelLiftN j F)

def p3csGreenMaskedIncrement (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (M : p3csKernel q) : p3csKernel q
  | i::u, j::v => M u v * p3csGreenIncrement q n hq u v i j
  | _, _ => 𝟘

private theorem pairSumExpand (q n : TreeN) (F : p3csKernel q) :
    sumL (Ground.levelL q (TreeN.succ n)) (fun x => sumL (Ground.levelL q (TreeN.succ n)) (F x)) =
      sumL (Ground.levelL q n) (fun u => sumC q (fun i =>
        sumL (Ground.levelL q n) (fun v => sumC q (fun j => F (i::u) (j::v))))) := by
  change sumL (bindL Ground.kids (Ground.levelL q n)) (fun x =>
    sumL (bindL Ground.kids (Ground.levelL q n)) (F x)) = _
  rw [sumL_bindL]
  apply sumL_congr
  intro u _
  rw [Ground.sumL_kids]
  apply sumC_congr
  intro i
  rw [sumL_bindL]
  apply sumL_congr
  intro v _
  exact Ground.sumL_kids v (F (i::u))

theorem p3cs_green_masked_orthogonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (F M : p3csKernel q) :
    p3csKernelPair q (TreeN.succ n) (p3csKernelLift F) (p3csGreenMaskedIncrement q n hq M) = 𝟘 := by
  unfold p3csKernelPair
  rw [pairSumExpand]
  have he : ∀ u, InL u (Ground.levelL q n) →
      sumC q (fun i => sumL (Ground.levelL q n) (fun v => sumC q (fun j =>
        F u v * (M u v * p3csGreenIncrement q n hq u v i j)))) = 𝟘 := by
    intro u hu
    rw [sumC_congr (g := fun _ => 𝟘) (fun i => by
      apply sumL_eq_zero
      intro v _
      rw [sumC_mul_left,sumC_mul_left,p3cs_green_increment_row_zero q n hq u v ((Ground.mem_levelL n u).mp hu) i,
        mul_zero,mul_zero]),sumC_zero]
  change (omegaSectorCylinderWeight q (TreeN.succ n) * omegaSectorCylinderWeight q (TreeN.succ n)) *
    sumL (Ground.levelL q n) (fun u => sumC q (fun i => sumL (Ground.levelL q n) (fun v => sumC q (fun j =>
      F u v * (M u v * p3csGreenIncrement q n hq u v i j))))) = 𝟘
  rw [sumL_eq_zero he,mul_zero]

theorem p3cs_kernel_pair_lift (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (F G : p3csKernel q) :
    p3csKernelPair q (TreeN.succ n) (p3csKernelLift F) (p3csKernelLift G) = p3csKernelPair q n F G := by
  unfold p3csKernelPair
  rw [pairSumExpand]
  let a : QStar := natCast q
  let w := omegaSectorCylinderWeight q (TreeN.succ n)
  change (w*w) * sumL (Ground.levelL q n) (fun u => sumC q (fun _ =>
    sumL (Ground.levelL q n) (fun v => sumC q (fun _ => F u v * G u v)))) = _
  have he (u : Word (Child q)) : sumC q (fun _ =>
      sumL (Ground.levelL q n) (fun v => sumC q (fun _ => F u v * G u v))) =
      a*(a*sumL (Ground.levelL q n) (fun v => F u v * G u v)) := by
    rw [LocalStar.sumC_const]
    rw [sumL_congr (g := fun v => a*(F u v * G u v)) (fun v _ => LocalStar.sumC_const q _),sumL_mul_left]
  rw [sumL_congr (fun u _ => he u),sumL_mul_left,sumL_mul_left,← omegaSectorCylinderWeight_step q hq n]
  change (w*w)*(a*(a*sumL (Ground.levelL q n) (fun u => sumL (Ground.levelL q n) (fun v => F u v * G u v)))) =
    ((a*w)*(a*w))*sumL (Ground.levelL q n) (fun u => sumL (Ground.levelL q n) (fun v => F u v * G u v))
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem p3cs_kernel_pair_liftN (q n j : TreeN) (hq : (𝟘 : QStar) < natCast q) (F G : p3csKernel q) :
    p3csKernelPair q (j+n) (p3csKernelLiftN j F) (p3csKernelLiftN j G) = p3csKernelPair q n F G := by
  induction j with
  | nil => rfl
  | cons c j ih =>
    cases c
    change p3csKernelPair q (TreeN.succ (j+n)) (p3csKernelLift (p3csKernelLiftN j F))
      (p3csKernelLift (p3csKernelLiftN j G)) = _
    rw [p3cs_kernel_pair_lift q (j+n) hq,ih]

theorem p3cs_green_common_level_orthogonal (q n j : TreeN) (hq : (𝟘 : QStar) < natCast q) (F M : p3csKernel q) :
    p3csKernelPair q (j+TreeN.succ n) (p3csKernelLiftN j (p3csKernelLift F))
      (p3csKernelLiftN j (p3csGreenMaskedIncrement q n hq M)) = 𝟘 := by
  rw [p3cs_kernel_pair_liftN q (TreeN.succ n) j hq,p3cs_green_masked_orthogonal q n hq]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3csKernel
#print axioms LocalStar.Rootless.p3csKernelPair
#print axioms LocalStar.Rootless.p3csKernelLift
#print axioms LocalStar.Rootless.p3csKernelLiftN
#print axioms LocalStar.Rootless.p3csGreenMaskedIncrement
#print axioms LocalStar.Rootless.p3cs_green_masked_orthogonal
#print axioms LocalStar.Rootless.p3cs_kernel_pair_lift
#print axioms LocalStar.Rootless.p3cs_kernel_pair_liftN
#print axioms LocalStar.Rootless.p3cs_green_common_level_orthogonal
