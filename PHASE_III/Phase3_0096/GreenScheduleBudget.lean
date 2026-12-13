import Phase3_0095.GreenCommonLevel

open CSR CRing TField TOField FinSum ListOps
namespace LocalStar.Rootless

def p3ctKernelAdd {q : TreeN} (F G : p3csKernel q) : p3csKernel q := fun x y => F x y + G x y

theorem p3ct_kernel_pair_symm (q n : TreeN) (F G : p3csKernel q) :
    p3csKernelPair q n F G = p3csKernelPair q n G F := by
  unfold p3csKernelPair
  apply congrArg (fun a : QStar => (omegaSectorCylinderWeight q n * omegaSectorCylinderWeight q n) * a)
  exact sumL_congr (fun _ _ => sumL_congr (fun _ _ => mul_comm _ _))

theorem p3ct_kernel_pair_add_right (q n : TreeN) (F G H : p3csKernel q) :
    p3csKernelPair q n F (p3ctKernelAdd G H) = p3csKernelPair q n F G + p3csKernelPair q n F H := by
  unfold p3csKernelPair p3ctKernelAdd
  have h (x : Word (Child q)) :
      sumL (Ground.levelL q n) (fun y => F x y * (G x y + H x y)) =
      sumL (Ground.levelL q n) (fun y => F x y * G x y) +
      sumL (Ground.levelL q n) (fun y => F x y * H x y) := by
    rw [← sumL_add]
    exact sumL_congr (fun y _ => left_distrib (F x y) (G x y) (H x y))
  rw [sumL_congr (fun x _ => h x),sumL_add,left_distrib]

theorem p3ct_kernel_pair_add_left (q n : TreeN) (F G H : p3csKernel q) :
    p3csKernelPair q n (p3ctKernelAdd F G) H = p3csKernelPair q n F H + p3csKernelPair q n G H := by
  rw [p3ct_kernel_pair_symm q n (p3ctKernelAdd F G) H,p3ct_kernel_pair_add_right,
    p3ct_kernel_pair_symm q n H F,p3ct_kernel_pair_symm q n H G]

theorem p3ct_kernel_pythagoras (q n : TreeN) (F G : p3csKernel q)
    (h : p3csKernelPair q n F G = 𝟘) :
    p3csKernelPair q n (p3ctKernelAdd F G) (p3ctKernelAdd F G) =
      p3csKernelPair q n F F + p3csKernelPair q n G G := by
  rw [p3ct_kernel_pair_add_left,p3ct_kernel_pair_add_right q n F,
    p3ct_kernel_pair_add_right q n G,h,p3ct_kernel_pair_symm q n G F,h,add_zero,zero_add]

theorem p3ct_green_budget_step (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (F M : p3csKernel q) :
    let J := p3csGreenMaskedIncrement q n hq M
    let K := p3ctKernelAdd (p3csKernelLift F) J
    p3csKernelPair q (TreeN.succ n) K K = p3csKernelPair q n F F +
      p3csKernelPair q (TreeN.succ n) J J := by
  dsimp only
  rw [p3ct_kernel_pythagoras q (TreeN.succ n) _ _ (p3cs_green_masked_orthogonal q n hq F M),
    p3cs_kernel_pair_lift q n hq]

def p3ctGreenSchedule (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (F : p3csKernel q)
    (M : TreeN → p3csKernel q) : TreeN → p3csKernel q
  | [] => F
  | _::n => p3ctKernelAdd (p3csKernelLift (p3ctGreenSchedule q hq F M n))
      (p3csGreenMaskedIncrement q n hq (M n))

def p3ctGreenScheduleGain (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (M : TreeN → p3csKernel q) : TreeN → QStar
  | [] => 𝟘
  | _::n => p3ctGreenScheduleGain q hq M n +
      p3csKernelPair q (TreeN.succ n) (p3csGreenMaskedIncrement q n hq (M n))
        (p3csGreenMaskedIncrement q n hq (M n))

theorem p3ct_green_schedule_budget (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (F : p3csKernel q)
    (M : TreeN → p3csKernel q) (n : TreeN) :
    p3csKernelPair q n (p3ctGreenSchedule q hq F M n) (p3ctGreenSchedule q hq F M n) =
      p3csKernelPair q TreeN.zero F F + p3ctGreenScheduleGain q hq M n := by
  induction n with
  | nil => change p3csKernelPair q TreeN.zero F F = p3csKernelPair q TreeN.zero F F + 𝟘; rw [add_zero]
  | cons c n ih =>
    cases c
    let F' := p3ctGreenSchedule q hq F M n
    let J := p3csGreenMaskedIncrement q n hq (M n)
    change p3csKernelPair q (TreeN.succ n) (p3ctKernelAdd (p3csKernelLift F') J)
        (p3ctKernelAdd (p3csKernelLift F') J) =
      p3csKernelPair q TreeN.zero F F + (p3ctGreenScheduleGain q hq M n + p3csKernelPair q (TreeN.succ n) J J)
    rw [p3ct_green_budget_step q n hq F' (M n)]
    change p3csKernelPair q n F' F' + p3csKernelPair q (TreeN.succ n) J J = _
    rw [show p3csKernelPair q n F' F' = _ from ih,add_assoc]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ctKernelAdd
#print axioms LocalStar.Rootless.p3ct_kernel_pair_symm
#print axioms LocalStar.Rootless.p3ct_kernel_pair_add_right
#print axioms LocalStar.Rootless.p3ct_kernel_pair_add_left
#print axioms LocalStar.Rootless.p3ct_kernel_pythagoras
#print axioms LocalStar.Rootless.p3ct_green_budget_step
#print axioms LocalStar.Rootless.p3ctGreenSchedule
#print axioms LocalStar.Rootless.p3ctGreenScheduleGain
#print axioms LocalStar.Rootless.p3ct_green_schedule_budget
