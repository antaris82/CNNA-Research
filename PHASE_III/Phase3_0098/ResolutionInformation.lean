import Phase3_0097.CoreDistance
import LocalStar.InformationFibers

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

def p3cvCoreDepthEnergy (q d : TreeN) (u : R186DiracCore q) : QStar :=
  sumL (Ground.levelL q d) (fun w => omegaSectorCylinderWeight q (Word.depth w) *
    p3ctModeEnergy (omegaHaarWordRate q w) (p3cuCoreRead u w))

theorem p3cv_core_depth_energy_invariant (q d n : TreeN) (k : QStar) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    p3cvCoreDepthEnergy q d (p3cuCoreIterate q k n u) = p3cvCoreDepthEnergy q d u := by
  unfold p3cvCoreDepthEnergy
  apply sumL_congr
  intro w _
  exact congrArg (fun a : QStar => omegaSectorCylinderWeight q (Word.depth w)*a)
    (p3cu_core_iterate_point_energy q k n u hq hp w)

def p3cvCoreDepthShare (q d : TreeN) (u : R186DiracCore q) : QStar :=
  p3cvCoreDepthEnergy q d u * inv (r186DiracPair q u u)

theorem p3cv_core_depth_share_invariant (q d n : TreeN) (k : QStar) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    p3cvCoreDepthShare q d (p3cuCoreIterate q k n u) = p3cvCoreDepthShare q d u := by
  unfold p3cvCoreDepthShare
  rw [p3cv_core_depth_energy_invariant q d n k u hq hp,p3cu_core_iterate_energy q k n u hq hp]

def p3cvCoreObservation {q : TreeN} (keep : TreeN → Bool) (u : R186DiracCore q) : Word (Child q) → QStar × QStar :=
  p3cuCoreRead (p3cuCoreMask keep u)

theorem p3cv_core_observation_read {q : TreeN} (keep : TreeN → Bool) (u : R186DiracCore q) (w : Word (Child q)) :
    p3cvCoreObservation keep u w = (if keep (Word.depth w) then p3cuCoreRead u w else (𝟘,𝟘)) :=
  p3cu_core_mask_read keep u w

theorem p3cv_core_observation_factors (q : TreeN) (keep : TreeN → Bool) (k : QStar) (n : TreeN) :
    Info.Factors (p3cvCoreObservation (q := q) keep)
      (fun u => p3cvCoreObservation keep (p3cuCoreIterate q k n u)) := by
  intro u v h
  funext w; change p3cvCoreObservation keep (p3cuCoreIterate q k n u) w = p3cvCoreObservation keep (p3cuCoreIterate q k n v) w
  have hw := congrFun h w
  cases hk : keep (Word.depth w) with
  | false =>
    rw [p3cv_core_observation_read,p3cv_core_observation_read,hk]; rfl
  | true =>
    rw [p3cv_core_observation_read keep u w,p3cv_core_observation_read keep v w,hk] at hw
    change p3cuCoreRead u w = p3cuCoreRead v w at hw
    rw [p3cv_core_observation_read,p3cv_core_observation_read,hk]
    change p3cuCoreRead (p3cuCoreIterate q k n u) w = p3cuCoreRead (p3cuCoreIterate q k n v) w
    cases w with
    | nil => exact (p3cu_core_iterate_constant q k n u).trans (hw.trans (p3cu_core_iterate_constant q k n v).symm)
    | cons c w =>
      exact (p3cu_core_iterate_read q k n u c w).trans
        ((congrArg (p3ctWaveIterate k (omegaHaarWordRate q (c::w)) n) hw).trans
          (p3cu_core_iterate_read q k n v c w).symm)

def p3cvDepthFold (f : TreeN → QStar) : TreeN → QStar
  | [] => f TreeN.zero
  | _::n => p3cvDepthFold f n + f (TreeN.succ n)

private theorem depthFoldBall (q N : TreeN) (f : Word (Child q) → QStar) :
    p3cvDepthFold (fun d => sumL (Ground.levelL q d) f) N = sumL (Ground.ballL q N) f := by
  induction N with
  | nil => rfl
  | cons c n ih =>
    cases c
    change p3cvDepthFold (fun d => sumL (Ground.levelL q d) f) n + sumL (Ground.levelL q (TreeN.succ n)) f =
      sumL (appL (Ground.ballL q n) (Ground.levelL q (TreeN.succ n))) f
    rw [ih,sumL_appL]

theorem p3cv_core_depth_sum (q N : TreeN) (u : R186DiracCore q)
    (h1 : VanishFrom u.1.fn (TreeN.succ N)) (h2 : VanishFrom u.2.fn (TreeN.succ N)) :
    p3cvDepthFold (fun d => p3cvCoreDepthEnergy q d u) N = r186DiracPair q u u := by
  rw [p3ct_core_energy_sum q N u h1 h2]
  exact depthFoldBall q N (fun w => omegaSectorCylinderWeight q (Word.depth w)*
    p3ctModeEnergy (omegaHaarWordRate q w) (p3cuCoreRead u w))

private theorem depthFoldScale (N : TreeN) (f : TreeN → QStar) (a : QStar) :
    p3cvDepthFold (fun d => f d * a) N = p3cvDepthFold f N * a := by
  induction N with
  | nil => rfl
  | cons c n ih =>
    change p3cvDepthFold (fun d => f d*a) n+f (TreeN.succ n)*a =
      (p3cvDepthFold f n+f (TreeN.succ n))*a
    rw [ih,right_distrib]

theorem p3cv_core_depth_share_sum (q N : TreeN) (u : R186DiracCore q)
    (h1 : VanishFrom u.1.fn (TreeN.succ N)) (h2 : VanishFrom u.2.fn (TreeN.succ N))
    (he : r186DiracPair q u u ≠ 𝟘) :
    p3cvDepthFold (fun d => p3cvCoreDepthShare q d u) N = 𝟙 := by
  unfold p3cvCoreDepthShare
  rw [depthFoldScale,p3cv_core_depth_sum q N u h1 h2,TField.mul_inv_cancel' he]

theorem p3cv_core_depth_energy_nonneg (q d : TreeN) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    𝟘 ≤ p3cvCoreDepthEnergy q d u := by
  unfold p3cvCoreDepthEnergy
  apply sumL_nonneg
  intro w _
  apply mul_nonneg (omegaSectorCylinderWeight_nonneg q hq _)
  change (𝟘 : QStar) ≤ u.1.fn w*u.1.fn w+omegaHaarWordRate q w*(u.2.fn w*u.2.fn w)
  have hr : 𝟘 ≤ omegaHaarWordRate q w := by
    rw [← omegaHaarDepthRate_word]
    exact omegaHaarDepthRate_nonneg q hq hp _
  exact (by have h := add_le_add (mul_self_nonneg (u.1.fn w)) (mul_nonneg hr (mul_self_nonneg (u.2.fn w))); rw [zero_add] at h; exact h)

theorem p3cv_core_depth_share_nonneg (q d : TreeN) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (he : 𝟘 < r186DiracPair q u u) : 𝟘 ≤ p3cvCoreDepthShare q d u :=
  mul_nonneg (p3cv_core_depth_energy_nonneg q d u hq hp) (le_of_lt (inv_pos he))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cvCoreDepthEnergy
#print axioms LocalStar.Rootless.p3cv_core_depth_energy_invariant
#print axioms LocalStar.Rootless.p3cvCoreDepthShare
#print axioms LocalStar.Rootless.p3cv_core_depth_share_invariant
#print axioms LocalStar.Rootless.p3cvCoreObservation
#print axioms LocalStar.Rootless.p3cv_core_observation_read
#print axioms LocalStar.Rootless.p3cv_core_observation_factors

#print axioms LocalStar.Rootless.p3cvDepthFold
#print axioms LocalStar.Rootless.p3cv_core_depth_sum
#print axioms LocalStar.Rootless.p3cv_core_depth_share_sum
#print axioms LocalStar.Rootless.p3cv_core_depth_energy_nonneg
#print axioms LocalStar.Rootless.p3cv_core_depth_share_nonneg
