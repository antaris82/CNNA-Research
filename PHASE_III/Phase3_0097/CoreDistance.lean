import Phase3_0097.CoreBudget

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem linearSub (a b x y p r : QStar) :
    a*(x + -y)+b*(p + -r) = (a*x+b*p) + -(a*y+b*r) := by
  rw [left_distrib,left_distrib,mul_neg,mul_neg,neg_add,add_add_add_comm]

theorem p3cu_wave_mode_sub (k rate : QStar) (u v : QStar × QStar) :
    cnnaWaveMode k rate (p3ctModeDifference u v).1 (p3ctModeDifference u v).2 =
      p3ctModeDifference (cnnaWaveMode k rate u.1 u.2) (cnnaWaveMode k rate v.1 v.2) := by
  let a := cnnaWaveA k rate
  let b := cnnaWaveB k rate
  apply Prod.ext
  · change a*(u.1 + -v.1)+b*(u.2 + -v.2) = (a*u.1+b*u.2) + -(a*v.1+b*v.2)
    exact linearSub a b u.1 v.1 u.2 v.2
  · change a*(u.2 + -v.2) + -(rate*b*(u.1 + -v.1)) =
      (a*u.2 + -(rate*b*u.1)) + -(a*v.2 + -(rate*b*v.1))
    rw [← neg_mul (rate*b) (u.1 + -v.1),← neg_mul (rate*b) u.1,← neg_mul (rate*b) v.1]
    exact linearSub a (-(rate*b)) u.2 v.2 u.1 v.1

def p3cuCoreRead {q : TreeN} (u : R186DiracCore q) (w : Word (Child q)) : QStar × QStar :=
  (u.2.fn w,u.1.fn w)

theorem p3cu_core_step_sub (q : TreeN) (k : QStar) (u v : R186DiracCore q) :
    FinPot.Eqv (p3ctCoreStep q k (p3cuCoreDifference u v)).1
      (p3cuCoreDifference (p3ctCoreStep q k u) (p3ctCoreStep q k v)).1 ∧
    FinPot.Eqv (p3ctCoreStep q k (p3cuCoreDifference u v)).2
      (p3cuCoreDifference (p3ctCoreStep q k u) (p3ctCoreStep q k v)).2 := by
  have h (w : Word (Child q)) : p3cuCoreRead (p3ctCoreStep q k (p3cuCoreDifference u v)) w =
      p3cuCoreRead (p3cuCoreDifference (p3ctCoreStep q k u) (p3ctCoreStep q k v)) w := by
    have readSub (a b : R186DiracCore q) : p3cuCoreRead (p3cuCoreDifference a b) w =
        p3ctModeDifference (p3cuCoreRead a w) (p3cuCoreRead b w) := rfl
    cases w with
    | nil =>
      have hc (a : R186DiracCore q) : p3cuCoreRead (p3ctCoreStep q k a) [] = p3cuCoreRead a [] :=
        p3ct_core_step_constant q k a
      rw [hc (p3cuCoreDifference u v),readSub u v,readSub (p3ctCoreStep q k u) (p3ctCoreStep q k v),hc u,hc v]
    | cons c w =>
      let r := omegaHaarWordRate q (c::w)
      have hr (a : R186DiracCore q) : p3cuCoreRead (p3ctCoreStep q k a) (c::w) =
          cnnaWaveMode k r (p3cuCoreRead a (c::w)).1 (p3cuCoreRead a (c::w)).2 :=
        p3ct_core_step_read q k a c w
      rw [hr (p3cuCoreDifference u v),readSub u v,p3cu_wave_mode_sub,readSub (p3ctCoreStep q k u) (p3ctCoreStep q k v),hr u,hr v]
  exact ⟨fun w => congrArg Prod.snd (h w),fun w => congrArg Prod.fst (h w)⟩

theorem p3cu_core_step_distance (q : TreeN) (k : QStar) (u v : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    let d := p3cuCoreDifference (p3ctCoreStep q k u) (p3ctCoreStep q k v)
    r186DiracPair q d d = r186DiracPair q (p3cuCoreDifference u v) (p3cuCoreDifference u v) := by
  obtain ⟨h1,h2⟩ := p3cu_core_step_sub q k u v
  let d := p3cuCoreDifference (p3ctCoreStep q k u) (p3ctCoreStep q k v)
  let e := p3ctCoreStep q k (p3cuCoreDifference u v)
  have he : r186DiracPair q e e = r186DiracPair q d d := by
    unfold r186DiracPair
    rw [omegaHaarWeightedPair_congr h1 h1,omegaHaarFiniteEnergyPair_congr h2 h2]
  exact he.symm.trans (p3ct_core_step_energy q k (p3cuCoreDifference u v) hq hp)

theorem p3cu_core_iterate_distance (q : TreeN) (k : QStar) (n : TreeN) (u v : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    let d := p3cuCoreDifference (p3cuCoreIterate q k n u) (p3cuCoreIterate q k n v)
    r186DiracPair q d d = r186DiracPair q (p3cuCoreDifference u v) (p3cuCoreDifference u v) := by
  induction n with
  | nil => rfl
  | cons a n ih => exact (p3cu_core_step_distance q k (p3cuCoreIterate q k n u)
      (p3cuCoreIterate q k n v) hq hp).trans ih

def p3cuCoreAugmentedEnergy (q : TreeN) (u : R186DiracCore q) : QStar :=
  r186DiracPair q u u + u.2.fn []*u.2.fn []

theorem p3cu_core_augmented_distance (q : TreeN) (k : QStar) (n : TreeN) (u v : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    p3cuCoreAugmentedEnergy q (p3cuCoreDifference (p3cuCoreIterate q k n u) (p3cuCoreIterate q k n v)) =
      p3cuCoreAugmentedEnergy q (p3cuCoreDifference u v) := by
  unfold p3cuCoreAugmentedEnergy
  rw [p3cu_core_iterate_distance q k n u v hq hp]
  have hu := congrArg Prod.fst (p3cu_core_iterate_constant q k n u)
  have hv := congrArg Prod.fst (p3cu_core_iterate_constant q k n v)
  change r186DiracPair q (p3cuCoreDifference u v) (p3cuCoreDifference u v) +
    ((p3cuCoreIterate q k n u).2.fn [] + -(p3cuCoreIterate q k n v).2.fn [])*
    ((p3cuCoreIterate q k n u).2.fn [] + -(p3cuCoreIterate q k n v).2.fn []) = _
  change (p3cuCoreIterate q k n u).2.fn [] = u.2.fn [] at hu
  change (p3cuCoreIterate q k n v).2.fn [] = v.2.fn [] at hv
  rw [hu,hv]; rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cu_wave_mode_sub
#print axioms LocalStar.Rootless.p3cuCoreRead
#print axioms LocalStar.Rootless.p3cu_core_step_sub
#print axioms LocalStar.Rootless.p3cu_core_step_distance
#print axioms LocalStar.Rootless.p3cu_core_iterate_distance
#print axioms LocalStar.Rootless.p3cuCoreAugmentedEnergy
#print axioms LocalStar.Rootless.p3cu_core_augmented_distance
