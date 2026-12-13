import Phase3_0096.WaveCoreRead
import Rootless_Global.G694HaarGeneralSpectralMultiplier

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

def p3cuCoreIterate (q : TreeN) (k : QStar) : TreeN → R186DiracCore q → R186DiracCore q
  | [], u => u
  | _::n, u => p3ctCoreStep q k (p3cuCoreIterate q k n u)

theorem p3cu_core_iterate_add (q : TreeN) (k : QStar) (m n : TreeN) (u : R186DiracCore q) :
    p3cuCoreIterate q k (m+n) u = p3cuCoreIterate q k m (p3cuCoreIterate q k n u) := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    change p3ctCoreStep q k (p3cuCoreIterate q k (m+n) u) =
      p3ctCoreStep q k (p3cuCoreIterate q k m (p3cuCoreIterate q k n u))
    rw [ih]

theorem p3cu_core_iterate_read (q : TreeN) (k : QStar) (n : TreeN) (u : R186DiracCore q)
    (c : Child q) (w : Word (Child q)) :
    let v := p3cuCoreIterate q k n u
    (v.2.fn (c::w),v.1.fn (c::w)) =
      p3ctWaveIterate k (omegaHaarWordRate q (c::w)) n (u.2.fn (c::w),u.1.fn (c::w)) := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    let v := p3cuCoreIterate q k n u
    let r := omegaHaarWordRate q (c::w)
    change ((p3ctCoreStep q k v).2.fn (c::w),(p3ctCoreStep q k v).1.fn (c::w)) =
      cnnaWaveMode k r (p3ctWaveIterate k r n (u.2.fn (c::w),u.1.fn (c::w))).1
        (p3ctWaveIterate k r n (u.2.fn (c::w),u.1.fn (c::w))).2
    rw [p3ct_core_step_read q k v c w]
    exact congrArg (fun z : QStar × QStar => cnnaWaveMode k r z.1 z.2) ih

theorem p3cu_core_iterate_constant (q : TreeN) (k : QStar) (n : TreeN) (u : R186DiracCore q) :
    let v := p3cuCoreIterate q k n u
    (v.2.fn [],v.1.fn []) = (u.2.fn [],u.1.fn []) := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    change ((p3ctCoreStep q k (p3cuCoreIterate q k n u)).2.fn [],
      (p3ctCoreStep q k (p3cuCoreIterate q k n u)).1.fn []) = _
    rw [p3ct_core_step_constant q k (p3cuCoreIterate q k n u)]
    exact ih

theorem p3cu_core_iterate_vanish (q : TreeN) (k : QStar) (n N : TreeN) (u : R186DiracCore q)
    (h1 : VanishFrom u.1.fn N) (h2 : VanishFrom u.2.fn N) :
    VanishFrom (p3cuCoreIterate q k n u).1.fn N ∧ VanishFrom (p3cuCoreIterate q k n u).2.fn N := by
  induction n with
  | nil => exact ⟨h1,h2⟩
  | cons a n ih => exact p3ct_core_step_vanish q k _ N ih.1 ih.2

theorem p3cu_core_iterate_energy (q : TreeN) (k : QStar) (n : TreeN) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    let v := p3cuCoreIterate q k n u
    r186DiracPair q v v = r186DiracPair q u u := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    let v := p3cuCoreIterate q k n u
    change r186DiracPair q (p3ctCoreStep q k v) (p3ctCoreStep q k v) = _
    exact (p3ct_core_step_energy q k v hq hp).trans ih

theorem p3cu_core_iterate_point_energy (q : TreeN) (k : QStar) (n : TreeN) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (w : Word (Child q)) :
    let v := p3cuCoreIterate q k n u
    p3ctModeEnergy (omegaHaarWordRate q w) (v.2.fn w,v.1.fn w) =
      p3ctModeEnergy (omegaHaarWordRate q w) (u.2.fn w,u.1.fn w) := by
  induction n with
  | nil => rfl
  | cons a n ih => exact (p3ct_core_step_point_energy q k (p3cuCoreIterate q k n u) hq hp w).trans ih

def p3cuCoreDifference {q : TreeN} (u v : R186DiracCore q) : R186DiracCore q :=
  (u.1.sub v.1,u.2.sub v.2)

def p3cuCoreMask {q : TreeN} (keep : TreeN → Bool) (u : R186DiracCore q) : R186DiracCore q :=
  r186DiracDiagonal q (fun n => if keep n then 𝟙 else 𝟘) u

theorem p3cu_core_difference_vanish {q : TreeN} (u v : R186DiracCore q) (N : TreeN)
    (hu1 : VanishFrom u.1.fn N) (hu2 : VanishFrom u.2.fn N)
    (hv1 : VanishFrom v.1.fn N) (hv2 : VanishFrom v.2.fn N) :
    VanishFrom (p3cuCoreDifference u v).1.fn N ∧ VanishFrom (p3cuCoreDifference u v).2.fn N := by
  constructor
  · intro w hw
    change u.1.fn w + -v.1.fn w = 𝟘
    rw [hu1 w hw,hv1 w hw,neg_zero,add_zero]
  · intro w hw
    change u.2.fn w + -v.2.fn w = 𝟘
    rw [hu2 w hw,hv2 w hw,neg_zero,add_zero]

theorem p3cu_core_mask_vanish {q : TreeN} (keep : TreeN → Bool) (u : R186DiracCore q) (N : TreeN)
    (h1 : VanishFrom u.1.fn N) (h2 : VanishFrom u.2.fn N) :
    VanishFrom (p3cuCoreMask keep u).1.fn N ∧ VanishFrom (p3cuCoreMask keep u).2.fn N := by
  constructor
  · exact r182Multiplier_vanishFrom _ u.1 h1
  · exact r182Multiplier_vanishFrom _ u.2 h2

theorem p3cu_core_mask_read {q : TreeN} (keep : TreeN → Bool) (u : R186DiracCore q) (w : Word (Child q)) :
    ((p3cuCoreMask keep u).2.fn w,(p3cuCoreMask keep u).1.fn w) =
      p3ctMaskedWave (fun v => keep (Word.depth v)) (fun v => (u.2.fn v,u.1.fn v)) w := by
  change ((if keep (Word.depth w) then 𝟙 else 𝟘)*u.2.fn w,
    (if keep (Word.depth w) then 𝟙 else 𝟘)*u.1.fn w) = _
  unfold p3ctMaskedWave; change _ = (if keep (Word.depth w) then (u.2.fn w,u.1.fn w) else (𝟘,𝟘))
  cases keep (Word.depth w) with
  | false => change (𝟘*u.2.fn w,𝟘*u.1.fn w) = (𝟘,𝟘); rw [zero_mul,zero_mul]
  | true => change (𝟙*u.2.fn w,𝟙*u.1.fn w) = (u.2.fn w,u.1.fn w); rw [one_mul,one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cuCoreIterate
#print axioms LocalStar.Rootless.p3cu_core_iterate_add
#print axioms LocalStar.Rootless.p3cu_core_iterate_read
#print axioms LocalStar.Rootless.p3cu_core_iterate_constant
#print axioms LocalStar.Rootless.p3cu_core_iterate_vanish
#print axioms LocalStar.Rootless.p3cu_core_iterate_energy
#print axioms LocalStar.Rootless.p3cu_core_iterate_point_energy
#print axioms LocalStar.Rootless.p3cuCoreDifference
#print axioms LocalStar.Rootless.p3cuCoreMask
#print axioms LocalStar.Rootless.p3cu_core_difference_vanish
#print axioms LocalStar.Rootless.p3cu_core_mask_vanish
#print axioms LocalStar.Rootless.p3cu_core_mask_read
