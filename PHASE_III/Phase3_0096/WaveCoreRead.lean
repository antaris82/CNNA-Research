import Phase3_0096.WaveFiniteBudget
import Phase3_0093.WaveMaskTransport

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

def p3ctCoreStep (q : TreeN) (k : QStar) (u : R186DiracCore q) : R186DiracCore q :=
  let a := r186DiracDiagonal q (fun n => cnnaWaveA k (omegaHaarDepthRate q n)) u
  let b := r186DiracDiagonal q (fun n => cnnaWaveB k (omegaHaarDepthRate q n)) (cnnaWaveGenerator q u)
  (a.1.add b.1,a.2.add b.2)

theorem p3ct_core_step_read (q : TreeN) (k : QStar) (u : R186DiracCore q)
    (c : Child q) (w : Word (Child q)) :
    let v := p3ctCoreStep q k u
    (v.2.fn (c::w),v.1.fn (c::w)) =
      cnnaWaveMode k (omegaHaarWordRate q (c::w)) (u.2.fn (c::w)) (u.1.fn (c::w)) := by
  let r := omegaHaarWordRate q (c::w)
  let a := cnnaWaveA k r
  let b := cnnaWaveB k r
  let x := u.2.fn (c::w)
  let p := u.1.fn (c::w)
  change (a*x+b*p,a*p+b*(r * -x)) = (a*x+b*p,a*p + -(r*b*x))
  rw [mul_neg r x,mul_neg b (r*x),← mul_assoc b r x,mul_comm b r]

theorem p3ct_core_step_constant (q : TreeN) (k : QStar) (u : R186DiracCore q) :
    let v := p3ctCoreStep q k u
    (v.2.fn [],v.1.fn []) = (u.2.fn [],u.1.fn []) := by
  have ha : cnnaWaveA k 𝟘 = 𝟙 := by
    unfold cnnaWaveA
    rw [mul_zero,neg_zero,add_zero,inv_one,mul_one]
  change (cnnaWaveA k 𝟘 * u.2.fn [] + cnnaWaveB k 𝟘 * 𝟘,
    cnnaWaveA k 𝟘 * u.1.fn [] + cnnaWaveB k 𝟘 * (𝟘 * -u.2.fn [])) = _
  simp only [ha,zero_mul,mul_zero,one_mul,add_zero]

theorem p3ct_core_step_point_energy (q : TreeN) (k : QStar) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (w : Word (Child q)) :
    let v := p3ctCoreStep q k u
    p3ctModeEnergy (omegaHaarWordRate q w) (v.2.fn w,v.1.fn w) =
      p3ctModeEnergy (omegaHaarWordRate q w) (u.2.fn w,u.1.fn w) := by
  dsimp only
  cases w with
  | nil => rw [p3ct_core_step_constant q k u]
  | cons c w =>
    rw [p3ct_core_step_read q k u c w]
    have h := r186ImplicitDen_pos (k*k) q (Word.depth (c::w)) (mul_self_nonneg k) hq hp
    rw [omegaHaarDepthRate_word] at h
    exact cnnaWaveMode_energy k _ _ _ (ne_zero_of_pos h)

theorem p3ct_core_step_vanish (q : TreeN) (k : QStar) (u : R186DiracCore q) (n : TreeN)
    (h1 : VanishFrom u.1.fn n) (h2 : VanishFrom u.2.fn n) :
    VanishFrom (p3ctCoreStep q k u).1.fn n ∧ VanishFrom (p3ctCoreStep q k u).2.fn n := by
  have h (w : Word (Child q)) (hw : TreeN.PathLE n (Word.depth w)) :
      ((p3ctCoreStep q k u).2.fn w,(p3ctCoreStep q k u).1.fn w) = (𝟘,𝟘) := by
    cases w with
    | nil => rw [p3ct_core_step_constant q k u,h1 [] hw,h2 [] hw]
    | cons c w =>
      rw [p3ct_core_step_read q k u c w,h1 (c::w) hw,h2 (c::w) hw]
      unfold cnnaWaveMode
      simp only [mul_zero,neg_zero,add_zero]
  exact ⟨fun w hw => congrArg Prod.snd (h w hw),fun w hw => congrArg Prod.fst (h w hw)⟩

theorem p3ct_core_energy_sum (q N : TreeN) (u : R186DiracCore q)
    (h1 : VanishFrom u.1.fn (TreeN.succ N)) (h2 : VanishFrom u.2.fn (TreeN.succ N)) :
    r186DiracPair q u u = sumL (Tfull q N).verts (fun w => omegaSectorCylinderWeight q (Word.depth w) *
      p3ctModeEnergy (omegaHaarWordRate q w) (u.2.fn w,u.1.fn w)) := by
  have hv : VanishFrom (omegaHaarSpectralPot u.2).fn (TreeN.succ N) := by
    intro w hw
    change omegaHaarWordRate q w * u.2.fn w = 𝟘
    rw [h2 w hw,mul_zero]
  unfold r186DiracPair omegaHaarFiniteEnergyPair
  rw [omegaHaarWeightedPair_on u.1 u.1 h1,omegaHaarWeightedPair_on (omegaHaarSpectralPot u.2) u.2 hv,← sumL_add]
  apply sumL_congr
  intro w _
  change (omegaSectorCylinderWeight q (Word.depth w)*u.1.fn w)*u.1.fn w +
    (omegaSectorCylinderWeight q (Word.depth w)*(omegaHaarWordRate q w*u.2.fn w))*u.2.fn w = _
  let W := omegaSectorCylinderWeight q (Word.depth w)
  let r := omegaHaarWordRate q w
  let p := u.1.fn w
  let x := u.2.fn w
  change (W*p)*p+(W*(r*x))*x = W*(p*p+r*(x*x))
  rw [mul_assoc W p p,mul_assoc W (r*x) x,mul_assoc r x x,← left_distrib]

theorem p3ct_core_step_energy (q : TreeN) (k : QStar) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    let v := p3ctCoreStep q k u
    r186DiracPair q v v = r186DiracPair q u u := by
  let N := TreeN.maxN u.1.dep u.2.dep
  have h1 := vanishFrom_mono u.1.vanishFrom (succ_le_succ' (TreeN.le_maxN_left u.1.dep u.2.dep))
  have h2 := vanishFrom_mono u.2.vanishFrom (succ_le_succ' (TreeN.le_maxN_right u.1.dep u.2.dep))
  obtain ⟨hv1,hv2⟩ := p3ct_core_step_vanish q k u (TreeN.succ N) h1 h2
  dsimp only
  rw [p3ct_core_energy_sum q N _ hv1 hv2,p3ct_core_energy_sum q N u h1 h2]
  exact sumL_congr (fun w _ => congrArg (fun a : QStar => omegaSectorCylinderWeight q (Word.depth w)*a)
    (p3ct_core_step_point_energy q k u hq hp w))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ctCoreStep
#print axioms LocalStar.Rootless.p3ct_core_step_read
#print axioms LocalStar.Rootless.p3ct_core_step_constant
#print axioms LocalStar.Rootless.p3ct_core_step_point_energy
#print axioms LocalStar.Rootless.p3ct_core_step_vanish
#print axioms LocalStar.Rootless.p3ct_core_energy_sum
#print axioms LocalStar.Rootless.p3ct_core_step_energy
