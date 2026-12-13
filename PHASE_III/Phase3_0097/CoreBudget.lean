import Phase3_0097.CoreIteration

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3cu_core_difference_read {q : TreeN} (u v : R186DiracCore q) (w : Word (Child q)) :
    ((p3cuCoreDifference u v).2.fn w,(p3cuCoreDifference u v).1.fn w) =
      p3ctModeDifference (u.2.fn w,u.1.fn w) (v.2.fn w,v.1.fn w) := rfl

theorem p3cu_core_masked_budget (q N : TreeN) (keep : TreeN → Bool) (k l : QStar) (m n : TreeN)
    (u : R186DiracCore q) (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (h1 : VanishFrom u.1.fn (TreeN.succ N)) (h2 : VanishFrom u.2.fn (TreeN.succ N)) :
    let fine := p3cuCoreIterate q l n u
    let coarse := p3cuCoreIterate q k m u
    let d := p3cuCoreDifference fine (p3cuCoreMask keep coarse)
    r186DiracPair q d d =
      sumL (Tfull q N).verts (fun w => if keep (Word.depth w) then 𝟘 else
        omegaSectorCylinderWeight q (Word.depth w) * p3ctModeEnergy (omegaHaarWordRate q w) (u.2.fn w,u.1.fn w)) +
      sumL (Tfull q N).verts (fun w => if keep (Word.depth w) then
        omegaSectorCylinderWeight q (Word.depth w) * p3ctModeEnergy (omegaHaarWordRate q w)
          (p3ctModeDifference (fine.2.fn w,fine.1.fn w) (coarse.2.fn w,coarse.1.fn w)) else 𝟘) := by
  let fine := p3cuCoreIterate q l n u
  let coarse := p3cuCoreIterate q k m u
  let d := p3cuCoreDifference fine (p3cuCoreMask keep coarse)
  obtain ⟨hf1,hf2⟩ := p3cu_core_iterate_vanish q l n (TreeN.succ N) u h1 h2
  obtain ⟨hc1,hc2⟩ := p3cu_core_iterate_vanish q k m (TreeN.succ N) u h1 h2
  obtain ⟨hm1,hm2⟩ := p3cu_core_mask_vanish keep coarse (TreeN.succ N) hc1 hc2
  obtain ⟨hd1,hd2⟩ := p3cu_core_difference_vanish fine (p3cuCoreMask keep coarse) (TreeN.succ N) hf1 hf2 hm1 hm2
  dsimp only
  rw [p3ct_core_energy_sum q N d hd1 hd2,← sumL_add]
  apply sumL_congr
  intro w _
  let W := omegaSectorCylinderWeight q (Word.depth w)
  let r := omegaHaarWordRate q w
  let a := (fine.2.fn w,fine.1.fn w)
  let b := (coarse.2.fn w,coarse.1.fn w)
  change W * p3ctModeEnergy r (d.2.fn w,d.1.fn w) =
    (if keep (Word.depth w) then 𝟘 else W*p3ctModeEnergy r (u.2.fn w,u.1.fn w)) +
    (if keep (Word.depth w) then W*p3ctModeEnergy r (p3ctModeDifference a b) else 𝟘)
  change W * p3ctModeEnergy r ((p3cuCoreDifference fine (p3cuCoreMask keep coarse)).2.fn w,
    (p3cuCoreDifference fine (p3cuCoreMask keep coarse)).1.fn w) = _
  rw [p3cu_core_difference_read,p3cu_core_mask_read]
  unfold p3ctMaskedWave; change W * p3ctModeEnergy r (p3ctModeDifference a (if keep (Word.depth w) then b else (𝟘,𝟘))) = _
  cases keep (Word.depth w) with
  | false =>
    change W*p3ctModeEnergy r (p3ctModeDifference a (𝟘,𝟘)) = W*p3ctModeEnergy r (u.2.fn w,u.1.fn w)+𝟘
    rw [p3ct_mode_difference_zero,add_zero]
    exact congrArg (fun x : QStar => W*x) (p3cu_core_iterate_point_energy q l n u hq hp w)
  | true =>
    change W*p3ctModeEnergy r (p3ctModeDifference a b) = 𝟘+W*p3ctModeEnergy r (p3ctModeDifference a b)
    rw [zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cu_core_difference_read
#print axioms LocalStar.Rootless.p3cu_core_masked_budget
