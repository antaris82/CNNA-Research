import Phase3_0113.RankReadout

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy PolyId

private abbrev AP := PE × PE × PE
private abbrev AR := TreeR QStar × TreeR QStar × TreeR QStar
private def ph : PE := PE.var TreeN.zero
private def ptwo : PE := PE.one + PE.one
private def amap (v : AP) : AP :=
  (ptwo*v.1 + -v.1, -v.2.1, (ptwo*v.1)*ph + -v.2.2)
private def bmap (v : AP) : AP :=
  (-v.1, ptwo*v.2.1 + -v.2.1, (ptwo*v.2.1)*ph + -v.2.2)
private def mmap (v : AP) : AP :=
  ((ptwo*v.2.2)*ph + -v.1, (ptwo*v.2.2)*ph + -v.2.1, ptwo*v.2.2 + -v.2.2)
private def ae (h : TreeR QStar) (v : AP) : AR :=
  (v.1.eval (lookup [h]),v.2.1.eval (lookup [h]),v.2.2.eval (lookup [h]))

def p3dlAxisReadA (h : TreeR QStar) (v : AR) : AR :=
  (omegaRealTwo*v.1 + -v.1, -v.2.1, (omegaRealTwo*v.1)*h + -v.2.2)
def p3dlAxisReadB (h : TreeR QStar) (v : AR) : AR :=
  (-v.1, omegaRealTwo*v.2.1 + -v.2.1, (omegaRealTwo*v.2.1)*h + -v.2.2)
def p3dlAxisReadM (h : TreeR QStar) (v : AR) : AR :=
  ((omegaRealTwo*v.2.2)*h + -v.1, (omegaRealTwo*v.2.2)*h + -v.2.1, omegaRealTwo*v.2.2 + -v.2.2)

private def av0 : AP :=
  (((ptwo * (ptwo * (ptwo * (ptwo * PE.one)))) * ph * ph * ph * ph * ph) + (-((ptwo * (ptwo * (PE.one + (ptwo * PE.one)))) * ph * ph * ph)) + ((PE.one + (ptwo * PE.one)) * ph), ((ptwo * (ptwo * (ptwo * (ptwo * PE.one)))) * ph * ph * ph * ph * ph) + (-((ptwo * (ptwo * (PE.one + (ptwo * PE.one)))) * ph * ph * ph)) + ((PE.one + (ptwo * PE.one)) * ph), ((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph * ph) + (-((ptwo * (ptwo * PE.one)) * ph * ph)) + PE.one)
private def av1 : AP :=
  (((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), ((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), ((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph * ph) + (-((ptwo * (ptwo * PE.one)) * ph * ph)) + PE.one)
private def av2 : AP :=
  ((-((ptwo * (ptwo * PE.one)) * ph * ph * ph)) + (ph), ((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), ((ptwo * PE.one) * ph * ph) + (-PE.one))
private def av3 : AP :=
  (((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph) + (-((PE.one + (ptwo * PE.one)) * ph)), (-(ph)), ((ptwo * PE.one) * ph * ph) + (-PE.one))
private def av4 : AP :=
  ((-((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph)) + ((PE.one + (ptwo * PE.one)) * ph), (-(ph)), (-((ptwo * (ptwo * PE.one)) * ph * ph)) + PE.one)
private def av5 : AP :=
  ((-(ph)), (-((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph)) + ((PE.one + (ptwo * PE.one)) * ph), (-((ptwo * (ptwo * PE.one)) * ph * ph)) + PE.one)
private def av6 : AP :=
  ((-(ph)), ((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph) + (-((PE.one + (ptwo * PE.one)) * ph)), ((ptwo * PE.one) * ph * ph) + (-PE.one))
private def av7 : AP :=
  (((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), (-((ptwo * (ptwo * PE.one)) * ph * ph * ph)) + (ph), ((ptwo * PE.one) * ph * ph) + (-PE.one))
private def av8 : AP :=
  (((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), ((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), ((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph * ph) + (-((ptwo * (ptwo * PE.one)) * ph * ph)) + PE.one)
private def av9 : AP :=
  ((-((ptwo * (ptwo * PE.one)) * ph * ph * ph)) + (ph), ((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), ((ptwo * PE.one) * ph * ph) + (-PE.one))
private def av10 : AP :=
  (((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph) + (-((PE.one + (ptwo * PE.one)) * ph)), (-(ph)), ((ptwo * PE.one) * ph * ph) + (-PE.one))
private def av11 : AP :=
  ((-((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph)) + ((PE.one + (ptwo * PE.one)) * ph), (-(ph)), (-((ptwo * (ptwo * PE.one)) * ph * ph)) + PE.one)
private def av12 : AP :=
  ((-(ph)), (-((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph)) + ((PE.one + (ptwo * PE.one)) * ph), (-((ptwo * (ptwo * PE.one)) * ph * ph)) + PE.one)
private def av13 : AP :=
  ((-(ph)), ((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph) + (-((PE.one + (ptwo * PE.one)) * ph)), ((ptwo * PE.one) * ph * ph) + (-PE.one))
private def av14 : AP :=
  (((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), (-((ptwo * (ptwo * PE.one)) * ph * ph * ph)) + (ph), ((ptwo * PE.one) * ph * ph) + (-PE.one))
private def av15 : AP :=
  (((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), ((ptwo * (ptwo * PE.one)) * ph * ph * ph) + (-(ph)), ((ptwo * (ptwo * (ptwo * PE.one))) * ph * ph * ph * ph) + (-((ptwo * (ptwo * PE.one)) * ph * ph)) + PE.one)

def p3dlAxisRead (h : TreeR QStar) : AR := ae h av0

private theorem axstep0 (h : TreeR QStar) : p3dlAxisReadM h (ae h av0) = ae h av1 := by
  change ae h (mmap av0) = ae h av1
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av0).1 av1.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av0).2.1 av1.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av0).2.2 av1.2.2 = true from by decide +kernel)

private theorem axstep1 (h : TreeR QStar) : p3dlAxisReadB h (ae h av1) = ae h av2 := by
  change ae h (bmap av1) = ae h av2
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av1).1 av2.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av1).2.1 av2.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av1).2.2 av2.2.2 = true from by decide +kernel)

private theorem axstep2 (h : TreeR QStar) : p3dlAxisReadM h (ae h av2) = ae h av3 := by
  change ae h (mmap av2) = ae h av3
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av2).1 av3.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av2).2.1 av3.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av2).2.2 av3.2.2 = true from by decide +kernel)

private theorem axstep3 (h : TreeR QStar) : p3dlAxisReadB h (ae h av3) = ae h av4 := by
  change ae h (bmap av3) = ae h av4
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av3).1 av4.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av3).2.1 av4.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av3).2.2 av4.2.2 = true from by decide +kernel)

private theorem axstep4 (h : TreeR QStar) : p3dlAxisReadM h (ae h av4) = ae h av5 := by
  change ae h (mmap av4) = ae h av5
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av4).1 av5.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av4).2.1 av5.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av4).2.2 av5.2.2 = true from by decide +kernel)

private theorem axstep5 (h : TreeR QStar) : p3dlAxisReadA h (ae h av5) = ae h av6 := by
  change ae h (amap av5) = ae h av6
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av5).1 av6.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av5).2.1 av6.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av5).2.2 av6.2.2 = true from by decide +kernel)

private theorem axstep6 (h : TreeR QStar) : p3dlAxisReadM h (ae h av6) = ae h av7 := by
  change ae h (mmap av6) = ae h av7
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av6).1 av7.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av6).2.1 av7.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av6).2.2 av7.2.2 = true from by decide +kernel)

private theorem axstep7 (h : TreeR QStar) : p3dlAxisReadA h (ae h av7) = ae h av8 := by
  change ae h (amap av7) = ae h av8
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av7).1 av8.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av7).2.1 av8.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av7).2.2 av8.2.2 = true from by decide +kernel)

private theorem axstep8 (h : TreeR QStar) : p3dlAxisReadB h (ae h av8) = ae h av9 := by
  change ae h (bmap av8) = ae h av9
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av8).1 av9.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av8).2.1 av9.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av8).2.2 av9.2.2 = true from by decide +kernel)

private theorem axstep9 (h : TreeR QStar) : p3dlAxisReadM h (ae h av9) = ae h av10 := by
  change ae h (mmap av9) = ae h av10
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av9).1 av10.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av9).2.1 av10.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av9).2.2 av10.2.2 = true from by decide +kernel)

private theorem axstep10 (h : TreeR QStar) : p3dlAxisReadB h (ae h av10) = ae h av11 := by
  change ae h (bmap av10) = ae h av11
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av10).1 av11.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av10).2.1 av11.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (bmap av10).2.2 av11.2.2 = true from by decide +kernel)

private theorem axstep11 (h : TreeR QStar) : p3dlAxisReadM h (ae h av11) = ae h av12 := by
  change ae h (mmap av11) = ae h av12
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av11).1 av12.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av11).2.1 av12.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av11).2.2 av12.2.2 = true from by decide +kernel)

private theorem axstep12 (h : TreeR QStar) : p3dlAxisReadA h (ae h av12) = ae h av13 := by
  change ae h (amap av12) = ae h av13
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av12).1 av13.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av12).2.1 av13.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av12).2.2 av13.2.2 = true from by decide +kernel)

private theorem axstep13 (h : TreeR QStar) : p3dlAxisReadM h (ae h av13) = ae h av14 := by
  change ae h (mmap av13) = ae h av14
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av13).1 av14.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av13).2.1 av14.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av13).2.2 av14.2.2 = true from by decide +kernel)

private theorem axstep14 (h : TreeR QStar) : p3dlAxisReadA h (ae h av14) = ae h av15 := by
  change ae h (amap av14) = ae h av15
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av14).1 av15.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av14).2.1 av15.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (amap av14).2.2 av15.2.2 = true from by decide +kernel)

private theorem axstep15 (h : TreeR QStar) : p3dlAxisReadM h (ae h av15) = ae h av0 := by
  change ae h (mmap av15) = ae h av0
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av15).1 av0.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av15).2.1 av0.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (mmap av15).2.2 av0.2.2 = true from by decide +kernel)

theorem p3dl_axis_scalar_fixed (h : TreeR QStar) :
    p3dkReadEcho (p3dlAxisReadM h) (p3dlAxisReadA h)
      (p3dkReadEcho (p3dlAxisReadM h) (p3dlAxisReadB h)
        (p3dkReadEcho (p3dlAxisReadA h) (p3dlAxisReadM h)
          (p3dkReadEcho (p3dlAxisReadB h) (p3dlAxisReadM h) (p3dlAxisRead h)))) = p3dlAxisRead h := by
  unfold p3dkReadEcho p3dlAxisRead
  rw [axstep0, axstep1, axstep2, axstep3, axstep4, axstep5, axstep6, axstep7, axstep8, axstep9, axstep10, axstep11, axstep12, axstep13, axstep14, axstep15]

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "AddH" => omegaHaarCompletion_add g
local notation "D" => omegaHaarCompletion_difference g
local notation "ev" => r181ResponseEval g

theorem p3dl_isometry_fix_of_read (a b m : H) (W : H → H) (α β γ : TreeR QStar)
    (hiso : ∀ u, B (W u) (W u) = B u u) :
    let v := AddH (S α a) (AddH (S β b) (S γ m))
    p3dkTripleRead g a b m (W v) = p3dkTripleRead g a b m v → W v = v := by
  intro v hr
  have ha : B a (W v) = B a v := congrArg Prod.fst hr
  have hb : B b (W v) = B b v := congrArg (fun x => x.2.1) hr
  have hm : B m (W v) = B m v := congrArg (fun x => x.2.2) hr
  have hp : B v (W v) = B v v := by
    change B (AddH (S α a) (AddH (S β b) (S γ m))) (W v) =
      B (AddH (S α a) (AddH (S β b) (S γ m))) v
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,ha,hb,hm]
  apply (omegaHaarCompletion_difference_zero_iff g _ _).mp
  apply (omegaHaarCompletion_pair_definite g _).mp
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,hiso v,omegaHaarCompletion_pair_comm g (W v) v,hp]
  simp only [add_neg_cancel,neg_zero,add_zero]

def p3dlAxisAlpha (h : TreeR QStar) : TreeR QStar :=
  (ptwo*ph*(PE.one + -(ptwo*ph*ph))).eval (lookup [h])
def p3dlAxisGamma (h : TreeR QStar) : TreeR QStar :=
  ((PE.one + -(ptwo*ptwo*ph*ph))*(PE.one + -(ptwo*ptwo*ph*ph))).eval (lookup [h])
def p3dlAxisVector (a b m : H) (h : TreeR QStar) : H :=
  AddH (S (p3dlAxisAlpha h) a) (AddH (S (p3dlAxisAlpha h) b) (S (p3dlAxisGamma h) m))

variable (a b m : OmegaHaarNamedEnergyCompletion g) (h : TreeR QStar)
variable (haa : omegaHaarCompletion_pair g a a = 𝟙) (hbb : omegaHaarCompletion_pair g b b = 𝟙) (hmm : omegaHaarCompletion_pair g m m = 𝟙)
variable (hab : omegaHaarCompletion_pair g a b = 𝟘) (ham : omegaHaarCompletion_pair g a m = h) (hbm : omegaHaarCompletion_pair g b m = h)

private def alphap : PE := ptwo*ph*(PE.one + -(ptwo*ph*ph))
private def gammap : PE := (PE.one + -(ptwo*ptwo*ph*ph))*(PE.one + -(ptwo*ptwo*ph*ph))

include haa hbb hmm hab ham hbm in
theorem p3dl_axis_vector_read : p3dkTripleRead g a b m (p3dlAxisVector g a b m h) = p3dlAxisRead h := by
  have hba : B b a = 𝟘 := (omegaHaarCompletion_pair_comm g b a).trans hab
  have hma : B m a = h := (omegaHaarCompletion_pair_comm g m a).trans ham
  have hmb : B m b = h := (omegaHaarCompletion_pair_comm g m b).trans hbm
  unfold p3dkTripleRead p3dlAxisVector
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    haa,hbb,hmm,hab,hba,ham,hma,hbm,hmb,mul_one,mul_zero,zero_add]
  apply Prod.ext
  · exact polyCheck_sound (lookup [h]) (show polyCheck (alphap + gammap*ph) av0.1 = true from by decide +kernel)
  · apply Prod.ext
    · exact polyCheck_sound (lookup [h]) (show polyCheck (alphap + gammap*ph) av0.2.1 = true from by decide +kernel)
    · exact polyCheck_sound (lookup [h]) (show polyCheck (alphap*ph + (alphap*ph + gammap)) av0.2.2 = true from by decide +kernel)

include haa hbb hmm hab ham hbm in
theorem p3dl_generated_axis_fixed (A E M : R181ResponseExpr)
    (hA : ∀ y, ev A y = S (𝟙 * B a y) a)
    (hE : ∀ y, ev E y = S (𝟙 * B b y) b)
    (hM : ∀ y, ev M y = S (𝟙 * B m y) m) :
    ev (p3djGeneratedCommutatorExpr A E M) (p3dlAxisVector g a b m h) = p3dlAxisVector g a b m h := by
  have hba : B b a = 𝟘 := (omegaHaarCompletion_pair_comm g b a).trans hab
  have hma : B m a = h := (omegaHaarCompletion_pair_comm g m a).trans ham
  have hmb : B m b = h := (omegaHaarCompletion_pair_comm g m b).trans hbm
  let read := p3dkTripleRead g a b m
  have ra (u : H) : read (ev (p3djGeneratedReflectionExpr A) u) = p3dlAxisReadA h (read u) := by
    change p3dkTripleRead g a b m (ev (p3djGeneratedReflectionExpr A) u) = _
    rw [p3dk_triple_read_A g A a b m 𝟙 hA u]
    simp only [p3dkTripleReflectionRead,p3dlAxisReadA,read,haa,hba,hma,one_mul,mul_one,mul_zero,zero_add]
  have rb (u : H) : read (ev (p3djGeneratedReflectionExpr E) u) = p3dlAxisReadB h (read u) := by
    change p3dkTripleRead g a b m (ev (p3djGeneratedReflectionExpr E) u) = _
    rw [p3dk_triple_read_B g E a b m 𝟙 hE u]
    simp only [p3dkTripleReflectionRead,p3dlAxisReadB,read,hab,hbb,hmb,one_mul,mul_one,mul_zero,zero_add]
  have rm (u : H) : read (ev (p3djGeneratedReflectionExpr M) u) = p3dlAxisReadM h (read u) := by
    change p3dkTripleRead g a b m (ev (p3djGeneratedReflectionExpr M) u) = _
    rw [p3dk_triple_read_M g M a b m 𝟙 hM u]
    simp only [p3dkTripleReflectionRead,p3dlAxisReadM,read,ham,hbm,hmm,one_mul,mul_one]
  have fa : ev A a = a := by rw [hA,haa,one_mul,omegaHaarCompletion_scale_one]
  have fb : ev E b = b := by rw [hE,hbb,one_mul,omegaHaarCompletion_scale_one]
  have fm : ev M m = m := by rw [hM,hmm,one_mul,omegaHaarCompletion_scale_one]
  let W := ev (p3djGeneratedCommutatorExpr A E M)
  have hi (u : H) : B (W u) (W u) = B u u :=
    p3dj_generated_commutator_pair g A E M (p3dj_rank_selfAdjoint g A a 𝟙 hA)
      (p3dj_rank_idem g A a 𝟙 hA fa) (p3dj_rank_selfAdjoint g E b 𝟙 hE)
      (p3dj_rank_idem g E b 𝟙 hE fb) (p3dj_rank_selfAdjoint g M m 𝟙 hM)
      (p3dj_rank_idem g M m 𝟙 hM fm) u u
  let v := p3dlAxisVector g a b m h
  have hv : read v = p3dlAxisRead h := p3dl_axis_vector_read g a b m h haa hbb hmm hab ham hbm
  have hr : read (W v) = read v := by
    have hc := p3dk_read_commutator g read (p3dlAxisReadA h) (p3dlAxisReadB h) (p3dlAxisReadM h) A E M ra rb rm v
    change read (W v) = _ at hc
    rw [hv,p3dl_axis_scalar_fixed] at hc
    exact hc.trans hv.symm
  exact p3dl_isometry_fix_of_read g a b m W (p3dlAxisAlpha h) (p3dlAxisAlpha h) (p3dlAxisGamma h) hi hr

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dlAxisReadA
#print axioms LocalStar.Rootless.p3dlAxisReadB
#print axioms LocalStar.Rootless.p3dlAxisReadM
#print axioms LocalStar.Rootless.p3dlAxisRead
#print axioms LocalStar.Rootless.p3dl_axis_scalar_fixed
#print axioms LocalStar.Rootless.p3dl_isometry_fix_of_read
#print axioms LocalStar.Rootless.p3dlAxisAlpha
#print axioms LocalStar.Rootless.p3dlAxisGamma
#print axioms LocalStar.Rootless.p3dlAxisVector
#print axioms LocalStar.Rootless.p3dl_axis_vector_read
#print axioms LocalStar.Rootless.p3dl_generated_axis_fixed
