import Phase3_0269.DarkFiniteFinish

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.DarkCost CNNA.DarkPath CNNA.DarkFiniteFinish
namespace CNNA.DarkFiniteWindow

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion

def finishStream (b : TreeN) (i j : F) (w : State) (n k : TreeN) : C :=
    if k=n then first b i j (bank b w n)
    else if k=s n then second j (bank b w n)
    else w.inlet k

def finishState (p : N) (c : SixArm.Site) (b : TreeN) (i j : F) (x : V p) (n : TreeN) : V p :=
    preparePrefix p c (SixArm.read p c x).x (finishStream b i j (SixArm.read p c x) n) (s (s n))

theorem finish_reads (p : N) (c : SixArm.Site) (b : TreeN) (i j : F) (x : V p) (n : TreeN) :
        let w := SixArm.read p c x
        let v := SixArm.read p c (finishState p c b i j x n)
        v.x=w.x ∧ v.stored=(fun _ => czero) ∧
        (∀ k, TreeN.PathLT k n → v.inlet k=w.inlet k) ∧
        v.inlet n=first b i j (bank b w n) ∧
        v.inlet (s n)=second j (bank b w n) ∧
        (∀ k, TreeN.PathLE (s (s n)) k → v.inlet k=czero) := by
    intro w v
    obtain ⟨hb,ht,hp,hz⟩ := omega_prefix_realization p c w.x (finishStream b i j w n) (s (s n))
    refine ⟨hb,ht,?_,?_,?_,hz⟩
    · intro k hk
      have hh := hp k (TreeN.lt_trans hk (TreeN.lt_trans (TreeN.lt_succ_self n) (TreeN.lt_succ_self (s n))))
      change v.inlet k = finishStream b i j w n k at hh
      rw [hh,finishStream,ite_eq_right (TreeN.ne_of_lt hk),
          ite_eq_right (TreeN.ne_of_lt (TreeN.lt_trans hk (TreeN.lt_succ_self n)))]
    · have h := hp n (TreeN.lt_trans (TreeN.lt_succ_self n) (TreeN.lt_succ_self (s n)))
      change v.inlet n = finishStream b i j w n n at h
      rw [h,finishStream,ite_eq_left rfl]
    · have h := hp (s n) (TreeN.lt_succ_self (s n))
      change v.inlet (s n) = finishStream b i j w n (s n) at h
      rw [h,finishStream,ite_eq_right (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self n))),ite_eq_left rfl]

theorem finish_finite (p : N) (c : SixArm.Site) (b : TreeN) (i j : F)
        (hi : cl104A b*i=𝟙) (hj : cl104Beta b*j=𝟙)
        (x : V p) (n : TreeN) (hd : silent b (SixArm.read p c x)) :
        let w := SixArm.read p c x
        let v := SixArm.read p c (finishState p c b i j x n)
        (∀ k, TreeN.PathLT k (s (s n)) → negAxis (pulse b (rotor b) v k)=𝟘) ∧
        bank b v (s (s n))=czero ∧
        (∀ k, TreeN.PathLE (s (s n)) k → v.inlet k=czero) ∧
        inputPrefix v.inlet (s (s n)) =
            inputPrefix w.inlet n+(D (first b i j (bank b w n))+D (second j (bank b w n))) := by
    intro w v
    obtain ⟨hx,_,hp,h1,h2,ht⟩ := finish_reads p c b i j x n
    obtain ⟨hb,hE⟩ := FiniteGain.prefix_agree b (rotor b) v w hx n hp
    change bank b v n=bank b w n at hb
    let a := bank b w n
    let u := collision b (rotor b) (a,first b i j a)
    let z := collision b (rotor b) (u.1,second j a)
    have hfirst : (bank b v (s n),pulse b (rotor b) v n)=u := by
        rw [at_tick,hb,h1]
    have hsecond : (bank b v (s (s n)),pulse b (rotor b) v (s n))=z := by
        have hh : bank b v (s n)=u.1 := congrArg Prod.fst hfirst
        rw [at_tick,hh,h2]
    obtain ⟨hd1,hd2,hz⟩ := two_dark_finish b i j hi hj a
    refine ⟨?_,(congrArg Prod.fst hsecond).trans hz,ht,?_⟩
    · intro k hk
      rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hk) with h|h
      · have hh : pulse b (rotor b) v (s n)=z.2 := congrArg Prod.snd hsecond
        rw [h,hh]
        exact hd2
      · rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h) with e|e
        · have hh : pulse b (rotor b) v n=u.2 := congrArg Prod.snd hfirst
          rw [e,hh]
          exact hd1
        · have hb' := (FiniteGain.prefix_agree b (rotor b) v w hx k
                (fun l hl => hp l (TreeN.lt_trans hl e))).1
          have hpair := at_tick b v k
          change (bank b v (s k),pulse b (rotor b) v k)=_ at hpair
          change bank b v k=bank b w k at hb'
          rw [hb',hp k e] at hpair
          have hpair' := at_tick b w k
          have h : pulse b (rotor b) v k=pulse b (rotor b) w k :=
              (congrArg Prod.snd hpair).trans (congrArg Prod.snd hpair').symm
          rw [h]
          exact hd k
    · change D (v.inlet (s n))+(D (v.inlet n)+inputPrefix v.inlet n)=_
      rw [h1,h2,hE]
      change D (second j a)+(D (first b i j a)+inputPrefix w.inlet n)=_
      rw [add_comm (D (first b i j a)) (inputPrefix w.inlet n),
          add_left_comm (D (second j a)) (inputPrefix w.inlet n),add_comm (D (second j a)) (D (first b i j a))]

theorem finish_cost_limit (b : TreeN) (i j : F) (z : TreeN → C)
        (hz : ConvergesTo (fun n => D (z n)) 𝟘) :
        ConvergesTo (fun n => D (first b i j (z n))+D (second j (z n))) 𝟘 := by
    have h := TreeR.converges_mul (omegaRealConverges_constant (finishCap b i j)) hz
    rw [mul_zero] at h
    intro k
    obtain ⟨m,hm⟩ := h k
    refine ⟨m,fun n hn => ?_⟩
    have hp := ofQ_le_ofQ (eps_nonneg (K:=QStar) k)
    rw [ofQ_zero] at hp
    exact ⟨TreeR.le_trans (finish_cap b i j (z n)) (hm n hn).1,
        c109_add_nonneg (c109_add_nonneg (norm_nonneg _) (norm_nonneg _)) hp⟩

theorem finite_window_limit (p : N) (c : SixArm.Site) (b : TreeN) (i j : F)
        (hi : cl104A b*i=𝟙) (hj : cl104Beta b*j=𝟙)
        (x : V p) (hd : silent b (SixArm.read p c x)) (I : F)
        (hI : ConvergesTo (inputPrefix (SixArm.read p c x).inlet) I) :
        ConvergesTo (fun n => inputPrefix (SixArm.read p c (finishState p c b i j x n)).inlet (s (s n))) I := by
    have hbank : (fun n => D (bank b (SixArm.read p c x) n)) =
            (fun n => D (SixArm.bank p c (SixArm.path p c b (rotor b) x n))) := by
        funext n
        unfold bank
        rw [← SixArm.read_path p c b (rotor b) (rotor_unit b) x n]
        rfl
    have h := finish_cost_limit b i j (bank b (SixArm.read p c x))
        (hbank.symm ▸ SixArmDecision.omega_active_drain p c b (rotor b) (rotor_unit b) x)
    have hh := TreeR.converges_add hI h
    rw [add_zero] at hh
    have he (n : TreeN) := (finish_finite p c b i j hi hj x n hd).2.2.2
    rw [funext he]
    exact hh


theorem finish_all_dark (p : N) (c : SixArm.Site) (b : TreeN) (i j : F)
        (hi : cl104A b*i=𝟙) (hj : cl104Beta b*j=𝟙)
        (x : V p) (n : TreeN) (hd : silent b (SixArm.read p c x)) :
        silent b (SixArm.read p c (finishState p c b i j x n)) := by
    let v := SixArm.read p c (finishState p c b i j x n)
    obtain ⟨hp,hz,ht,_⟩ := finish_finite p c b i j hi hj x n hd
    intro k
    rcases TreeN.le_or_lt (s (s n)) k with h|h
    · obtain ⟨l,hl⟩ := TreeN.exists_of_le h
      have hquiet : quiet (run b (rotor b) v (s (s n))) := by
          intro j
          rw [inlet_clock]
          exact ht _ (TreeN.le_add _ _)
      change negAxis (pulse b (rotor b) v k)=𝟘
      rw [hl,pulse_concat,emission b (rotor b) _ hquiet]
      change (run b (rotor b) v (s (s n))).x=czero at hz
      rw [hz,outletPhase,r173Rotation_mul_comm czero,cmul_zero,cmul_zero]
      exact add_zero 𝟘
    · exact hp k h

theorem finite_terminal_lower (p : N) (c : SixArm.Site) (b : TreeN) (x : V p)
        (n : TreeN) (hd : silent b (SixArm.read p c x))
        (hz : bank b (SixArm.read p c x) n=czero)
        (v : C) (hv : MomentSpec (nativeOutletSurvival b) (rotor b) v)
        (i : F) (hi : (nativeOutletSurvival b+nativeOutletSurvival b)*i=𝟙) (hip : 𝟘 < i) :
        DarkBudgetComplete.price b v (SixArm.read p c x).x i ≤
            inputPrefix (SixArm.read p c x).inlet n := by
    have h := DarkPath.path_lower b (SixArm.read p c x) hd n
    rw [hz] at h
    have hzero : cost b czero=𝟘 := by
        unfold cost value pos negAxis sq czero
        simp only [neg_zero,add_zero,mul_zero]
    rw [hzero,add_zero] at h
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hip) h
    rw [DarkBudgetComplete.charge_double,← mul_assoc,mul_comm i (nativeOutletSurvival b+nativeOutletSurvival b),hi,one_mul,
        ← DarkBudgetComplete.price_cost b v hv i hi] at hh
    exact hh

theorem finite_approaches_minimum (p : N) (c : SixArm.Site) (b : TreeN)
        (z v : C) (hv : MomentSpec (nativeOutletSurvival b) (rotor b) v)
        (i : F) (hi : (nativeOutletSurvival b+nativeOutletSurvival b)*i=𝟙) (hip : 𝟘 < i) :
        ∃ a : TreeN → V p, (∀ n, let w := SixArm.read p c (a n)
            w.x=z ∧ silent b w ∧ bank b w (s (s n))=czero ∧
            (∀ k, TreeN.PathLE (s (s n)) k → w.inlet k=czero) ∧
            DarkBudgetComplete.price b v z i ≤ inputPrefix w.inlet (s (s n))) ∧
            ConvergesTo (fun n => inputPrefix (SixArm.read p c (a n)).inlet (s (s n)))
                (DarkBudgetComplete.price b v z i) := by
    obtain ⟨x,hx,_,hd,_,hI,_,_⟩ := DarkBudgetComplete.price_attainment p c b z v hv i hi
    obtain ⟨j,k,hj,hk⟩ := inverses b
    let a := fun n => finishState p c b j k x n
    refine ⟨a,?_,finite_window_limit p c b j k hj hk x hd _ hI⟩
    intro n
    have h := (finish_reads p c b j k x n).1
    have he : (SixArm.read p c (a n)).x=z := h.trans hx
    have hs := finish_all_dark p c b j k hj hk x n hd
    obtain ⟨_,hz,ht,_⟩ := finish_finite p c b j k hj hk x n hd
    refine ⟨he,hs,hz,ht,?_⟩
    rw [← he]
    exact finite_terminal_lower p c b (a n) (s (s n)) hs hz v hv i hi hip

end CNNA.DarkFiniteWindow
