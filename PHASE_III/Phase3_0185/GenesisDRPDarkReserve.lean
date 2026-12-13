import Phase3_0185.GenesisDRPLoadOptimality

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "X" => ffLateralOut
local notation "Z" => omegaHaarCompletion_zero
local notation "c" => ffRecordSelfAmplitude
local notation "d" => ffDRPPortTransfer
local notation "q" => ffDRPLoadWeight
local notation "pw" => ffDRPLoadPower

theorem ff_drp_dark_backward_step (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) (h : ffDRPEmit g f a t = 𝟘) :
    ffDRPNext g f a t * c g f = t := by
    have hc := ff_drp_phase_prep_coeff_sum p g f hf
    change a*c g f+t*d g f = 𝟘 at h
    have ha : a*c g f = -(t*d g f) := by
        calc
            _ = (a*c g f+t*d g f)+ -(t*d g f) := by rw [add_assoc,add_neg_cancel,add_zero]
            _ = _ := by rw [h,zero_add]
    change (a*(-omegaRealTwo)+t*c g f)*c g f = _
    rw [right_distrib,mul_assoc a,mul_comm (-omegaRealTwo) (c g f),← mul_assoc a,
        ha,neg_mul_neg,mul_assoc t (d g f),mul_comm (d g f) omegaRealTwo,
        mul_assoc t (c g f),← left_distrib,add_comm _ (c g f*c g f),hc,mul_one]

theorem ff_drp_dark_prefix_memory (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R)
    (h : ffDRPEmissionHistory g f t xs = ffDRPRepeat 𝟘 (LocalStar.countL xs)) :
    ffDRPFoldMemory g f xs t * pw (c g f) (LocalStar.countL xs) = t := by
    induction xs generalizing t with
    | nil => show t*𝟙 = t; rw [mul_one]
    | cons a xs ih =>
        rw [ffDRPEmissionHistory,ff_drp_count_cons,ff_drp_repeat_succ] at h
        have h₀ := (List.cons.inj h).1
        have ht := ih (ffDRPNext g f a t) (List.cons.inj h).2
        rw [ffDRPFoldMemory,ff_drp_count_cons,show pw (c g f) (s (LocalStar.countL xs)) = pw (c g f) (LocalStar.countL xs) * c g f from rfl,← mul_assoc,ht]
        exact ff_drp_dark_backward_step p g f hf a t h₀

theorem ff_drp_dark_matched_history (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    ffDRPEmissionHistory g f (b*pw (c g f) n) (ffDRPMatchedPulses g f b n) =
        ffDRPRepeat 𝟘 n := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        rw [ffDRPMatchedPulses,ffDRPEmissionHistory,show ffDRPLoadMouth g f b (s n) = -((b * pw (c g f) n) * d g f) from rfl,ffDRPLoadPower,
            ← mul_assoc b,ffDRPRepeat]
        let v := b*pw (c g f) n
        have h := ff_drp_load_one p g f hf v 𝟘
        simp only [add_zero,zero_mul] at h
        rw [h.1,h.2,ih]

theorem ff_drp_dark_prefix_unique (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hc : c g f ≠ 𝟘) (xs : List R) (t : R)
    (h : ffDRPEmissionHistory g f t xs = ffDRPRepeat 𝟘 (LocalStar.countL xs)) :
    xs = ffDRPMatchedPulses g f (ffDRPFoldMemory g f xs t) (LocalStar.countL xs) := by
    have ht := ff_drp_dark_prefix_memory p g f hf xs t h
    have hm := ff_drp_dark_matched_history p g f hf (ffDRPFoldMemory g f xs t) (LocalStar.countL xs)
    rw [ht] at hm
    exact ff_drp_full_emission_history_injective g f hc t xs _ (h.trans hm.symm)

private theorem drp_dark_input_pad (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) :
    ffDRPMatchedPulses g f b n ++ [𝟘] =
        ffDRPLoadMouth g f b n :: ffDRPLoadTrain g f b n := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        rw [ffDRPMatchedPulses,List.cons_append,ih,ffDRPLoadTrain]; rfl

theorem ff_drp_dark_prefix_input_cost (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hc : c g f ≠ 𝟘) (xs : List R) (t : R)
    (h : ffDRPEmissionHistory g f t xs = ffDRPRepeat 𝟘 (LocalStar.countL xs)) :
    let b := ffDRPFoldMemory g f xs t
    E p (ffDRPTrain p g o xs)+t*t*q g f = b*b*q g f := by
    dsimp only
    let b := ffDRPFoldMemory g f xs t
    let n := (LocalStar.countL xs)
    have ht : b*pw (c g f) n = t := ff_drp_dark_prefix_memory p g f hf xs t h
    have hx : xs = ffDRPMatchedPulses g f b n := ff_drp_dark_prefix_unique p g f hf hc xs t h
    have he : E p (ffDRPTrain p g o xs) = ffDRPLoadSum g f b n := by
        rw [← ff_drp_arbitrary_train_pad_energy p g o xs,
            show xs++[𝟘] = ffDRPMatchedPulses g f b n++[𝟘] from congrArg (fun ys => ys++[𝟘]) hx,
            drp_dark_input_pad,ff_drp_load_incident_energy]
    have hi := ff_drp_load_inlet_budget p g f hf b n
    rw [ht] at hi
    rw [he]
    exact hi

theorem ff_drp_dark_prefix_cost_scaled (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hc : c g f ≠ 𝟘) (xs : List R) (t : R)
    (h : ffDRPEmissionHistory g f t xs = ffDRPRepeat 𝟘 (LocalStar.countL xs)) :
    let u := pw (c g f) (LocalStar.countL xs)
    (E p (ffDRPTrain p g o xs)+t*t*q g f)*(u*u) = t*t*q g f := by
    dsimp only
    let b := ffDRPFoldMemory g f xs t
    let u := pw (c g f) (LocalStar.countL xs)
    have he : E p (ffDRPTrain p g o xs)+t*t*q g f = b*b*q g f :=
        ff_drp_dark_prefix_input_cost p g f hf hc xs t h
    have ht : b*u=t := ff_drp_dark_prefix_memory p g f hf xs t h
    change (E p (ffDRPTrain p g o xs)+t*t*q g f)*(u*u) = t*t*q g f
    rw [he,← ht]
    simp only [mul_assoc,mul_comm,mul_left_comm]

def ffDRPActualReadHistory (p : N) (g : FFLateralSite) (f : TreeN) : TreeN → H p → List R
    | [], _ => []
    | _ :: n, x =>
        let y := ffRecordMixedStep p g f x
        B p (X p g (s o)) y :: ffDRPActualReadHistory p g f n y

private theorem drp_dark_terminal_read (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t : R) (bs : List R) :
    B p (X p g (s o)) (ffRecordMixedStep p g f (ffDRPState p g f 𝟘 t [] bs)) =
        t*d g f := by
    have htrain : ffDRPTrain p g o [𝟘] = ffDRPTrain p g o [] := by
        change omegaHaarCompletion_add p (omegaHaarCompletion_scale p 𝟘 (ffLateralIn p g o)) (Z p) = Z p
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    have hx : ffDRPState p g f 𝟘 t [𝟘] bs = ffDRPState p g f 𝟘 t [] bs := by
        unfold ffDRPState
        rw [htrain]
    rw [← hx,ff_drp_fixed_readout p g f hf]
    change 𝟘*c g f+t*d g f = _
    rw [zero_mul,zero_add]

theorem ff_drp_actual_dark_trace (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List R) (t : R) (bs : List R) :
    ffDRPActualReadHistory p g f (s (LocalStar.countL xs)) (ffDRPFoldState p g f t bs xs) =
        ffDRPEmissionHistory g f t xs ++ [ffDRPFoldMemory g f xs t*d g f] := by
    induction xs generalizing t bs with
    | nil =>
        rw [ff_drp_count_nil,ffDRPFoldState,show ∀ y, ffDRPActualReadHistory p g f (s o) y = B p (X p g (s o)) (ffRecordMixedStep p g f y) :: ffDRPActualReadHistory p g f o (ffRecordMixedStep p g f y) from fun _ => rfl,drp_dark_terminal_read p g f hf]
        rfl
    | cons a xs ih =>
        rw [ff_drp_count_cons,show ∀ y, ffDRPActualReadHistory p g f (s (s (LocalStar.countL xs))) y = B p (X p g (s o)) (ffRecordMixedStep p g f y) :: ffDRPActualReadHistory p g f (s (LocalStar.countL xs)) (ffRecordMixedStep p g f y) from fun _ => rfl,ffDRPFoldState,
            ffDRPEmissionHistory,ffDRPFoldMemory,List.cons_append]
        cases xs with
        | nil =>
            rw [show ([] : List R)++[𝟘] = [𝟘] from rfl,
                ff_drp_fixed_readout p g f hf,ff_drp_autonomous_round p g f hf]
            exact congrArg (List.cons (ffDRPEmit g f a t)) (ih _ _)
        | cons a' ys =>
            rw [List.cons_append,ff_drp_fixed_readout p g f hf,ff_drp_autonomous_round p g f hf]
            exact congrArg (List.cons (ffDRPEmit g f a t)) (ih _ _)

#print axioms LocalStar.Rootless.ff_drp_dark_backward_step
#print axioms LocalStar.Rootless.ff_drp_dark_prefix_memory
#print axioms LocalStar.Rootless.ff_drp_dark_matched_history
#print axioms LocalStar.Rootless.ff_drp_dark_prefix_unique
#print axioms LocalStar.Rootless.ff_drp_dark_prefix_input_cost
#print axioms LocalStar.Rootless.ff_drp_dark_prefix_cost_scaled
#print axioms LocalStar.Rootless.ff_drp_actual_dark_trace


private theorem drp_dark_history_length (g : FFLateralSite) (f : TreeN) (xs : List R) (t : R) :
    LocalStar.countL (ffDRPEmissionHistory g f t xs) = (LocalStar.countL xs) := by
    induction xs generalizing t with
    | nil => rfl
    | cons a xs ih => rw [ffDRPEmissionHistory,ff_drp_count_cons,ff_drp_count_cons,ih]

private theorem drp_dark_zero_pulses (g : FFLateralSite) (f : TreeN) (n : TreeN) :
    ffDRPMatchedPulses g f 𝟘 n = ffDRPRepeat 𝟘 n := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        rw [ffDRPMatchedPulses,ffDRPRepeat,show ffDRPLoadMouth g f 𝟘 (s n) = -((𝟘 * pw (c g f) n) * d g f) from rfl,zero_mul,zero_mul,neg_zero,ih]

theorem ff_drp_dark_beyond_feed_trivial (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hc : c g f ≠ 𝟘) (hd : d g f ≠ 𝟘)
    (xs : List R) (t : R) (bs : List R)
    (h : ffDRPActualReadHistory p g f (s (LocalStar.countL xs)) (ffDRPFoldState p g f t bs xs) =
        ffDRPRepeat 𝟘 (s (LocalStar.countL xs))) :
    t = 𝟘 ∧ xs = ffDRPRepeat 𝟘 (LocalStar.countL xs) := by
    rw [ff_drp_actual_dark_trace p g f hf,ff_drp_repeat_append] at h
    obtain ⟨hl,he⟩ := ff_drp_append_split _ _ _ _ h ((drp_dark_history_length g f xs t).trans (ff_drp_repeat_count (𝟘 : R) (LocalStar.countL xs)).symm)
    have h' : ffDRPFoldMemory g f xs t * d g f = 𝟘 := (List.cons.inj he).1
    rw [mul_comm] at h'
    have hfinal := TreeR.eq_zero_of_mul_eq_zero_of_ne hd h'
    have hmem := ff_drp_dark_prefix_memory p g f hf xs t hl
    have hu := ff_drp_dark_prefix_unique p g f hf hc xs t hl
    rw [hfinal,zero_mul] at hmem
    rw [hfinal,drp_dark_zero_pulses] at hu
    exact ⟨hmem.symm,hu⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem ff_drp_dark_binary_ternary_trivial (p : N) (g : FFLateralSite)
    (hg : g.arity = o) (xs : List R) (t : R) (bs : List R)
    (h : ffDRPActualReadHistory p g TreeN.one (s (LocalStar.countL xs))
        (ffDRPFoldState p g TreeN.one t bs xs) = ffDRPRepeat 𝟘 (s (LocalStar.countL xs))) :
    t = 𝟘 ∧ xs = ffDRPRepeat 𝟘 (LocalStar.countL xs) := by
    have hf : TreeN.PathLE g.arity TreeN.one := hg ▸ TreeN.zero_le _
    have hcoeff := ff_drp_binary_ternary_coeffs g hg
    have hc : c g TreeN.one ≠ 𝟘 := by
        rw [hcoeff.1]
        intro he
        exact (of_decide_eq_false (inst := decEqK ffDRPCQ 𝟘) rfl) (TreeR.ofQ_injective he)
    have hd : d g TreeN.one ≠ 𝟘 := by
        unfold ffDRPPortTransfer
        rw [hcoeff.2]
        intro he
        exact (of_decide_eq_false (inst := decEqK ffDRPDQ 𝟘) rfl) (TreeR.ofQ_injective he)
    exact ff_drp_dark_beyond_feed_trivial p g TreeN.one hf hc hd xs t bs h

local notation "P" => omegaHaarCompletion_reminimize

theorem ff_drp_dark_register_pair_exact (p : N) (g : FFLateralSite) (a b : R) (j : TreeN) :
    (E p (P p (ffDRPRegisterCut g false) (ffDRPStored p g a b j)) = 𝟘 ∧
        E p (P p (ffDRPRegisterCut g true) (ffDRPStored p g a b j)) = 𝟘) ↔
        (a = 𝟘 ∧ b = 𝟘) := by
    obtain ⟨h₁,h₂⟩ := ff_drp_protected_fixed_energy p g a b j
    rw [h₁,h₂]
    have h1 : (𝟘 : R) < 𝟙 := TreeR.zero_lt_one
    have h2 := TreeR.add_lt_add_right (𝟙 : R) h1
    rw [zero_add] at h2
    have hp : (𝟘 : R) < 𝟙 + 𝟙 := TreeR.lt_trans h1 h2
    have hn : (𝟙+𝟙 : R) ≠ 𝟘 := by
        intro he
        rw [he] at hp
        exact TreeR.not_lt_of_le (TreeR.le_refl _) hp
    have hsq (z : R) (he : z*z*(𝟙+𝟙) = 𝟘) : z = 𝟘 := by
        rw [mul_comm] at he
        have h' := TreeR.eq_zero_of_mul_eq_zero_of_ne hn he
        exact TreeR.eq_of_not_not_eq (fun hz => hz (TreeR.eq_zero_of_mul_eq_zero_of_ne hz h'))
    constructor
    · intro he
      exact ⟨hsq a he.1,hsq b he.2⟩
    · intro he
      rw [he.1,he.2,zero_mul,zero_mul]
      exact ⟨rfl,rfl⟩

#print axioms LocalStar.Rootless.ff_drp_dark_beyond_feed_trivial
#print axioms LocalStar.Rootless.ff_drp_dark_binary_ternary_trivial
#print axioms LocalStar.Rootless.ff_drp_dark_register_pair_exact


theorem ff_drp_dark_writer_joint_iff (p : N) (g : FFLateralSite) (hg : g.arity = o) (a b : R) :
    let y := ffDRPWriteRegisters p g (ffDRPBank p g o [a+b,a + -b])
    (E p (P p (ffDRPRegisterCut g false) y) = 𝟘 ∧ E p (P p (ffDRPRegisterCut g true) y) = 𝟘) ↔
        (a = 𝟘 ∧ b = 𝟘) := by
    dsimp only
    rw [ff_drp_exact_register_write p g hg]
    exact ff_drp_dark_register_pair_exact p g a b o

#print axioms LocalStar.Rootless.ff_drp_dark_writer_joint_iff


theorem ff_drp_dark_prefix_iff_matched (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hc : c g f ≠ 𝟘) (xs : List R) (t : R) :
    ffDRPEmissionHistory g f t xs = ffDRPRepeat 𝟘 (LocalStar.countL xs) ↔
        ∃ b : R, t = b*pw (c g f) (LocalStar.countL xs) ∧ xs = ffDRPMatchedPulses g f b (LocalStar.countL xs) := by
    constructor
    · intro hz
      exact ⟨ffDRPFoldMemory g f xs t,(ff_drp_dark_prefix_memory p g f hf xs t hz).symm,
          ff_drp_dark_prefix_unique p g f hf hc xs t hz⟩
    · rintro ⟨b,ht,hx⟩
      let n := (LocalStar.countL xs)
      change t = b*pw (c g f) n at ht
      change xs = ffDRPMatchedPulses g f b n at hx
      change ffDRPEmissionHistory g f t xs = ffDRPRepeat 𝟘 n
      rw [ht,hx]
      exact ff_drp_dark_matched_history p g f hf b n

#print axioms LocalStar.Rootless.ff_drp_dark_prefix_iff_matched

end LocalStar.Rootless
