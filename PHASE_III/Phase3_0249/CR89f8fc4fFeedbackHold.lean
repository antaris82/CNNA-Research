import Phase3_0249.CR89f8fc4fFeedbackRun

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.Feedback
open Energy ContrastBank AutonomousWrites MemoryTrain

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "C" => ffDRPRegisterCut
local notation "F" => ffDRPRecordCoordinates
local notation "two" => ((𝟙 : R)+𝟙)
local notation "blank" => ((𝟘,𝟘) : Pair)

def saved (b : Bool) : TreeN → List Row
    | [] => [diverted (pulse (!b)),free (pulse b)]
    | _ :: n => diverted blank :: saved b n

theorem saved_load (b : Bool) (n : TreeN) : loadValue (saved b n) = 𝟙 := by
    induction n with
    | nil =>
        rw [saved, weight_diverted,weight_free]
        cases b <;> simp only [pulse,power,one_mul,zero_mul,zero_add,add_zero]
    | cons c n ih => rw [saved,weight_diverted,ih]

theorem saved_energy (b c : Bool) (n : TreeN) : total c (saved b n) = two := by
    induction n with
    | nil =>
        cases b <;> cases c <;> simp only [saved,diverted,free,pulse,Bool.not_false,Bool.not_true,
            total,charge,channel,ite_true,Bool.false_eq_true,ite_false,one_mul,zero_mul,zero_add,add_zero]
    | cons d n ih =>
        rw [saved,total,ih]
        cases c <;> simp only [charge,diverted,channel,ite_true,Bool.false_eq_true,ite_false,
            zero_mul,zero_add]

theorem saved_read (b : Bool) (n : TreeN) :
    profile ((saved b n).map Prod.fst) b (s n) = 𝟙 ∧
    ∀ c i, (c ≠ b ∨ i ≠ s n) → profile ((saved b n).map Prod.fst) c i = 𝟘 := by
    induction n with
    | nil =>
        constructor
        · cases b <;> rfl
        · intro c i e
          cases i with
          | nil => cases c <;> rfl
          | cons d i =>
              cases d
              cases i with
              | nil =>
                  have ne := e.resolve_right (fun k => k rfl)
                  cases b <;> cases c <;> first | rfl | exact False.elim (ne rfl)
              | cons _ _ => rfl
    | cons d n ih =>
        cases d
        refine ⟨ih.1,?_⟩
        intro c i e
        cases i with
        | nil => cases c <;> rfl
        | cons d i =>
            cases d
            exact ih.2 c i (e.imp_right (fun h eq => h (congrArg TreeN.succ eq)))

variable (p : N) (g : FFLateralSite) (f : TreeN)

theorem prepend_run (n : TreeN) (x y z : H p) (e : Run p g f n x y) (t : Step p g f y z) :
    Run p g f (s n) x z := by
    induction n generalizing x with
    | nil => exact ⟨z,Eq.mpr (congrArg (fun w => Step p g f w z) e) t,rfl⟩
    | cons d n ih =>
        obtain ⟨w,u,v⟩ := e
        exact ⟨w,u,ih w v⟩

theorem holds (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (b : Bool) (n : TreeN) :
    let x := start p g f [pulse b,pulse (!b)]
    let y := state p g f [] (saved b n)
    Run p g f (s (s n)) x y ∧
    E p x = two+two ∧ E p y = two+two ∧
    (∀ c, E p (P p (C g c) y) = two) ∧
    F p g y b (s n) = 𝟙 ∧ (∀ c i, (c ≠ b ∨ i ≠ s n) → F p g y c i = 𝟘) := by
    dsimp only
    have ep : power (pulse b) = 𝟙 := by
        cases b <;> simp only [power,pulse,one_mul,zero_mul,add_zero,zero_add]
    obtain ⟨r,e,_⟩ := calibrated_run p g f h hf (pulse b) ep [pulse (!b)] []
    have en (m : TreeN) : E p (state p g f [] (saved b m)) = two+two := by
        rw [state_energy p g f h hf,saved_energy,saved_energy,cost,zero_add]
    refine ⟨?_,e.trans (en o),en n,?_,?_,?_⟩
    · induction n with
      | nil => exact r
      | cons d n ih =>
          cases d
          have law : ChargeTurn.Law (loadValue (saved b n)) 𝟘 𝟙 := by
              rw [saved_load]
              exact ChargeTurn.full
          have step := route_step p g f h hf blank [] (saved b n) law
          have hz : start p g f [blank] = start p g f [] := by
              rw [start_empty]
              apply omegaHaarNamedEnergyCompletion_pinned_injective p
              rw [omegaHaarCompletion_zero_pinned]
              apply (omegaHaarCompletion_energy_zero_iff p _).mp
              have hv : E p (start p g f [blank]) = cost [blank] := ledger p g f h hf [blank] o
              rw [hv,cost,cost,zero_mul,zero_mul,zero_add,zero_add]
          rw [route_full,show state p g f [blank] (saved b n) = state p g f [] (saved b n) from
              congrArg (fun w => omegaHaarCompletion_add p w (train p g o (saved b n))) hz] at step
          exact prepend_run p g f _ _ _ _ ih step
    · intro c
      rw [state_cut p g f h,cut_energy,saved_energy]
    · rw [state_read p g f h]
      exact (saved_read b n).1
    · intro c i k
      rw [state_read p g f h]
      exact (saved_read b n).2 c i k

theorem opponent_mode (b : Bool) (n j : TreeN) :
    P p (C g (!b)) (train p g j (saved b n)) =
    ffDRPRegisterContrast p g (!b) (PacketAge.slot (j+n)) := by
    induction n generalizing j with
    | nil =>
        change _ = ffDRPRegisterContrast p g (!b) (PacketAge.slot (j+o))
        rw [TreeN.add_zero,saved,train,train,train,omegaHaarCompletion_add_zero,
            omegaHaarCompletion_reminimize_add,row_cut,row_cut]
        cases b <;> simp only [lane,Bool.not_false,Bool.not_true,channel,diverted,free,pulse,
            ite_true,Bool.false_eq_true,ite_false,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    | cons d n ih =>
        cases d
        rw [saved,train,omegaHaarCompletion_reminimize_add,row_cut,ih,TreeN.succ_add]
        change _ = ffDRPRegisterContrast p g (!b) (PacketAge.slot (j+s n))
        rw [TreeN.add_succ]
        cases b <;> simp only [lane,Bool.not_false,Bool.not_true,channel,diverted,ite_true,
            Bool.false_eq_true,ite_false,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem opponent_visible (h : g.arity = o) (b : Bool) (n : TreeN) :
    let y := state p g f [] (saved b n)
    let probe := ffDRPRegisterContrast p g (!b) (PacketAge.slot n)
    omegaHaarCompletion_pair p probe (P p (C g (!b)) y) = two := by
    dsimp only
    rw [state_cut p g f h,opponent_mode,TreeN.zero_add,ff_drp_register_contrast_norm]

theorem reopens (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (b : Bool) :
    let x := start p g f [(𝟙,𝟙),pulse b]
    ∃ y, Run p g f (s (s o)) x y ∧
        F p g y false (s o) = 𝟙 ∧ F p g y true (s o) = 𝟙 ∧ F p g y b o ≠ 𝟘 ∧
        (𝟙+(two+two)) * F p g y b o = -(two+𝟙) ∧ E p x = E p y := by
    have e := route_step p g f h hf (𝟙,𝟙) [pulse b] [] ChargeTurn.idle
    rw [route_zero] at e
    have en := (exact_step p g f h hf _ _ _ _ e).1
    have ez : state p g f [(𝟙,𝟙),pulse b] [] = start p g f [(𝟙,𝟙),pulse b] := by
        rw [state,train,omegaHaarCompletion_add_zero]
    rw [ez] at e en
    obtain ⟨a,d,q⟩ := ChargeTurn.exists_turn two
    have load : loadValue [free (𝟙,𝟙)] = two := by rw [weight_free,power,one_mul]
    have k := route_step p g f h hf (pulse b) [] [free (𝟙,𝟙)] (load.symm ▸ q :
        ChargeTurn.Law (loadValue [free (𝟙,𝟙)]) a d)
    have ek := (exact_step p g f h hf _ _ _ _ k).1
    have hr : F p g (state p g f [] [route (pulse b) a d,free (𝟙,𝟙)]) b o = a := by
        rw [state_read p g f h]
        cases b <;> exact mul_one a
    refine ⟨_,⟨_,e,_,k,rfl⟩,?_,?_,?_,?_,en.symm.trans ek.symm⟩
    · rw [state_read p g f h]; rfl
    · rw [state_read p g f h]; rfl
    · rw [hr]; exact (ChargeTurn.overdriven q).2.2
    · rw [hr]; exact (ChargeTurn.overdriven q).1

end LocalStar.Rootless.Feedback
