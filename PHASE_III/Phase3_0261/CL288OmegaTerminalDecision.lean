import Phase3_0261.CL288JointStep
import Phase3_0261.CL288TerminalTail
import Phase3_0261.CL288NativeEventWindow

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFEventWindow
open LocalStar.SComplex CNNA.JointStep CNNA.TerminalTail
namespace CNNA.OmegaTerminalDecision

local notation "F" => TreeR QStar
local notation "U" => r173RotationOne
local notation "R" => nativeOutletSurvival

def reserve (b n : TreeN) : F :=
    cl104Pow (R b) n

def leftRead (b n : TreeN) : F :=
    book plus b (siblingPhase b) (prepare U) n

def rightRead (b n : TreeN) : F :=
    book minus b (siblingPhase b) (prepare U) n

theorem read_model (b n : TreeN) :
        leftRead b n = left b n ∧ rightRead b n = right b n :=
    sampling b (siblingPhase b) (siblingPhase_unit b) (prepare U)
        (quiet_prepare U) r173Rotation_one_unit n

theorem reserve_nonnegative (b n : TreeN) : 𝟘 ≤ reserve b n := by
    apply TreeR.le_of_lt
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons d n ih =>
        cases d
        change 𝟘 < R b * reserve b n
        exact TreeR.mul_pos (native_outlet_survival_interval b).1 ih

theorem read_budget (b n : TreeN) :
        leftRead b n + rightRead b n + reserve b n = 𝟙 := by
    rw [(read_model b n).1, (read_model b n).2]
    exact (outlet_register_prefix (R b) U (siblingPhase b) n).2.2

theorem half_majority {l r t : F} (hb : l+r+t = 𝟙) :
        c109Half < l ↔ r+t < l := by
    have he : l+(r+t) = c109Half+c109Half := by
        rw [← add_assoc,hb,c109_half_double]
    constructor
    · intro h
      have hh := TreeR.add_lt_add_right c109Half h
      rw [← he, add_comm l c109Half] at hh
      have hh' := TreeR.add_lt_add_right (-l) hh
      rw [add_comm l (r+t),add_assoc,add_neg_cancel,add_zero,
          add_assoc,add_neg_cancel,add_zero] at hh'
      exact TreeR.lt_trans hh' h
    · intro h
      have hh := TreeR.add_lt_add_right l h
      rw [add_comm (r+t) l,he] at hh
      have hm := TreeR.mul_lt_mul_of_pos_left c109_half_pos hh
      rw [c109_half_double,mul_one] at hm
      have hl : c109Half*(l+l) = l := by
        rw [mul_comm,right_distrib,← left_distrib,c109_half_double,mul_one]
      rwa [hl] at hm

theorem refined_majority (N : TreeN → TreeN) (hn : LongWindow N) :
        ∃ B, ∀ b, TreeN.PathLE B b →
          Locked (leftRead b (N b)) (rightRead b (N b)) (reserve b (N b)) ∧
          (∀ i j : F, 𝟘 ≤ i → 𝟘 ≤ j → i+j = reserve b (N b) →
            rightRead b (N b)+j < leftRead b (N b)+i) := by
    obtain ⟨B,hB⟩ := two_margins N hn
    refine ⟨B,fun b hb => ?_⟩
    have h := (hB b hb).1
    rw [← (read_model b (N b)).1] at h
    have ht := (half_majority (read_budget b (N b))).1 h
    refine ⟨Or.inl ht,?_⟩
    intro i j hi hj he
    have hjs := TreeR.add_le_add_right j hi
    rw [zero_add,he] at hjs
    have hli := TreeR.add_le_add_left (leftRead b (N b)) hi
    rw [add_zero] at hli
    exact TreeR.lt_of_lt_of_le
      (TreeR.lt_of_le_of_lt (TreeR.add_le_add_left (rightRead b (N b)) hjs) ht) hli

theorem coordinate_gap (v : F) :
        (𝟙+v)*c109Half + -((𝟙+ -v)*c109Half) = v := by
    rw [← neg_mul,← right_distrib,neg_add,neg_neg,add_add_add_comm,
        add_neg_cancel,zero_add,right_distrib,← left_distrib,c109_half_double,mul_one]

theorem terminal_gap_positive : (𝟘 : F) < limitMoment.2 := by
    change 𝟘 < ofQ (twoQ*fifthQ)
    rw [← ofQ_zero]
    apply ofQ_lt_ofQ
    unfold twoQ
    have h := TOField.add_lt_add_right (𝟙 : QStar) TOField.zero_lt_one
    rw [zero_add] at h
    exact TOField.mul_pos (TOField.lt_trans TOField.zero_lt_one h) (TOField.inv_pos five_pos)

theorem terminal_pair (N : TreeN → TreeN) (hn : LongWindow N) :
        ConvergesTo (fun b => leftRead b (N b)) ((𝟙+limitMoment.2)*c109Half) ∧
        ConvergesTo (fun b => rightRead b (N b)) ((𝟙+ -limitMoment.2)*c109Half) := by
    have hl := diagonal_register_limit siblingPhase N siblingPhase_unit actual_denominator hn
    have he : (fun b => leftRead b (N b)) = (fun b => leftSum b U (siblingPhase b) (N b)) :=
      funext (fun b => (read_model b (N b)).1)
    have hr : (fun b => rightRead b (N b)) = (fun b => rightSum b U (siblingPhase b) (N b)) :=
      funext (fun b => (read_model b (N b)).2)
    rw [he,hr]
    exact hl

theorem derived_terminal_gap (N : TreeN → TreeN) (hn : LongWindow N) :
        ConvergesTo (fun b => leftRead b (N b) + -rightRead b (N b)) limitMoment.2 ∧
        (𝟘 : F) < limitMoment.2 := by
    obtain ⟨hl,hr⟩ := terminal_pair N hn
    have h := TreeR.converges_add hl (TreeR.converges_neg hr)
    rw [coordinate_gap] at h
    exact ⟨h,terminal_gap_positive⟩

theorem cubic_terminal_decision :
        ∃ B, ∀ b, TreeN.PathLE B b →
          ∀ i j : F, 𝟘 ≤ i → 𝟘 ≤ j → i+j = reserve b (cubicWindow b) →
            rightRead b (cubicWindow b)+j < leftRead b (cubicWindow b)+i := by
    obtain ⟨B,hB⟩ := refined_majority cubicWindow cubic_long_window
    exact ⟨B,fun b hb => (hB b hb).2⟩

theorem unit_power (n : TreeN) : r240Powers U n = U := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change r240Powers U (TreeN.succ n) = U
        rw [r240_power_succ,ih,r173Rotation_mul_one]

theorem balanced_actual (b n : TreeN) :
        book plus b U (prepare U) n = book minus b U (prepare U) n := by
    obtain ⟨hl,hr⟩ := sampling b U r173Rotation_one_unit (prepare U)
      (quiet_prepare U) r173Rotation_one_unit n
    rw [hl,hr]
    apply sumRL_congr
    intro k _
    rw [outletPhase,unit_power,r173Rotation_mul_one]
    unfold responseWeight complementaryWeight csq
    have hu : (prepare U).x = U := rfl
    rw [hu,r173Rotation_mul_one]
    change _ * ((𝟙 + (𝟘 : F))*c109Half) = _ * ((𝟙 + -(𝟘 : F))*c109Half)
    rw [neg_zero]

theorem nonzero_balanced_no_lock (b n : TreeN) :
        𝟘 < book plus b U (prepare U) (TreeN.succ n) ∧
        ¬ Locked (book plus b U (prepare U) (TreeN.succ n))
          (book minus b U (prepare U) (TreeN.succ n)) (reserve b (TreeN.succ n)) := by
    obtain ⟨ha,hb,_⟩ := persistent_two b U r173Rotation_one_unit n
    exact ⟨TreeR.lt_of_lt_of_le ha hb,
      swap_fixed_no_lock _ _ _ (balanced_actual b (TreeN.succ n))
        (reserve_nonnegative b (TreeN.succ n))⟩

theorem eventual_positive {f : TreeN → F} {g : F}
        (hg : 𝟘 < g) (hc : ConvergesTo f g) :
        ∃ B, ∀ n, TreeN.PathLE B n → 𝟘 < f n := by
    obtain ⟨q,hq,hqg⟩ := TreeR.exists_rat_between hg
    have hq' : (𝟘 : QStar) < q := by
        rw [← ofQ_zero] at hq
        exact lt_of_ofQ_lt hq
    obtain ⟨k,hk⟩ := TOField.exists_eps_lt hq'
    obtain ⟨B,hB⟩ := hc k
    refine ⟨B,fun n hn => ?_⟩
    have h := TreeR.lt_of_lt_of_le
      (TreeR.lt_trans (ofQ_lt_ofQ hk) hqg) (hB n hn).2
    have hh := TreeR.add_lt_add_right (-ofQ (eps k)) h
    rwa [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at hh

theorem eventual_lock_from_terminal_gap (l r t : TreeN → F) (g : F) (hg : 𝟘 < g)
        (hd : ConvergesTo (fun n => l n + -r n) g) (ht : ConvergesTo t 𝟘) :
        ∃ B, ∀ n, TreeN.PathLE B n → r n+t n < l n := by
    have hc := TreeR.converges_add hd (TreeR.converges_neg ht)
    rw [neg_zero,add_zero] at hc
    obtain ⟨B,hB⟩ := eventual_positive hg hc
    refine ⟨B,fun n hn => ?_⟩
    have h := hB n hn
    change 𝟘 < (l n + -r n) + -t n at h
    rw [add_assoc,← neg_add] at h
    have h' := TreeR.add_lt_add_right (r n+t n) h
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h'

end CNNA.OmegaTerminalDecision
