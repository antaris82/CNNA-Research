import Phase3_0269.OmegaTransfer
import Phase3_0269.SixArmInput
import Phase3_0269.SixArmReadout
import Phase3_0269.OmegaConsequences

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.JointStep

namespace CNNA.SixArmBudget
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion

def inputPrefix (a : Stream) : TreeN → F
    | [] => 𝟘
    | _::n => D (a n) + inputPrefix a n

theorem norm_nonneg (z : C) : 𝟘 ≤ D z :=
    c109_add_nonneg (c109_mul_self_nonneg z.1) (c109_mul_self_nonneg z.2)

theorem plus_nonneg (z : C) : 𝟘 ≤ plus z :=
    c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)

theorem minus_nonneg (z : C) : 𝟘 ≤ minus z :=
    c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)

theorem input_nonneg (a : Stream) (n : TreeN) : 𝟘 ≤ inputPrefix a n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons d n ih =>
        cases d
        exact c109_add_nonneg (norm_nonneg (a n)) ih

theorem inlet_clock (b : TreeN) (u : C) (w : State) (n j : TreeN) :
        (run b u w n).inlet j = w.inlet (n+j) := by
    induction n generalizing j with
    | nil =>
        change w.inlet j = w.inlet (o+j)
        rw [TreeN.zero_add]
    | cons d n ih =>
        cases d
        change (step b u (run b u w n)).inlet j = w.inlet (s n+j)
        rw [approaching,ih,TreeN.add_succ,TreeN.succ_add]

theorem book_succ (f : C → F) (b : TreeN) (u : C) (w : State) (n : TreeN) :
        book f b u w (s n) = f (pulse b u w n)+book f b u w n := rfl

theorem prefix_balance (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) (n : TreeN) :
        D (run b u w n).x + (book plus b u w n + book minus b u w n) =
        D w.x + inputPrefix w.inlet n := by
    induction n with
    | nil =>
        change D w.x + (𝟘+𝟘) = D w.x + 𝟘
        rw [add_zero]
    | cons d n ih =>
        cases d
        have h := one_tick_balance b u hu (run b u w n)
        rw [inlet_clock,TreeN.add_zero] at h
        change D (run b u w (s n)).x + D (pulse b u w n) = _ at h
        change D (run b u w (s n)).x + (book plus b u w (s n) + book minus b u w (s n)) =
            D w.x + (D (w.inlet n) + inputPrefix w.inlet n)
        rw [book_succ,book_succ,add_add_add_comm,split,← add_assoc,h]
        rw [add_assoc,add_comm (D (w.inlet n)) _,← add_assoc,ih,add_assoc]
        rw [add_comm (inputPrefix w.inlet n)]

theorem run_concat (b : TreeN) (u : C) (w : State) (n k : TreeN) :
        run b u w (n+k) = run b u (run b u w n) k := by
    induction k with
    | nil =>
        change run b u w (n+o) = run b u w n
        rw [TreeN.add_zero]
    | cons d k ih =>
        cases d
        change run b u w (n+s k) = run b u (run b u w n) (s k)
        rw [TreeN.add_succ]
        change step b u (run b u w (n+k)) = step b u (run b u (run b u w n) k)
        rw [ih]

theorem pulse_concat (b : TreeN) (u : C) (w : State) (n k : TreeN) :
        pulse b u w (n+k) = pulse b u (run b u w n) k := by
    rw [pulse,pulse,← TreeN.add_succ,run_concat]

theorem book_concat (f : C → F) (b : TreeN) (u : C) (w : State) (n k : TreeN) :
        book f b u w (n+k) = book f b u (run b u w n) k + book f b u w n := by
    induction k with
    | nil =>
        change book f b u w (n+o) = 𝟘 + book f b u w n
        rw [TreeN.add_zero]
        rw [zero_add]
    | cons d k ih =>
        cases d
        change book f b u w (n+s k) = book f b u (run b u w n) (s k) + book f b u w n
        rw [TreeN.add_succ,book_succ,book_succ,pulse_concat,ih,add_assoc]

theorem prefix_bound (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) (n : TreeN) :
        book plus b u w n + book minus b u w n ≤ D w.x + inputPrefix w.inlet n := by
    rw [← prefix_balance b u hu w n]
    have h := TreeR.add_le_add_right (book plus b u w n + book minus b u w n) (norm_nonneg (run b u w n).x)
    rw [zero_add] at h
    exact h

theorem book_nonneg (f : C → F) (hf : ∀ z, 𝟘 ≤ f z)
        (b : TreeN) (u : C) (w : State) (n : TreeN) : 𝟘 ≤ book f b u w n := by
    rw [← final_read]
    exact tally_nonneg f hf _ _

theorem prefix_plus_bound (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) (n : TreeN) :
        book plus b u w n ≤ D w.x + inputPrefix w.inlet n := by
    have h := TreeR.add_le_add_left (book plus b u w n) (book_nonneg minus minus_nonneg b u w n)
    rw [add_zero] at h
    exact TreeR.le_trans h (prefix_bound b u hu w n)

theorem prefix_minus_bound (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) (n : TreeN) :
        book minus b u w n ≤ D w.x + inputPrefix w.inlet n := by
    have h := TreeR.add_le_add_right (book minus b u w n) (book_nonneg plus plus_nonneg b u w n)
    rw [zero_add] at h
    exact TreeR.le_trans h (prefix_bound b u hu w n)

theorem left_survives (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State)
        (n k : TreeN) (budget : F) (hb : inputPrefix (run b u w n).inlet k ≤ budget)
        (hm : book minus b u w n + (D (run b u w n).x + budget) < book plus b u w n) :
        book minus b u w (n+k) < book plus b u w (n+k) := by
    rw [book_concat,book_concat]
    have h₁ := TreeR.le_trans (prefix_minus_bound b u hu (run b u w n) k)
        (TreeR.add_le_add_left (D (run b u w n).x) hb)
    have h₂ := TreeR.add_le_add_right (book minus b u w n) h₁
    rw [add_comm (D (run b u w n).x + budget) (book minus b u w n)] at h₂
    have h₃ := TreeR.add_le_add_right (book plus b u w n)
        (book_nonneg plus plus_nonneg b u (run b u w n) k)
    rw [zero_add] at h₃
    exact TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt h₂ hm) h₃

theorem right_survives (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State)
        (n k : TreeN) (budget : F) (hb : inputPrefix (run b u w n).inlet k ≤ budget)
        (hm : book plus b u w n + (D (run b u w n).x + budget) < book minus b u w n) :
        book plus b u w (n+k) < book minus b u w (n+k) := by
    rw [book_concat,book_concat]
    have h₁ := TreeR.le_trans (prefix_plus_bound b u hu (run b u w n) k)
        (TreeR.add_le_add_left (D (run b u w n).x) hb)
    have h₂ := TreeR.add_le_add_right (book plus b u w n) h₁
    rw [add_comm (D (run b u w n).x + budget) (book plus b u w n)] at h₂
    have h₃ := TreeR.add_le_add_right (book minus b u w n)
        (book_nonneg minus minus_nonneg b u (run b u w n) k)
    rw [zero_add] at h₃
    exact TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt h₂ hm) h₃

theorem omega_prefix_balance (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (x : V p) (n : TreeN) :
        D (SixArm.bank p c (SixArm.path p c b u x n)) +
            (SixArm.score p c b u plus x n + SixArm.score p c b u minus x n) =
        D (SixArm.bank p c x) + inputPrefix (SixArm.inlet p c x) n := by
    rw [SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu]
    change D (SixArm.read p c (SixArm.path p c b u x n)).x + _ = _
    rw [SixArm.read_path p c b u hu]
    exact prefix_balance b u hu (SixArm.read p c x) n

theorem omega_left_survives (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (x : V p) (n k : TreeN) (budget : F)
        (hb : inputPrefix (SixArm.inlet p c (SixArm.path p c b u x n)) k ≤ budget)
        (hm : SixArm.score p c b u minus x n +
            (D (SixArm.bank p c (SixArm.path p c b u x n)) + budget) <
            SixArm.score p c b u plus x n) :
        SixArm.score p c b u minus x (n+k) < SixArm.score p c b u plus x (n+k) := by
    rw [SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu]
    rw [SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu] at hm
    change inputPrefix (SixArm.read p c (SixArm.path p c b u x n)).inlet k ≤ budget at hb
    change book minus b u (SixArm.read p c x) n +
        (D (SixArm.read p c (SixArm.path p c b u x n)).x + budget) <
        book plus b u (SixArm.read p c x) n at hm
    rw [SixArm.read_path p c b u hu] at hb hm
    exact left_survives b u hu (SixArm.read p c x) n k budget hb hm

theorem omega_right_survives (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (x : V p) (n k : TreeN) (budget : F)
        (hb : inputPrefix (SixArm.inlet p c (SixArm.path p c b u x n)) k ≤ budget)
        (hm : SixArm.score p c b u plus x n +
            (D (SixArm.bank p c (SixArm.path p c b u x n)) + budget) <
            SixArm.score p c b u minus x n) :
        SixArm.score p c b u plus x (n+k) < SixArm.score p c b u minus x (n+k) := by
    rw [SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu]
    rw [SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu] at hm
    change inputPrefix (SixArm.read p c (SixArm.path p c b u x n)).inlet k ≤ budget at hb
    change book plus b u (SixArm.read p c x) n +
        (D (SixArm.read p c (SixArm.path p c b u x n)).x + budget) <
        book minus b u (SixArm.read p c x) n at hm
    rw [SixArm.read_path p c b u hu] at hb hm
    exact right_survives b u hu (SixArm.read p c x) n k budget hb hm


def prefixAssign (a : Stream) : TreeN → List (TreeN × C)
    | [] => []
    | _::n => (n,a n)::prefixAssign a n

theorem assigned_prefix_lt (a : Stream) (n i : TreeN) (hi : TreeN.PathLT i n) :
        SixArm.assigned (prefixAssign a n) i = a i := by
    induction n with
    | nil => exact False.elim (TreeN.not_lt_zero i hi)
    | cons d n ih =>
        cases d
        change (if i=n then a n else SixArm.assigned (prefixAssign a n) i) = a i
        have h := TreeN.le_of_lt_succ hi
        rcases TreeN.eq_or_lt_of_le h with e|e
        · rw [e,ite_eq_left rfl]
        · rw [ite_eq_right (TreeN.ne_of_lt e),ih e]

theorem assigned_prefix_ge (a : Stream) (n i : TreeN) (hi : TreeN.PathLE n i) :
        SixArm.assigned (prefixAssign a n) i = czero := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change (if i=n then a n else SixArm.assigned (prefixAssign a n) i) = czero
        have h : i ≠ n := fun e => TreeN.not_lt_of_le (e ▸ hi) (TreeN.lt_succ_self n)
        rw [ite_eq_right h,ih (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self n)) hi)]

def preparePrefix (p : N) (c : SixArm.Site) (x : C) (a : Stream) (n : TreeN) : V p :=
    SixArm.assign p c x (prefixAssign a n)

theorem omega_prefix_realization (p : N) (c : SixArm.Site) (x : C)
        (a : Stream) (n : TreeN) :
        SixArm.bank p c (preparePrefix p c x a n) = x ∧
        SixArm.tape p c (preparePrefix p c x a n) = (fun _ => czero) ∧
        (∀ i, TreeN.PathLT i n → SixArm.inlet p c (preparePrefix p c x a n) i = a i) ∧
        (∀ i, TreeN.PathLE n i → SixArm.inlet p c (preparePrefix p c x a n) i = czero) := by
    have e := SixArm.read_assign p c x (prefixAssign a n)
    refine ⟨congrArg JointStep.State.x e,congrArg JointStep.State.stored e,?_,?_⟩
    · intro i hi
      have ei := congrArg (fun w : JointStep.State => w.inlet i) e
      exact ei.trans (assigned_prefix_lt a n i hi)
    · intro i hi
      have ei := congrArg (fun w : JointStep.State => w.inlet i) e
      exact ei.trans (assigned_prefix_ge a n i hi)

theorem silent_book (b : TreeN) (u : C) (w : State)
        (hw : quiet w) (hx : w.x = czero) (f : C → F) (hf : f czero=𝟘) (n : TreeN) :
        book f b u w n = 𝟘 := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change book f b u w (s n) = _
        rw [book_succ,ih,emission b u w hw,hx,outletPhase,r173Rotation_mul_comm czero,cmul_zero,cmul_zero,hf,add_zero]

theorem silent_active (b : TreeN) (u : C) (w : State)
        (hw : quiet w) (hx : w.x = czero) (n : TreeN) : (run b u w n).x=czero := by
    rw [orbit b u w hw,hx,outletPhase,r173Rotation_mul_comm czero,cmul_zero,cmul_zero]

theorem exterior_terminal_silent (p : N) (c : SixArm.Site) (b : TreeN) (d : Bool) (k : TreeN) :
        SixArm.bank p c (SixArm.path p c b (rotor b) (SixArm.prepared_exterior p c b d)
            (s (s (s o))+k)) = czero ∧
        SixArm.score p c b (rotor b) plus (SixArm.prepared_exterior p c b d)
            (s (s (s o))+k) =
        SixArm.score p c b (rotor b) plus (SixArm.prepared_exterior p c b d) (s (s (s o))) ∧
        SixArm.score p c b (rotor b) minus (SixArm.prepared_exterior p c b d)
            (s (s (s o))+k) =
        SixArm.score p c b (rotor b) minus (SixArm.prepared_exterior p c b d) (s (s (s o))) := by
    let x := SixArm.prepared_exterior p c b d
    let t := s (s (s o))
    let w := SixArm.read p c x
    have e : run b (rotor b) w t =
            CNNA.ExteriorChoice.finish (CNNA.ExteriorChoice.first b d)
              (CNNA.ExteriorChoice.middle b d) (CNNA.ExteriorChoice.last d) := by
        rw [← SixArm.read_path p c b _ (rotor_unit b) x t]
        exact SixArm.three_steps p c b d
    have hq : quiet (run b (rotor b) w t) := by
        rw [e]
        intro i
        rfl
    have hz : (run b (rotor b) w t).x=czero := by rw [e]; rfl
    have h₁ : plus czero=𝟘 := by
        unfold plus czero
        rw [zero_add,zero_mul,zero_mul]
    have h₂ : minus czero=𝟘 := by
        unfold minus czero
        rw [neg_zero,zero_add,zero_mul,zero_mul]
    refine ⟨?_,?_,?_⟩
    · change (SixArm.read p c (SixArm.path p c b (rotor b) x (t+k))).x = _
      rw [SixArm.read_path p c b _ (rotor_unit b),run_concat]
      exact silent_active b (rotor b) _ hq hz k
    · change SixArm.score p c b (rotor b) plus x (t+k) = SixArm.score p c b (rotor b) plus x t
      rw [SixArm.score_eq p c b _ (rotor_unit b),SixArm.score_eq p c b _ (rotor_unit b),
          book_concat,silent_book b (rotor b) _ hq hz plus h₁ k,zero_add]
    · change SixArm.score p c b (rotor b) minus x (t+k) = SixArm.score p c b (rotor b) minus x t
      rw [SixArm.score_eq p c b _ (rotor_unit b),SixArm.score_eq p c b _ (rotor_unit b),
          book_concat,silent_book b (rotor b) _ hq hz minus h₂ k,zero_add]

theorem exterior_dark_forever (p : N) (c : SixArm.Site) (b k : TreeN) :
        SixArm.score p c b (rotor b) minus (SixArm.prepared_exterior p c b false)
            (s (s (s o))+k) = 𝟘 ∧
        SixArm.score p c b (rotor b) plus (SixArm.prepared_exterior p c b true)
            (s (s (s o))+k) = 𝟘 := by
    obtain ⟨h₁,h₂,_,_⟩ := SixArm.opposite p c b
    rw [(exterior_terminal_silent p c b false k).2.2,(exterior_terminal_silent p c b true k).2.1]
    exact ⟨h₁,h₂⟩


section Energy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add

theorem replace_energy (p : N) (c : SixArm.Site) (x : V p) (j : TreeN) (v : C) :
        B p (SixArm.replace p c x j v) (SixArm.replace p c x j v) + D (SixArm.inlet p c x j)
        = B p x x + D v := by
    let P := SixArm.arriving p c.g.first j
    let Q := SixArm.arriving p c.g.second j
    let a := B p P x
    let b := B p Q x
    have e : B p Q P=𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (SixArm.apart p c j j)
    rw [SixArm.incoming_coords]
    change B p (A p (r169Frame p P Q (v.1+ -a) (v.2+ -b)) x)
        (A p (r169Frame p P Q (v.1+ -a) (v.2+ -b)) x) + (a*a+b*b) =
        B p x x + (v.1*v.1+v.2*v.2)
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,
        r169Frame_pair p P Q 𝟙 𝟙 (SixArm.same_mode p c.g.first j) (SixArm.same_mode p c.g.second j) e,
        one_mul,one_mul,r169Frame_pair_left,r169Frame_pair_right,
        omegaHaarCompletion_pair_comm p x P,omegaHaarCompletion_pair_comm p x Q]
    let U := PE.var o
    let W := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let E := PE.var (s (s (s (s o))))
    let H := (U+ -X)*(U+ -X)+(W+ -Y)*(W+ -Y)
    let K := (U+ -X)*X+(W+ -Y)*Y
    exact polyCheck_sound (lookup [v.1,v.2,a,b,B p x x])
        (show polyCheck ((H+K)+(K+E)+(X*X+Y*Y)) (E+(U*U+W*W)) = true from by decide +kernel)

def erasePrefix (p : N) (c : SixArm.Site) (x : V p) : TreeN → V p
    | [] => x
    | _::n => SixArm.replace p c (erasePrefix p c x n) n czero

theorem erase_untouched (p : N) (c : SixArm.Site) (x : V p) (n i : TreeN)
        (hi : TreeN.PathLE n i) :
        SixArm.inlet p c (erasePrefix p c x n) i = SixArm.inlet p c x i := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change SixArm.inlet p c (SixArm.replace p c (erasePrefix p c x n) n czero) i = _
        have h : i ≠ n := fun e => TreeN.not_lt_of_le (e ▸ hi) (TreeN.lt_succ_self n)
        rw [SixArm.other_inlet p c _ h,ih (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self n)) hi)]

theorem erase_balance (p : N) (c : SixArm.Site) (x : V p) (n : TreeN) :
        B p (erasePrefix p c x n) (erasePrefix p c x n) +
            inputPrefix (SixArm.inlet p c x) n = B p x x := by
    induction n with
    | nil =>
        change B p x x + 𝟘 = _
        rw [add_zero]
    | cons d n ih =>
        cases d
        have h := replace_energy p c (erasePrefix p c x n) n czero
        rw [erase_untouched p c x n n (TreeN.le_refl n)] at h
        have hz : D czero = 𝟘 := by unfold r173RotationNorm czero; rw [zero_mul,zero_add]
        rw [hz,add_zero] at h
        change B p (SixArm.replace p c (erasePrefix p c x n) n czero)
            (SixArm.replace p c (erasePrefix p c x n) n czero) +
            (D (SixArm.inlet p c x n)+inputPrefix (SixArm.inlet p c x) n) = _
        rw [← add_assoc,h,ih]

theorem incoming_budget (p : N) (c : SixArm.Site) (x : V p) (n : TreeN) :
        inputPrefix (SixArm.inlet p c x) n ≤ B p x x := by
    rw [← erase_balance p c x n]
    have h := TreeR.add_le_add_right (inputPrefix (SixArm.inlet p c x) n)
        (omegaHaarCompletion_pair_nonneg p (erasePrefix p c x n))
    rw [zero_add] at h
    exact h

theorem prepare_energy (p : N) (c : SixArm.Site) (x : C) :
        B p (SixArm.prepare p c x) (SixArm.prepare p c x) = D x := by
    unfold SixArm.prepare
    obtain ⟨h₁,h₂,h₃⟩ := SixArm.frame p c
    rw [r169Frame_pair p _ _ 𝟙 𝟙 h₁ h₂ h₃,one_mul,one_mul]
    rfl

theorem prefix_prepare_energy (p : N) (c : SixArm.Site) (x : C) (a : Stream) (n : TreeN) :
        B p (preparePrefix p c x a n) (preparePrefix p c x a n) = D x + inputPrefix a n := by
    induction n with
    | nil =>
        change B p (SixArm.prepare p c x) (SixArm.prepare p c x) = D x + 𝟘
        rw [add_zero,prepare_energy]
    | cons d n ih =>
        cases d
        have h := replace_energy p c (preparePrefix p c x a n) n (a n)
        rw [(omega_prefix_realization p c x a n).2.2.2 n (TreeN.le_refl n)] at h
        have hz : D czero = 𝟘 := by unfold r173RotationNorm czero; rw [zero_mul,zero_add]
        rw [hz,add_zero,ih,add_assoc,add_comm (inputPrefix a n)] at h
        exact h

end Energy

theorem exterior_bright_forever (p : N) (c : SixArm.Site) (b k : TreeN) :
        𝟙+𝟙 ≤ SixArm.score p c b (rotor b) plus (SixArm.prepared_exterior p c b false)
            (s (s (s o))+k) ∧
        𝟙+𝟙 ≤ SixArm.score p c b (rotor b) minus (SixArm.prepared_exterior p c b true)
            (s (s (s o))+k) := by
    obtain ⟨_,_,h₁,h₂⟩ := SixArm.opposite p c b
    rw [(exterior_terminal_silent p c b false k).2.1,(exterior_terminal_silent p c b true k).2.2]
    constructor
    · change 𝟙+𝟙 ≤ plus (SixArm.tape p c (SixArm.output p c b false) o) +
        tally plus (s (s o)) (tailS (SixArm.tape p c (SixArm.output p c b false)))
      rw [h₁]
      have h := TreeR.add_le_add_left (𝟙+𝟙 : F) (tally_nonneg plus plus_nonneg (s (s o))
          (tailS (SixArm.tape p c (SixArm.output p c b false))))
      rw [add_zero] at h
      exact h
    · change 𝟙+𝟙 ≤ minus (SixArm.tape p c (SixArm.output p c b true) o) +
        tally minus (s (s o)) (tailS (SixArm.tape p c (SixArm.output p c b true)))
      rw [h₂]
      have h := TreeR.add_le_add_left (𝟙+𝟙 : F) (tally_nonneg minus minus_nonneg (s (s o))
          (tailS (SixArm.tape p c (SixArm.output p c b true))))
      rw [add_zero] at h
      exact h

end CNNA.SixArmBudget
