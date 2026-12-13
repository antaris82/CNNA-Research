import Phase3_0154.SharedRecordAutonomousDualInlet

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "Q" => ffAutoDualPrecursor
local notation "M" => ffAutoDualMark
local notation "T" => ffAutoDualRepeat
local notation "ss" => TreeN.succ

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem ff_aut_dual_precursor_gram (z : TreeZ) (a b : Bool) (n k : TreeN) :
    B (oZ z) (Q z a n) (Q z b k) = if (a,n) = (b,k) then 𝟙 else 𝟘 := by
    induction n generalizing k with
    | nil =>
        cases k with
        | nil =>
            by_cases h : a = b
            · subst b
              rw [ite_eq_left rfl]
              exact ff_aut_dual_precursor_unit z a _
            · rw [ite_eq_right (fun he => h (congrArg Prod.fst he))]
              exact ff_dual_mark_cross z a b h _ _
        | cons c k =>
            cases c
            rw [ite_eq_right (by intro h; cases congrArg Prod.snd h),
                omegaHaarCompletion_pair_comm]
            exact ff_aut_dual_precursor_dark z b a k TreeN.zero
    | cons c n ih =>
        cases c
        cases k with
        | nil =>
            rw [ite_eq_right (by intro h; cases congrArg Prod.snd h)]
            exact ff_aut_dual_precursor_dark z a b n TreeN.zero
        | cons c k =>
            cases c
            change B (oZ z) (ffAutoDualBack z (Q z a n)) (ffAutoDualBack z (Q z b k)) =
                if (a,ss n) = (b,ss k) then 𝟙 else 𝟘
            rw [ff_aut_dual_back_pair, ih]
            by_cases h : (a,n) = (b,k)
            · have he := congrArg (fun (p : Bool × TreeN) => (p.1,ss p.2)) h
              rw [ite_eq_left h,ite_eq_left he]
            · have he : (a,ss n) ≠ (b,ss k) := by
                  intro he
                  have h₁ := congrArg (fun (p : Bool × TreeN) => p.1) he
                  have h₂ := congrArg (fun (p : Bool × TreeN) => p.2) he
                  exact h (Prod.ext h₁ (List.cons.inj h₂).2)
              rw [ite_eq_right h,ite_eq_right he]

abbrev ffHistorySlot := Bool × TreeN

def ffHistoryState (z : TreeZ) (f : ffHistorySlot → TreeR QStar) :
    List ffHistorySlot → H (oZ z)
    | [] => Z (oZ z)
    | i :: l => J (oZ z) (S (oZ z) (f i) (Q z i.1 (ss i.2))) (ffHistoryState z f l)

def ffHistoryEnergy (f : ffHistorySlot → TreeR QStar) : List ffHistorySlot → TreeR QStar
    | [] => 𝟘
    | i :: l => f i * f i + ffHistoryEnergy f l

private theorem ff_hist_slot_gram (z : TreeZ) (i j : ffHistorySlot) :
    B (oZ z) (Q z i.1 (ss i.2)) (Q z j.1 (ss j.2)) = if i = j then 𝟙 else 𝟘 := by
    rw [ff_aut_dual_precursor_gram]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right h,ite_eq_right]
      intro he
      have h₁ := congrArg (fun (p : Bool × TreeN) => p.1) he
      have h₂ := congrArg (fun (p : Bool × TreeN) => p.2) he
      exact h (Prod.ext h₁ (List.cons.inj h₂).2)

theorem ff_hist_pair (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hl : l.Nodup) (i : ffHistorySlot) :
    B (oZ z) (Q z i.1 (ss i.2)) (ffHistoryState z f l) =
        if i ∈ l then f i else 𝟘 := by
    induction l with
    | nil => rw [ffHistoryState,omegaHaarCompletion_pair_zero_right,ite_eq_right List.not_mem_nil]
    | cons j l ih =>
        obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
        rw [ffHistoryState,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            ff_hist_slot_gram,ih hl]
        by_cases h : i = j
        · subst j
          rw [ite_eq_left rfl,ite_eq_right hj,ite_eq_left List.mem_cons_self,mul_one,add_zero]
        · rw [ite_eq_right h,mul_zero,zero_add]
          simp only [List.mem_cons,h,false_or]

theorem ff_hist_sample_adjoint (z : TreeZ) (b : Bool) (n : TreeN) (x : H (oZ z)) :
    B (oZ z) (Q z b n) x = B (oZ z) (M z b TreeN.zero) (T z n x) := by
    induction n generalizing x with
    | nil => rfl
    | cons c n ih =>
        cases c
        change B (oZ z) (ffAutoDualBack z (Q z b n)) x = _
        rw [ff_aut_dual_back_adj,ih]
        congr 1
        clear ih
        induction n with
        | nil => rfl
        | cons d n ih =>
            cases d
            exact congrArg (ffAutoDual z) ih

theorem ff_hist_observed (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hl : l.Nodup) (i : ffHistorySlot) :
    B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) (ffHistoryState z f l)) =
        if i ∈ l then f i else 𝟘 := by
    rw [← ff_hist_sample_adjoint]
    exact ff_hist_pair z f l hl i

theorem ff_hist_bank_dark (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (b : Bool) (n : TreeN) :
    B (oZ z) (ffHistoryState z f l) (M z b n) = 𝟘 := by
    induction l with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons j l ih =>
        rw [ffHistoryState,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            ff_aut_dual_precursor_dark,ih,mul_zero,add_zero]

theorem ff_hist_linear_pair (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (x : H (oZ z))
    (hx : ∀ i ∈ l, B (oZ z) (Q z i.1 (ss i.2)) x = f i) :
    B (oZ z) (ffHistoryState z f l) x = ffHistoryEnergy f l := by
    induction l with
    | nil => rw [ffHistoryState,ffHistoryEnergy,omegaHaarCompletion_pair_zero_left]
    | cons j l ih =>
        rw [ffHistoryState,ffHistoryEnergy,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_scale_left,hx j List.mem_cons_self,
            ih (fun i hi => hx i (List.mem_cons_of_mem j hi))]

theorem ff_hist_exact_energy (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hl : l.Nodup) :
    B (oZ z) (ffHistoryState z f l) (ffHistoryState z f l) = ffHistoryEnergy f l := by
    apply ff_hist_linear_pair
    intro i hi
    rw [ff_hist_pair z f l hl,ite_eq_left hi]

theorem ff_hist_residual_energy (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hl : l.Nodup) (x : H (oZ z))
    (hx : ∀ i ∈ l, B (oZ z) (Q z i.1 (ss i.2)) x = f i) :
    B (oZ z) (D (oZ z) x (ffHistoryState z f l)) (D (oZ z) x (ffHistoryState z f l)) =
        B (oZ z) x x + -(ffHistoryEnergy f l) := by
    let y := ffHistoryState z f l
    have hyx : B (oZ z) y x = ffHistoryEnergy f l := ff_hist_linear_pair z f l x hx
    have hyy : B (oZ z) y y = ffHistoryEnergy f l := ff_hist_exact_energy z f l hl
    change B (oZ z) (D (oZ z) x y) (D (oZ z) x y) = _
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm (oZ z) x y,
        hyx,hyy,add_neg_cancel,neg_zero,add_zero]

theorem ff_hist_minimum_energy (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hl : l.Nodup) (x : H (oZ z))
    (hx : ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i) :
    ffHistoryEnergy f l ≤ B (oZ z) x x := by
    let y := ffHistoryState z f l
    have hpos : 𝟘 ≤ B (oZ z) (D (oZ z) x y) (D (oZ z) x y) := by
        rw [omegaHaarCompletion_pair_self]
        exact omegaHaarCompletion_energy_nonneg (oZ z) _
    rw [ff_hist_residual_energy z f l hl x (fun i hi => (ff_hist_sample_adjoint z i.1 _ x).trans (hx i hi))] at hpos
    have h := TreeR.add_le_add_right (ffHistoryEnergy f l) hpos
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h

theorem ff_hist_unique_minimizer (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hl : l.Nodup) (x : H (oZ z))
    (hx : ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i)
    (he : B (oZ z) x x = ffHistoryEnergy f l) :
    x = ffHistoryState z f l := by
    have h := ff_hist_residual_energy z f l hl x
        (fun i hi => (ff_hist_sample_adjoint z i.1 _ x).trans (hx i hi))
    rw [he,add_neg_cancel,omegaHaarCompletion_pair_self] at h
    exact (omegaHaarCompletion_difference_zero_iff _ _ _).mp
        (omegaHaarNamedEnergyCompletion_pinned_injective (oZ z) (by
          rw [omegaHaarCompletion_zero_pinned]
          exact (omegaHaarCompletion_energy_zero_iff _ _).mp h))

theorem ff_hist_cut_dark_cost (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hl : l.Nodup) (x : H (oZ z)) (a : OmegaHaarAnchorIndex)
    (hx : ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i)
    (hd : omegaHaarCompletion_reminimize (oZ z) a x = Z (oZ z)) :
    let v := omegaHaarCompletion_reminimize (oZ z) a (ffHistoryState z f l)
    ffHistoryEnergy f l + B (oZ z) v v ≤ B (oZ z) x x := by
    let y := ffHistoryState z f l
    let v := omegaHaarCompletion_reminimize (oZ z) a y
    have hc := omegaHaarCompletion_reminimize_nonexpansive (oZ z) a x y
    rw [hd,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_zero_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
      zero_add,zero_add,neg_neg,
      ff_hist_residual_energy z f l hl x (fun i hi => (ff_hist_sample_adjoint z i.1 _ x).trans (hx i hi))] at hc
    have h := TreeR.add_le_add_right (ffHistoryEnergy f l) hc
    rw [add_assoc,neg_add_cancel,add_zero] at h
    change ffHistoryEnergy f l + B (oZ z) v v ≤ _
    rw [add_comm]
    exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_aut_dual_precursor_gram
#print axioms LocalStar.Rootless.ff_hist_observed
#print axioms LocalStar.Rootless.ff_hist_exact_energy
#print axioms LocalStar.Rootless.ff_hist_minimum_energy

#print axioms LocalStar.Rootless.ff_hist_bank_dark
#print axioms LocalStar.Rootless.ff_hist_unique_minimizer

#print axioms LocalStar.Rootless.ff_hist_cut_dark_cost
