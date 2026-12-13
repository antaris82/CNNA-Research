import Phase3_0154.SharedRecordDarkRows
import Phase3_0154.SharedRecordFiniteHistory

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "Q" => ffAutoDualPrecursor
local notation "M" => ffAutoDualMark
local notation "T" => ffAutoDualRepeat
local notation "ss" => TreeN.succ
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

theorem ff_joint_original_disjoint (o : N) : R251EdgeDisjoint (ffSharedCut o false) (ffSharedCut o true) := by
    refine ff_two_branches_disjoint o c₀ c₁ (by intro h; cases congrArg Child.idx h) _ _ ?_ ?_
    · exact (omegaSelectedCone_iff_suffix TreeN.zero o [c₀] [c₀]).mpr ⟨[],rfl⟩
    · exact (omegaSelectedCone_iff_suffix TreeN.zero o [c₁] [c₁]).mpr ⟨[],rfl⟩

private theorem ff_joint_cross_left (o : N) (x : H o) : P o (ffSharedCut o false) (P o (ffSharedCut o true) x) = Z o :=
    omegaHaarCompletion_reminimize_disjoint_zero o _ _ x (ff_joint_original_disjoint o)

private theorem ff_joint_cross_right (o : N) (x : H o) : P o (ffSharedCut o true) (P o (ffSharedCut o false) x) = Z o :=
    omegaHaarCompletion_reminimize_disjoint_zero o _ _ x (fun e => (ff_joint_original_disjoint o e).symm)

def ffJointDark (o : N) (x : H o) : H o :=
    D o (D o x (P o (ffSharedCut o false) x)) (P o (ffSharedCut o true) x)

private theorem ff_joint_self_minus (o : N) (x : H o) : D o x x = Z o :=
    (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

private theorem ff_joint_minus_zero (o : N) (x : H o) : D o x (Z o) = x := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_joint_dark_range (o : N) (x : H o) : ffBothCutDark o (ffJointDark o x) := by
    intro b
    change P o (ffSharedCut o b) (ffJointDark o x) = _
    unfold ffJointDark
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference]
    cases b
    · rw [omegaHaarCompletion_reminimize_idem,ff_joint_cross_left,ff_joint_self_minus,ff_joint_self_minus]
    · rw [omegaHaarCompletion_reminimize_idem,ff_joint_cross_right,ff_joint_minus_zero,ff_joint_self_minus]

theorem ff_joint_dark_fixed (o : N) (x : H o) (hx : ffBothCutDark o x) : ffJointDark o x = x := by
    unfold ffJointDark
    rw [hx false,hx true,ff_joint_minus_zero,ff_joint_minus_zero]

theorem ff_joint_dark_pair (o : N) (x y : H o) :
    B o (ffJointDark o x) y = B o x y + -(B o (P o (ffSharedCut o false) x) (P o (ffSharedCut o false) y)) + -(B o (P o (ffSharedCut o true) x) (P o (ffSharedCut o true) y)) := by
    unfold ffJointDark
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left]
    have h (b : Bool) : B o (P o (ffSharedCut o b) x) y = B o (P o (ffSharedCut o b) x) (P o (ffSharedCut o b) y) := by
        calc
            _ = B o x (P o (ffSharedCut o b) y) := omegaHaarCompletion_reminimize_selfAdjoint o _ x y
            _ = _ := by
                rw [omegaHaarCompletion_reminimize_selfAdjoint o (ffSharedCut o b) x
                    (P o (ffSharedCut o b) y),omegaHaarCompletion_reminimize_idem]
    rw [h false,h true]

theorem ff_joint_dark_adjoint (o : N) (x y : H o) :
    B o (ffJointDark o x) y = B o x (ffJointDark o y) := by
    rw [ff_joint_dark_pair,omegaHaarCompletion_pair_comm o x (ffJointDark o y),ff_joint_dark_pair,
        omegaHaarCompletion_pair_comm o y x,omegaHaarCompletion_pair_comm o (P o (ffSharedCut o false) y) (P o (ffSharedCut o false) x),
        omegaHaarCompletion_pair_comm o (P o (ffSharedCut o true) y) (P o (ffSharedCut o true) x)]

def ffCutPrecursor (z : TreeZ) (i : ffHistorySlot) : H (oZ z) := Q z i.1 (ss i.2)
def ffJointRow (z : TreeZ) (i : ffHistorySlot) : H (oZ z) := ffJointDark (oZ z) (ffCutPrecursor z i)
def ffJointGram (z : TreeZ) (i j : ffHistorySlot) : TreeR QStar := B (oZ z) (ffJointRow z i) (ffJointRow z j)

theorem ff_joint_gram_actual (z : TreeZ) (i j : ffHistorySlot) :
    ffJointGram z i j =
      (if i = j then 𝟙 else 𝟘) +
      -(B (oZ z) (P (oZ z) (ffSharedCut (oZ z) false) (ffCutPrecursor z i)) (P (oZ z) (ffSharedCut (oZ z) false) (ffCutPrecursor z j))) +
      -(B (oZ z) (P (oZ z) (ffSharedCut (oZ z) true) (ffCutPrecursor z i)) (P (oZ z) (ffSharedCut (oZ z) true) (ffCutPrecursor z j))) := by
    unfold ffJointGram ffJointRow
    rw [ff_joint_dark_adjoint,ff_joint_dark_fixed _ _ (ff_joint_dark_range _ _),omegaHaarCompletion_pair_comm,
        ff_joint_dark_pair,omegaHaarCompletion_pair_comm (oZ z) (ffCutPrecursor z j) (ffCutPrecursor z i),
        omegaHaarCompletion_pair_comm (oZ z) (P (oZ z) (ffSharedCut (oZ z) false) (ffCutPrecursor z j)) (P (oZ z) (ffSharedCut (oZ z) false) (ffCutPrecursor z i)),
        omegaHaarCompletion_pair_comm (oZ z) (P (oZ z) (ffSharedCut (oZ z) true) (ffCutPrecursor z j)) (P (oZ z) (ffSharedCut (oZ z) true) (ffCutPrecursor z i))]
    unfold ffCutPrecursor
    rw [ff_aut_dual_precursor_gram]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right h,ite_eq_right]
      intro he
      have h₁ := congrArg (fun (p : Bool × TreeN) => p.1) he
      have h₂ := congrArg (fun (p : Bool × TreeN) => p.2) he
      exact h (Prod.ext h₁ (List.cons.inj h₂).2)

def ffJointState (z : TreeZ) (g : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) : H (oZ z) := ffJointDark (oZ z) (ffHistoryState z g l)

def ffJointAction (z : TreeZ) (g : ffHistorySlot → TreeR QStar) (i : ffHistorySlot) :
    List ffHistorySlot → TreeR QStar
    | [] => 𝟘
    | j :: l => g j * ffJointGram z i j + ffJointAction z g i l

private theorem ff_joint_row_action (z : TreeZ) (g : ffHistorySlot → TreeR QStar)
    (i : ffHistorySlot) (l : List ffHistorySlot) :
    B (oZ z) (ffJointRow z i) (ffHistoryState z g l) = ffJointAction z g i l := by
    induction l with
    | nil => exact omegaHaarCompletion_pair_zero_right _ _
    | cons j l ih =>
        rw [ffHistoryState,ffJointAction,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,ih]
        unfold ffJointGram ffJointRow ffCutPrecursor
        rw [ff_joint_dark_adjoint (oZ z) (Q z i.1 (ss i.2)) (Q z j.1 (ss j.2)),
            ff_joint_dark_adjoint (oZ z) (Q z i.1 (ss i.2))
            (ffJointDark (oZ z) (Q z j.1 (ss j.2))),ff_joint_dark_fixed _ _ (ff_joint_dark_range _ _)]

theorem ff_joint_native_action (z : TreeZ) (g : ffHistorySlot → TreeR QStar)
    (i : ffHistorySlot) (l : List ffHistorySlot) :
    B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) (ffJointState z g l)) = ffJointAction z g i l := by
    rw [← ff_hist_sample_adjoint]
    unfold ffJointState
    rw [← ff_joint_dark_adjoint]
    exact ff_joint_row_action z g i l

def ffJointDot (f g : ffHistorySlot → TreeR QStar) : List ffHistorySlot → TreeR QStar
    | [] => 𝟘
    | i :: l => g i * f i + ffJointDot f g l

private theorem ff_joint_match_pair (z : TreeZ) (f g : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (x : H (oZ z)) (hd : ffBothCutDark (oZ z) x)
    (hx : ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i) :
    B (oZ z) (ffJointState z g l) x = ffJointDot f g l := by
    unfold ffJointState
    rw [ff_joint_dark_adjoint,ff_joint_dark_fixed _ _ hd]
    induction l with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons i l ih =>
        rw [ffHistoryState,ffJointDot,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            ff_hist_sample_adjoint,hx i List.mem_cons_self,ih (fun j hj => hx j (List.mem_cons_of_mem i hj))]

theorem ff_joint_certificate (z : TreeZ) (f g : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hg : ∀ i ∈ l, ffJointAction z g i l = f i) :
    let y := ffJointState z g l
    ffBothCutDark (oZ z) y ∧
    (∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) y) = f i) ∧
    B (oZ z) y y = ffJointDot f g l := by
    dsimp only
    have hd := ff_joint_dark_range (oZ z) (ffHistoryState z g l)
    have hm (i : ffHistorySlot) (hi : i ∈ l) :
        B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) (ffJointState z g l)) = f i :=
        (ff_joint_native_action z g i l).trans (hg i hi)
    exact ⟨hd,hm,ff_joint_match_pair z f g l _ hd hm⟩

theorem ff_joint_certificate_residual (z : TreeZ) (f g : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hg : ∀ i ∈ l, ffJointAction z g i l = f i)
    (x : H (oZ z)) (hd : ffBothCutDark (oZ z) x)
    (hx : ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i) :
    let y := ffJointState z g l
    B (oZ z) (D (oZ z) x y) (D (oZ z) x y) = B (oZ z) x x + -(ffJointDot f g l) := by
    dsimp only
    let y := ffJointState z g l
    have hyx : B (oZ z) y x = ffJointDot f g l := ff_joint_match_pair z f g l x hd hx
    have hyy : B (oZ z) y y = ffJointDot f g l := (ff_joint_certificate z f g l hg).2.2
    change B (oZ z) (D (oZ z) x y) (D (oZ z) x y) = _
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm (oZ z) x y,
        hyx,hyy,add_neg_cancel,neg_zero,add_zero]

theorem ff_joint_certificate_minimum (z : TreeZ) (f g : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hg : ∀ i ∈ l, ffJointAction z g i l = f i)
    (x : H (oZ z)) (hd : ffBothCutDark (oZ z) x)
    (hx : ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i) :
    ffJointDot f g l ≤ B (oZ z) x x := by
    have hn := omegaHaarCompletion_pair_nonneg (oZ z) (D (oZ z) x (ffJointState z g l))
    rw [ff_joint_certificate_residual z f g l hg x hd hx] at hn
    have h := TreeR.add_le_add_right (ffJointDot f g l) hn
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h

theorem ff_joint_certificate_unique (z : TreeZ) (f g : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hg : ∀ i ∈ l, ffJointAction z g i l = f i)
    (x : H (oZ z)) (hd : ffBothCutDark (oZ z) x)
    (hx : ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i)
    (he : B (oZ z) x x = ffJointDot f g l) :
    x = ffJointState z g l := by
    have h := ff_joint_certificate_residual z f g l hg x hd hx
    dsimp only at h
    rw [he,add_neg_cancel] at h
    exact (omegaHaarCompletion_difference_zero_iff _ _ _).mp
        (omegaHaarNamedEnergyCompletion_pinned_injective (oZ z) (by
          rw [omegaHaarCompletion_zero_pinned]
          exact (omegaHaarCompletion_pair_self_zero _ _).mp h))

theorem ff_joint_cut_energy (o : N) (x : H o) :
    B o (ffJointDark o x) (ffJointDark o x) =
        B o x x + -(B o (P o (ffSharedCut o false) x) (P o (ffSharedCut o false) x)) + -(B o (P o (ffSharedCut o true) x) (P o (ffSharedCut o true) x)) := by
    calc
        _ = B o (ffJointDark o x) x := by
            rw [ff_joint_dark_adjoint,ff_joint_dark_fixed _ _ (ff_joint_dark_range _ _),omegaHaarCompletion_pair_comm]
        _ = _ := ff_joint_dark_pair o x x

theorem ff_joint_cut_contraction (o : N) (x : H o) :
    B o (P o (ffSharedCut o false) x) (P o (ffSharedCut o false) x) + B o (P o (ffSharedCut o true) x) (P o (ffSharedCut o true) x) ≤ B o x x := by
    have h := omegaHaarCompletion_pair_nonneg o (ffJointDark o x)
    let L := B o (P o (ffSharedCut o false) x) (P o (ffSharedCut o false) x)
    let R := B o (P o (ffSharedCut o true) x) (P o (ffSharedCut o true) x)
    rw [ff_joint_cut_energy] at h
    change 𝟘 ≤ B o x x + -L + -R at h
    have hR := TreeR.add_le_add_right R h
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hR
    have hL := TreeR.add_le_add_right L hR
    rw [add_assoc,neg_add_cancel,add_zero,add_comm R L] at hL
    exact hL

theorem ff_joint_history_cut_cost (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hl : l.Nodup) (x : H (oZ z)) (hd : ffBothCutDark (oZ z) x)
    (hx : ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i) :
    let y := ffHistoryState z f l
    let L := P (oZ z) (ffSharedCut (oZ z) false) y
    let R := P (oZ z) (ffSharedCut (oZ z) true) y
    ffHistoryEnergy f l + (B (oZ z) L L + B (oZ z) R R) ≤ B (oZ z) x x := by
    dsimp only
    let o := oZ z
    let y := ffHistoryState z f l
    have h := ff_joint_cut_contraction o (D o x y)
    have hcut (b : Bool) : B o (P o (ffSharedCut o b) (D o x y)) (P o (ffSharedCut o b) (D o x y)) = B o (P o (ffSharedCut o b) y) (P o (ffSharedCut o b) y) := by
        change B o (omegaHaarCompletion_reminimize o (ffSharedCut o b) (D o x y))
            (omegaHaarCompletion_reminimize o (ffSharedCut o b) (D o x y)) = _
        rw [omegaHaarCompletion_reminimize_difference,hd b,
            omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_zero_left,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
            zero_add,zero_add,neg_neg]
    rw [hcut false,hcut true,ff_hist_residual_energy z f l hl x
        (fun i hi => (ff_hist_sample_adjoint z i.1 _ x).trans (hx i hi))] at h
    have h' := TreeR.add_le_add_right (ffHistoryEnergy f l) h
    rw [add_assoc (B (oZ z) x x),neg_add_cancel,add_zero] at h'
    rw [add_comm]
    exact h'

theorem ff_joint_obstruction (z : TreeZ) (f g : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hg : ∀ i ∈ l, ffJointAction z g i l = 𝟘)
    (hf : ffJointDot f g l ≠ 𝟘) :
    ¬ ∃ x : H (oZ z), ffBothCutDark (oZ z) x ∧
        ∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) x) = f i := by
    intro he
    obtain ⟨x,hd,hx⟩ := he
    let y := ffJointState z g l
    have hz (v : List ffHistorySlot) : ffJointDot (fun _ => 𝟘) g v = 𝟘 := by
        induction v with
        | nil => rfl
        | cons i v ih => rw [ffJointDot,mul_zero,zero_add,ih]
    have hy : B (oZ z) y y = 𝟘 :=
        (ff_joint_certificate z (fun _ => 𝟘) g l hg).2.2.trans (hz l)
    have hzero : y = Z (oZ z) := by
        apply omegaHaarNamedEnergyCompletion_pinned_injective (oZ z)
        rw [omegaHaarCompletion_zero_pinned]
        exact (omegaHaarCompletion_pair_self_zero _ _).mp hy
    have h := ff_joint_match_pair z f g l x hd hx
    change B (oZ z) y x = _ at h
    rw [hzero,omegaHaarCompletion_pair_zero_left] at h
    exact hf h.symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_original_disjoint
#print axioms LocalStar.Rootless.ff_joint_dark_range
#print axioms LocalStar.Rootless.ff_joint_dark_adjoint
#print axioms LocalStar.Rootless.ff_joint_gram_actual
#print axioms LocalStar.Rootless.ff_joint_native_action
#print axioms LocalStar.Rootless.ff_joint_certificate
#print axioms LocalStar.Rootless.ff_joint_certificate_residual

#print axioms LocalStar.Rootless.ff_joint_certificate_minimum
#print axioms LocalStar.Rootless.ff_joint_certificate_unique
#print axioms LocalStar.Rootless.ff_joint_history_cut_cost

#print axioms LocalStar.Rootless.ff_joint_obstruction
