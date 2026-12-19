import Phase3_0201.FoilO4GlobalClock

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RefinementOrder
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "W" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => r249Base
local notation "Q" => fun p b c => r249Deep p b (s b) [c]
local notation "w" => fun p b c => r249Eta p b [c]
local notation "l" => fun b => ofQ (ffGapAdjacent b)
local notation "g" => fun b => ofQ (ffAngleEnergyQ (ffGapAdjacent b))

variable (p : N) (b : TreeN) (c : Child (r248Arity b))

def detail : W p := omegaHaarAngleTransverse p ((Q) p b c) ((l) b) ((w) p b c)

theorem deep_inside : OmegaHaarAnchorLE ((Q) p b c) (A p (s b)) := by
    refine ⟨TreeN.le_refl _, ?_⟩
    exact OmegaSelectedWordReach.next p .origin (omegaHaarStageChildIncl b (s b) (TreeN.le_succ _) c)

theorem old_inside : OmegaHaarAnchorLE (A p b) (A p (s b)) :=
    ⟨TreeN.le_succ _,.origin⟩

theorem old_zero : P p (A p b) (detail p b c) = Z p :=
    omegaHaarAngleTransverse_projector_zero p _ _ _ _ (p3cy_adjacent_angle_mode p b c)

theorem fixed_later (f : OmegaHaarAnchorIndex) (hf : OmegaHaarAnchorLE (A p (s b)) f) :
    P p f (detail p b c) = detail p b c := by
    have hu : P p f ((w) p b c) = (w) p b c := by
        have h := omegaHaarCompletion_reminimize_nested_up p _ f
            (omegaHaarAnchorLE_trans _ _ _ (old_inside p b) hf) ((w) p b c)
        rw [r249_eta_fixed] at h
        exact h
    unfold detail omegaHaarAngleTransverse
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hu,
        omegaHaarCompletion_reminimize_nested_up p _ f
            (omegaHaarAnchorLE_trans _ _ _ (deep_inside p b c) hf)]

theorem orthogonal_old (x : W p) (h : P p (A p b) x = x) :
    B p x (detail p b c) = 𝟘 := by
    have he := omegaHaarCompletion_reminimize_selfAdjoint p (A p b) x (detail p b c)
    rw [h,old_zero,omegaHaarCompletion_pair_zero_right] at he
    exact he

theorem orthogonal_births (d : TreeN) (e : Child (r248Arity d)) (h : TreeN.PathLT b d) :
    B p (detail p b c) (detail p d e) = 𝟘 :=
    orthogonal_old p d e _ (fixed_later p b c _ ⟨TreeN.succ_le_of_lt h,.origin⟩)

theorem detail_energy : E p (detail p b c) = (g) b := by
    have h := (ff_o4_visible_unit_attains p b c).2
    rw [omegaHaarAngleMode_commutator p _ _ _ _ (p3cy_adjacent_angle_mode p b c),
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_neg_left,
        omegaHaarCompletion_pair_neg_right,neg_neg,omegaHaarCompletion_pair_self] at h
    exact h

def raw := P p ((Q) p b c) ((w) p b c)

theorem old_read : P p (A p b) (raw p b c) = S p ((l) b) ((w) p b c) :=
    omegaHaarAngleMode_product p _ _ _ _ (p3cy_adjacent_angle_mode p b c)

theorem full_read (f : OmegaHaarAnchorIndex) (hf : OmegaHaarAnchorLE (A p (s b)) f) :
    P p f (raw p b c) = raw p b c :=
    omegaHaarCompletion_reminimize_nested_up p _ _
        (omegaHaarAnchorLE_trans _ _ _ (deep_inside p b c) hf) _

theorem weights (f : OmegaHaarAnchorIndex) (hf : OmegaHaarAnchorLE (A p b) f) :
    B p ((w) p b c) (P p f (raw p b c)) = (l) b := by
    have h := omegaHaarCompletion_reminimize_nested_up p _ f hf ((w) p b c)
    rw [r249_eta_fixed] at h
    unfold raw
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,h,
        omegaHaarAngleMode_pair_projector p _ _ _ _ (p3cy_adjacent_angle_mode p b c),
        omegaHaarCompletion_pair_self,p3cy_adjacent_angle_unit,mul_one]
    rfl

def budget (f : OmegaHaarAnchorIndex) : F × F :=
    (E p (D p (raw p b c) (P p f (raw p b c))),
     E p (D p (P p f (raw p b c)) (S p ((l) b) ((w) p b c))))

theorem transfer (f : OmegaHaarAnchorIndex) (hf : OmegaHaarAnchorLE (A p (s b)) f) :
    budget p b c (A p b) = ((g) b,𝟘) ∧ budget p b c f = (𝟘,(g) b) := by
    have h0 (x : W p) : E p (D p x x) = 𝟘 := by
        rw [← omegaHaarCompletion_pair_self,
            (omegaHaarCompletion_difference_zero_iff p x x).mpr rfl,
            omegaHaarCompletion_pair_zero_left]
    unfold budget
    rw [old_read,full_read p b c f hf,h0,h0]
    exact ⟨congrArg (fun t => (t,(𝟘 : F))) (detail_energy p b c),
        congrArg (fun t => ((𝟘 : F),t)) (detail_energy p b c)⟩

end LocalStar.Rootless.RefinementOrder
