import Phase3_0050.EdgeProfiles
import Phase3_0201.FoilO4GlobalClock

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.EdgeOrder
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "s" => TreeN.succ
local notation "C" => r164EdgeCoord
local notation "K" => omegaHaarCompletion_commutator
local notation "P" => omegaHaarCompletion_reminimize

variable (o : N) (b : TreeN) (c : Child (r248Arity b))

theorem fixed_drop :
    C o (r249Eta o b [c]) (o,c.idx) = -ofQ (𝟙 + -inv (natCast (r248Arity b))) := by
    have hu : r249Eta o b [c] = r249Eval o b [] c := by
        rw [r249_eta_cons]
        change omegaHaarCompletion_add o (omegaHaarCompletion_scale o _
            (omegaHaarCompletion_zero o)) _ = _
        rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    rw [hu,r164EdgeCoord_drop]
    unfold omegaRealEdgeDrop
    have h := r248_root_pinned b o
    have hh := fun v => h v (r249Amplitude b c) (r249_amp_balanced b c)
    change (omegaHaarNamedEnergyCompletion_pinned o
        (r228Block o ⟨o,b⟩ [] (r249Amplitude b c))).potential o +
        -(omegaHaarNamedEnergyCompletion_pinned o
        (r228Block o ⟨o,b⟩ [] (r249Amplitude b c))).potential (omegaStep TreeN.zero o c.idx) = _
    rw [hh,hh]
    have hz : r248Mode b o (r249Amplitude b c) o = 𝟘 := omegaShiftedHaarMode_root _ _ _
    have ht := r248_mode_path b o (r249Amplitude b c) c [] []
    change r248Mode b o (r249Amplitude b c) (omegaStep TreeN.zero o c.idx) =
        r249Amplitude b c c.idx * (𝟙 + -(inv (natCast (r248Arity b)) * 𝟙)) at ht
    rw [ht,hz,r249_amp_selected,mul_one,one_mul,ofQ_zero,zero_add]

def fresh : OmegaOrientedEdge TreeN.zero := (omegaStep TreeN.zero o c.idx,r248Arity b)

theorem fresh_zero : C o (r249Eta o b [c]) (fresh o b c) = 𝟘 := by
    rw [← r249_eta_fixed o b [c],r164EdgeCoord_drop]
    apply omegaHaarCompletion_reminimize_omittedEdge_zero
    intro n hn
    obtain ⟨_,j,_,hj⟩ := omegaSectorEdgeCut_member TreeN.zero o _ n _ hn
    have hc : r248Arity b = j.idx := congrArg Prod.snd hj
    have hl : TreeN.PathLT j.idx (r248Arity b) := j.lt
    rw [← hc] at hl
    exact TreeN.lt_irrefl _ hl

theorem fresh_projected :
    C o (P o (r249Deep o b (s b) [c]) (r249Eta o b [c])) (fresh o b c) =
      ofQ ((natCast (s b) * inv (natCast (r248Arity b))) * inv (natCast (r248Arity (s b)))) := by
    let j : Child (r248Arity (s b)) := ⟨r248Arity b, TreeN.lt_succ_self _⟩
    have h := p3az_root_extra_edge o b (s b) (TreeN.le_succ _) [c] j (TreeN.lt_irrefl _)
    have hn : r249NormSq b (Word.depth [c]) = 𝟙 := by
        change (inv (r249P b)*inv (r249P b))*𝟘+𝟙 = 𝟙
        rw [mul_zero,zero_add]
    rw [hn,one_mul] at h
    exact h

theorem fresh_commutator :
    C o (K o (r249Base o b) (r249Deep o b (s b) [c]) (r249Eta o b [c])) (fresh o b c) =
      -ofQ ((natCast (s b) * inv (natCast (r248Arity b))) * inv (natCast (r248Arity (s b)))) := by
    have hz := fresh_zero o b c
    have ha := fresh_projected o b c
    unfold r164EdgeCoord at hz ha ⊢
    rw [omegaHaarCompletion_commutator, r249_eta_fixed,
        omegaHaarAngleMode_product o _ _ _ _ (p3cy_adjacent_angle_mode o b c),
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,hz,
        mul_zero,zero_add,ha]

end LocalStar.Rootless.EdgeOrder
