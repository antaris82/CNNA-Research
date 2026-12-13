import Phase3_0158.GenesisCutCertificate
import Phase3_0154.SharedRecordCutVisibility
import Phase3_0154.ExteriorParallelStations

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "q" => (fun o => r249Deep o TreeN.zero TreeN.two [c₁])

theorem ff_right_backrow_sector (o : N) : P o (q o) (ffBackRow o true) = ffBackRow o true := by
    let x := p3daBinaryMode o [c₁]
    let v := R o (p3exCut o .outerR) x
    have hx : P o (q o) x = x := p3pp_seed_fixed o TreeN.two [c₁]
    have hb : R o (p3exCut o .base) x = x :=
        r234_reflection_fixed o _ _ (p3da_binary_mode_fixed o [c₁])
    have hv : P o (q o) v = v :=
        ff_reflection_in_enclosing_cut o _ _ x (p3pf_child_le o TreeN.two [c₁] c₀) hx
    have hd : R251EdgeDisjoint (p3exCut o .outerL) (q o) := by
        refine ff_two_branches_disjoint o c₀ c₁ p3pf_children_ne _ _ ?_ ?_
        · exact (omegaSelectedCone_iff_suffix TreeN.zero o [c₀] [c₀,c₀]).mpr ⟨[c₀],rfl⟩
        · exact (omegaSelectedCone_iff_suffix TreeN.zero o [c₁] [c₁]).mpr ⟨[],rfl⟩
    have hz := omegaHaarCompletion_reminimize_disjoint_zero o (p3exCut o .outerL) (q o) v hd
    rw [hv] at hz
    have hrow : ffBackRow o true = R o (p3exCut o .outerL) (R o (p3exCut o .outerR) (R o (p3exCut o .base) x)) := rfl
    rw [hrow,hb]
    change P o (q o) (R o (p3exCut o .outerL) v) = R o (p3exCut o .outerL) v
    rw [r234_reflection_zero_mode o _ _ hz,omegaHaarCompletion_reminimize_neg,hv]

theorem ff_right_precursor_first_sector (z : TreeZ) :
    P (oZ z) (q (oZ z)) (ffAutoDualPrecursor z true TreeN.one) = ffAutoDualPrecursor z true TreeN.one := by
    obtain ⟨s,h⟩ := ff_cut_first_precursor z true
    have hf := ff_right_backrow_sector (oZ z)
    cases s
    · change ffBackRow (oZ z) true = ffAutoDualPrecursor z true TreeN.one at h
      rw [h] at hf
      exact hf
    · simp only [ffSigned,ite_true] at h
      rw [h,omegaHaarCompletion_reminimize_neg] at hf
      apply omegaHaarCompletion_pair_ext (oZ z)
      intro w
      have he := congrArg (B (oZ z) w) hf
      rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right] at he
      have he' := congrArg (fun r : TreeR QStar => -r) he
      rw [neg_neg,neg_neg] at he'
      exact he'

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_right_backrow_sector
#print axioms LocalStar.Rootless.ff_right_precursor_first_sector
