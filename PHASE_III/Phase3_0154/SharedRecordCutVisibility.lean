import Phase3_0154.SharedRecordDarkCapacity

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => ffAutoDual
local notation "M" => ffDualMark
local notation "ss" => TreeN.succ
local notation "T" => ffAutoDualRepeat
local notation "Q" => ffAutoDualPrecursor

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private theorem ff_cut_aut_neg (z : TreeZ) (x : H (oZ z)) :
    A z (G (oZ z) x) = G (oZ z) (A z x) := by
    apply omegaHaarCompletion_pair_ext (oZ z)
    intro w
    have h := ff_aut_dual_back_adj z w (G (oZ z) x)
    rw [omegaHaarCompletion_pair_neg_right,ff_aut_dual_back_adj] at h
    rw [← h,omegaHaarCompletion_pair_neg_right]

private theorem ff_cut_aut_signed (z : TreeZ) (s : Bool) (x : H (oZ z)) :
    A z (ffSigned (oZ z) s x) = ffSigned (oZ z) s (A z x) := by
    cases s
    · rfl
    · exact ff_cut_aut_neg z x

private theorem ff_cut_aut_inj (z : TreeZ) (x y : H (oZ z)) (h : A z x = A z y) : x = y := by
    apply omegaHaarCompletion_pair_ext (oZ z)
    intro w
    rw [← ff_aut_dual_pair z w x,← ff_aut_dual_pair z w y,h]

private theorem ff_cut_step_signed (z : TreeZ) (s : Bool) (x : H (oZ z)) :
    p3csStep z (ffSigned (oZ z) s x) = ffSigned (oZ z) s (p3csStep z x) := by
    cases s
    · rfl
    · change p3csStep z (G (oZ z) x) = G (oZ z) (p3csStep z x)
      have h (y : H (oZ z)) : G (oZ z) y = S (oZ z) (-𝟙) y := by
          apply omegaHaarCompletion_pair_ext (oZ z)
          intro w
          rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
      rw [h,p3ca_step_scale,← h]

theorem ff_cut_first_precursor (z : TreeZ) (b : Bool) : ∃ s : Bool,
    ffBackRow (oZ z) b = ffSigned (oZ z) s (Q z b TreeN.one) := by
    obtain ⟨s,h⟩ := ff_aut_dual_capture_seed z b
    refine ⟨s, ff_cut_aut_inj z _ _ ?_⟩
    rw [ff_cut_aut_signed]
    have hq : A z (Q z b TreeN.one) = M z b TreeN.one := by
        change A z (ffAutoDualBack z (ffAutoDualMark z b TreeN.zero)) = _
        rw [ff_aut_dual_back_right]
        rfl
    rw [hq]
    unfold ffAutoDual
    rw [ff_back_row_actual_inverse,h,ff_cut_step_signed]
    have hm := ff_dual_mark_shift z b TreeN.zero
    change p3csStep z (M z b TreeN.zero) = M z b TreeN.one at hm
    rw [hm]

theorem ff_cut_first_precursor_visibility (z : TreeZ) (a b : Bool) :
    let v := P (oZ z) (ffSharedCut (oZ z) a) (Q z b TreeN.one)
    B (oZ z) v v = if a = b then ffDarkRho*ffDarkRho else 𝟘 := by
    obtain ⟨s,h⟩ := ff_cut_first_precursor z b
    have hE (x : H (oZ z)) :
        B (oZ z) (P (oZ z) (ffSharedCut (oZ z) a) (ffSigned (oZ z) s x))
                 (P (oZ z) (ffSharedCut (oZ z) a) (ffSigned (oZ z) s x)) =
        B (oZ z) (P (oZ z) (ffSharedCut (oZ z) a) x) (P (oZ z) (ffSharedCut (oZ z) a) x) := by
        cases s
        · rfl
        · simp only [ffSigned,ite_true,omegaHaarCompletion_reminimize_neg,
            omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_left,neg_neg]
    dsimp only
    rw [← hE,← h,ff_back_row_proj]
    by_cases hab : a = b
    · rw [ite_eq_left hab,ite_eq_left hab,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,ff_dark_mode_gram,ite_eq_left rfl,mul_one]
    · rw [ite_eq_right hab,ite_eq_right hab,omegaHaarCompletion_pair_zero_left]

theorem ff_cut_delayed_precursor_before_entry (z : TreeZ) (b : Bool) (d : TreeN) :
    T z d (Q z b (d+TreeN.one)) = Q z b TreeN.one :=
    ff_aut_dual_delay_exact z b d TreeN.one

def ffCutVisibleRate : TreeR QStar := TreeR.ofQ ((natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.two))) * inv ((natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))

theorem ff_cut_rho_square : ffDarkRho * ffDarkRho = ffCutVisibleRate := by
    unfold ffDarkRho ffCutVisibleRate
    rw [← TreeR.ofQ_mul]
    apply congrArg TreeR.ofQ
    exact ff_dark_rho_squareQ

theorem ff_cut_delayed_visibility (z : TreeZ) (a b : Bool) (d : TreeN) :
    let x := T z d (Q z b (d+TreeN.one))
    let v := P (oZ z) (ffSharedCut (oZ z) a) x
    B (oZ z) v v = if a = b then ffCutVisibleRate else 𝟘 := by
    dsimp only
    rw [ff_cut_delayed_precursor_before_entry,ff_cut_first_precursor_visibility,ff_cut_rho_square]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cut_first_precursor
#print axioms LocalStar.Rootless.ff_cut_first_precursor_visibility
#print axioms LocalStar.Rootless.ff_cut_delayed_precursor_before_entry

#print axioms LocalStar.Rootless.ff_cut_delayed_visibility
