import Phase3_0130.EssentialSign
import Phase3_0118.RegionalAccess

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "R" => omegaHaarCompletion_reflection g
local notation "N" => omegaHaarCompletion_neg g
local notation "Z" => omegaHaarCompletion_zero g
local notation "E" => omegaHaarCompletion_energy g
local notation "B" => omegaHaarCompletion_pair g
local notation "U" => fun w => r181ResponseEval g (p3dkPrimitiveWordExpr w)

theorem p3dot_word_common_dark (F : List OmegaHaarAnchorIndex) (x : H)
    (hx : ∀ a, InL a F → P a x = Z) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → InL a F) :
    U w x = x ∨ U w x = N x := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a w ih =>
    have hr := (p3acc_reflection_neg_iff g a x).mpr (hx a (hw a (Or.inl rfl)))
    change r181ResponseEval g (r186ReflectionExpr a) (U w x) = x ∨
      r181ResponseEval g (r186ReflectionExpr a) (U w x) = N x
    rw [r186ReflectionExpr_eval]
    rcases ih (fun b hb => hw b (Or.inr hb)) with h | h
    · apply Or.inr
      rw [h, hr]
    · apply Or.inl
      rw [h, ← hr, omegaHaarCompletion_reflection_involution]

theorem p3dot_word_dark_read (F : List OmegaHaarAnchorIndex) (x : H)
    (hx : ∀ a, InL a F → P a x = Z) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → InL a F) (a : OmegaHaarAnchorIndex) (ha : InL a F) :
    P a (U w x) = Z := by
  rcases p3dot_word_common_dark g F x hx w hw with h | h
  · rw [h, hx a ha]
  · have hr := (p3acc_reflection_neg_iff g a x).mpr (hx a ha)
    rw [h, ← hr, omegaHaarCompletion_reminimize_reflection, hx a ha]

def p3dotWordDarkEdge (F : List OmegaHaarAnchorIndex) (v : OmegaNode TreeN.zero) : H :=
  r163EdgeUnit g (v,p3dotHighLabel F)

theorem p3dot_word_dark_edge_read (F : List OmegaHaarAnchorIndex) (v : OmegaNode TreeN.zero)
    (w : List OmegaHaarAnchorIndex) (hw : ∀ a, InL a w → InL a F)
    (a : OmegaHaarAnchorIndex) (ha : InL a F) :
    P a (U w (p3dotWordDarkEdge g F v)) = Z :=
  p3dot_word_dark_read g F _ (fun b hb =>
    (p3acc_reflection_neg_iff g b _).mp (p3dot_high_label_common_negative g F b hb v)) w hw a ha

theorem p3dot_word_dark_pair (F : List OmegaHaarAnchorIndex) (v w : OmegaNode TreeN.zero)
    (h : w ≠ v) :
    E (p3dotWordDarkEdge g F v) = 𝟙 ∧ E (p3dotWordDarkEdge g F w) = 𝟙 ∧
      B (p3dotWordDarkEdge g F v) (p3dotWordDarkEdge g F w) = 𝟘 :=
  ⟨p3dot_high_label_unit g F v, p3dot_high_label_unit g F w,
    p3dot_high_label_orthogonal g F v w h⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dot_word_common_dark
#print axioms LocalStar.Rootless.p3dot_word_dark_read
#print axioms LocalStar.Rootless.p3dot_word_dark_edge_read
#print axioms LocalStar.Rootless.p3dot_word_dark_pair
