import Phase3_0110.ResidualGram

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
local notation "W" => R248Word b
local notation "P" => omegaHaarCompletion_reminimize o
local notation "Π" => r249Profile o b d h
local notation "H" => omegaHaarCompletion_pair o
local notation "D" => omegaHaarCompletion_difference o
local notation "S" => omegaHaarCompletion_scale o
local notation "η" => r249Eta o b
local notation "C" => TreeR.ofQ (r248CEnergy b d)
local notation "μ" => fun t : W => TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t))

theorem cnna108_residual_cross (w t : W) (c : Child (r248Arity b))
    (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE a (r249Base o b)) :
    H (D (Π (c::w)) (P (r249Base o b) (Π (c::w))))
      (D (Π (appL t (c::w))) (P a (Π (appL t (c::w))))) =
      μ t * (C + -(C * (C * TreeR.ofQ (r249NormSq b (Word.depth (c::w)))))) := by
  rw [p3dh_residual_gram o b d h w t c a ha]
  rw [mul_left_comm C (μ t), mul_left_comm C (μ t), ← mul_neg, ← left_distrib]

theorem cnna108_residual_self (w : W) (c : Child (r248Arity b)) :
    H (D (Π (c::w)) (P (r249Base o b) (Π (c::w))))
      (D (Π (c::w)) (P (r249Base o b) (Π (c::w)))) =
      C + -(C * (C * TreeR.ofQ (r249NormSq b (Word.depth (c::w))))) := by
  have hh := cnna108_residual_cross o b d h w [] c (r249Base o b)
    (omegaHaarAnchorLE_refl (r249Base o b))
  change _ = TreeR.ofQ 𝟙 * _ at hh
  rw [TreeR.ofQ_one, one_mul] at hh
  exact hh

theorem cnna108_residual_scale_pos (hlt : TreeN.PathLT b d) (k : TreeN) :
    (𝟘 : TreeR QStar) < C + -(C * (C * TreeR.ofQ (r249NormSq b k))) := by
  have hl := r249C_lambda_lt_one b d (TreeN.le_of_lt hlt) k
  rw [← TreeR.ofQ_mul, ← TreeR.ofQ_mul, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, ← TreeR.ofQ_zero]
  apply TreeR.ofQ_lt_ofQ
  have hr : r248CEnergy b d + -(r248CEnergy b d * (r248CEnergy b d * r249NormSq b k)) =
      r248CEnergy b d * (𝟙 + -r249Lambda b d k) := by
    rw [left_distrib, mul_one, mul_neg, mul_comm (r248CEnergy b d) (r249NormSq b k)]
  rw [hr]
  have hp := TOField.add_lt_add_left (𝟙 : QStar) (TOField.neg_lt_neg hl)
  rw [add_neg_cancel] at hp
  exact TOField.mul_pos (r249C_energy_pos b d hlt) hp

theorem cnna108_profile_rebase (o' r : OmegaNode TreeN.zero) :
    omegaHaarCompletion_rebase o o' (r248Profile o r b d h (r248C_formTail b d h)) =
      r248Profile o' r b d h (r248C_formTail b d h) := by
  unfold r248Profile
  apply omegaHaarNamedEnergyCompletion_pinned_injective o'
  rw [omegaHaarCompletion_rebase_pinned, omegaHaarCompletion_includeUnion_pinned,
    omegaHaarCompletion_includeUnion_pinned, omegaHaarGlobalUnion_pinned_rebase]

theorem cnna108_rebased_residual_self (g : OmegaNode TreeN.zero) (w : W) (c : Child (r248Arity b)) :
    let X := r248Profile g (omegaSelectedWordNode TreeN.zero o (c::w)) b d h (r248C_formTail b d h)
    let Y := omegaHaarCompletion_difference g X (omegaHaarCompletion_reminimize g (r249Base o b) X)
    omegaHaarCompletion_pair g Y Y =
      C + -(C * (C * TreeR.ofQ (r249NormSq b (Word.depth (c::w))))) := by
  dsimp only
  rw [← cnna108_profile_rebase o b d h g, ← omegaHaarCompletion_reminimize_rebase,
    ← omegaHaarCompletion_rebase_difference, r252_rebase_pair]
  exact cnna108_residual_self o b d h w c

theorem cnna108_aligned_residual_gram (w t w' : W) (c c' : Child (r248Arity b))
    (r : OmegaNode TreeN.zero) (ha : OmegaHaarAnchorLE (r249Base r b) (r249Base o b))
    (hr : omegaSelectedWordNode TreeN.zero r (c'::w') =
      omegaSelectedWordNode TreeN.zero o (appL t (c::w)))
    (hk : Word.depth (c'::w') = Word.depth (c::w)) :
    let X := D (Π (c::w)) (P (r249Base o b) (Π (c::w)))
    let Y := D (Π (appL t (c::w))) (P (r249Base r b) (Π (appL t (c::w))))
    H X Y = μ t * H X X ∧ H Y Y = H X X := by
  dsimp only
  constructor
  · rw [cnna108_residual_cross o b d h w t c _ ha, cnna108_residual_self]
  · have hh := cnna108_rebased_residual_self r b d h o w' c'
    dsimp only at hh
    rw [hr,hk] at hh
    rw [cnna108_residual_self]
    exact hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnna108_residual_cross
#print axioms LocalStar.Rootless.cnna108_residual_self
#print axioms LocalStar.Rootless.cnna108_residual_scale_pos
#print axioms LocalStar.Rootless.cnna108_profile_rebase
#print axioms LocalStar.Rootless.cnna108_rebased_residual_self
#print axioms LocalStar.Rootless.cnna108_aligned_residual_gram
