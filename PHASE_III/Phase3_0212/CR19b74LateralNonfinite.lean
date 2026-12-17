import Phase3_0212.CR19b74CutQuotient
import Phase3_0007.ChainCoordinates
import Phase3_0173.GenesisLateralCaptureLaws
import Rootless_Global.G492RealSectorFluxLimit
import Phase3_0152.PrimitiveWordEval
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/c4f65dd8ec6c4b23bd53700c4919ba74/LateralNonfinite.lean, body verbatim, candidate-module imports renamed; integrated as native module Phase3_0212.CR19b74LateralNonfinite.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => r181ResponseEval
local notation "J" => r181ResponseStar
local notation "L" => ffLateralLimit
local notation "SumR" => SComplex.sumRL

private theorem cl104_band_bessel (p : N) (V : TreeN → H p)
    (hu : ∀ j, B p (V j) (V j) = 𝟙) (ho : ∀ i j, i ≠ j → B p (V i) (V j) = 𝟘)
    (n : TreeN) (X : H p) :
    SumR (p3gPrefix n) (fun j => B p (V j) X * B p (V j) X) ≤ B p X X := by
  let F := p3gPrefix n
  let c := fun j => B p (V j) X
  let R := p3bFiniteLinearSum p F V c
  have hr (j : TreeN) (hj : InL j F) : B p (V j) R = c j := by
    unfold R
    rw [p3b_orthogonal_coefficient p F (p3g_prefix_nodup n) V c
      (fun i j _ _ h => ho i j h) j hj,hu,mul_one]
  have hRR : B p R R = SumR F (fun j => c j*c j) := by
    conv => lhs; arg 3; unfold R
    rw [p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_congr
    intro j hj
    rw [omegaHaarCompletion_pair_comm p R,hr j hj]
  have hXR : B p X R = B p R R := by
    rw [hRR]
    conv => lhs; arg 3; unfold R
    rw [p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_congr
    intro j _
    rw [omegaHaarCompletion_pair_comm p X]
  have hRX : B p R X = B p R R := (omegaHaarCompletion_pair_comm p R X).trans hXR
  have h := omegaHaarCompletion_pair_nonneg p (D p X R)
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,hXR,hRX,add_neg_cancel,neg_zero,add_zero] at h
  have hh := TreeR.add_le_add_right (B p R R) h
  rw [zero_add,add_assoc,neg_add_cancel,add_zero,hRR] at hh
  exact hh

private theorem cl104_dyad_total (p : N) (x y : TreeN → H p)
    (hxu : ∀ j, B p (x j) (x j) = 𝟙) (hxo : ∀ i j, i ≠ j → B p (x i) (x j) = 𝟘)
    (hyu : ∀ j, B p (y j) (y j) = 𝟙) (hyo : ∀ i j, i ≠ j → B p (y i) (y j) = 𝟘)
    {f : H p → H p} (hf : Cl104Small p f) :
    ∃ M : TreeR QStar, ∀ n : TreeN,
      omegaRealTwo*SumR (p3gPrefix n) (fun j => B p (y j) (f (x j))) ≤ M := by
  induction hf with
  | zero =>
    refine ⟨𝟘,fun n => ?_⟩
    rw [SComplex.sumRL_eq_zero _ (fun j _ => omegaHaarCompletion_pair_zero_right p _),mul_zero]
    exact TreeR.le_refl _
  | line u v =>
    refine ⟨B p u u + B p v v,fun n => ?_⟩
    let F := p3gPrefix n
    let c := fun j => B p (x j) u
    let d := fun j => B p (y j) v
    have hu := cl104_band_bessel p x hxu hxo n u
    have hv := cl104_band_bessel p y hyu hyo n v
    have h := omegaRealListProduct_young F c (fun j => -d j) 𝟙 𝟙
      (TreeR.ofQ_le_ofQ (TOField.zero_le_one (K := QStar))) (one_mul _)
    have hds : SumR F (fun j => -d j * -d j) = SumR F (fun j => d j*d j) :=
      SComplex.sumRL_congr F (fun j _ => neg_mul_neg _ _)
    have hcd : SumR F (fun j => c j * -d j) = -SumR F (fun j => c j*d j) := by
      rw [← SComplex.sumRL_neg]
      exact SComplex.sumRL_congr F (fun j _ => mul_neg _ _)
    rw [one_mul,one_mul,hds,hcd,mul_neg] at h
    have hh := TreeR.add_le_add_right (omegaRealTwo*SumR F (fun j => c j*d j)) h
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
    simp only [omegaHaarCompletion_pair_scale_right]
    exact TreeR.le_trans hh (TreeR.add_le_add hu hv)
  | sum _ _ ihf ihg =>
    obtain ⟨m,hm⟩ := ihf
    obtain ⟨r,hr⟩ := ihg
    refine ⟨m+r,fun n => ?_⟩
    simp only [omegaHaarCompletion_pair_add_right,SComplex.sumRL_add,left_distrib]
    exact TreeR.add_le_add (hm n) (hr n)

private theorem cl104_ones (n : TreeN) :
    SumR (p3gPrefix n) (fun _ => (𝟙 : TreeR QStar)) = TreeR.natR n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change 𝟙 + SumR (p3gPrefix n) (fun _ => (𝟙 : TreeR QStar)) = TreeR.natR (s n)
    rw [ih, ← TreeR.natR_one, ← TreeR.natR_add]
    rfl

private theorem cl104_dyad_no_band (p : N) (x y : TreeN → H p)
    (hxu : ∀ j, B p (x j) (x j) = 𝟙) (hxo : ∀ i j, i ≠ j → B p (x i) (x j) = 𝟘)
    (hyu : ∀ j, B p (y j) (y j) = 𝟙) (hyo : ∀ i j, i ≠ j → B p (y i) (y j) = 𝟘)
    (f : H p → H p) (hband : ∀ j, B p (y j) (f (x j)) = 𝟙) : ¬ Cl104Small p f := by
  intro hf
  obtain ⟨M,hM⟩ := cl104_dyad_total p x y hxu hxo hyu hyo hf
  obtain ⟨n,hn⟩ := TreeR.archimedean M
  have h := hM n
  rw [SComplex.sumRL_congr (p3gPrefix n) (fun j _ => hband j),cl104_ones] at h
  have hn0 : (𝟘 : TreeR QStar) ≤ TreeR.natR n := TreeR.ofQ_le_ofQ (TOField.natCast_nonneg n)
  have he : TreeR.natR n ≤ omegaRealTwo*TreeR.natR n := by
    change TreeR.natR n ≤ (𝟙+𝟙)*TreeR.natR n
    rw [right_distrib,one_mul]
    have hp := TreeR.add_le_add_left (TreeR.natR n) hn0
    rw [add_zero] at hp
    exact hp
  exact TreeR.not_lt_of_le (TreeR.le_trans he h) hn

private theorem cl104_lateral_adjoint_on (p : N) (g : FFLateralSite) (r : Bool)
    (x y : H p) : B p (L p g r x) y = B p x (L p g (!r) y) := by
  have h := ff_lateral_limit_pair p g r x (L p g (!r) y)
  have hi : L p g r (L p g (!r) y) = y := by
    cases r
    · exact ff_lateral_limit_inverse p g true y
    · exact ff_lateral_limit_inverse p g false y
  rw [hi] at h
  exact h

theorem cl104_lateral_forward_not_cut_expr (p : N) (g : FFLateralSite) (T : R181ResponseExpr) :
    L p g false ≠ E p T := by
  intro he
  have hadj : L p g true = E p (J T) := by
    funext y
    apply omegaHaarCompletion_pair_ext p
    intro x
    exact (cl104_lateral_adjoint_on p g false x y).symm.trans
      ((congrArg (fun z => B p z y) (congrFun he x)).trans (r181ResponseStar_pair p T x y))
  have h := cl104_cut_skew_small p T
  unfold Cl104Equivalent at h
  rw [← he, ← hadj] at h
  let x := fun j => ffLateralOut p g (s j)
  let y := fun j => ffLateralOut p g (s (s j))
  have hg := ff_buffer_arm_gram p g.node g.arity g.out
  exact cl104_dyad_no_band p x y (fun j => hg.1 (s j))
    (fun i j hij => hg.2 (s i) (s j) (fun hs => hij (List.cons.inj hs).2))
    (fun j => hg.1 (s (s j)))
    (fun i j hij => hg.2 (s (s i)) (s (s j)) (fun hs => hij (List.cons.inj (List.cons.inj hs).2).2))
    _ (cl104_lateral_skew_forward_band p g) h

theorem cl104_lateral_not_cut_expr (p : N) (g : FFLateralSite) (r : Bool) (T : R181ResponseExpr) :
    L p g r ≠ E p T := by
  cases r
  · exact cl104_lateral_forward_not_cut_expr p g T
  · intro he
    apply cl104_lateral_forward_not_cut_expr p g (J T)
    funext y
    apply omegaHaarCompletion_pair_ext p
    intro x
    exact (cl104_lateral_adjoint_on p g true x y).symm.trans
      ((congrArg (fun z => B p z y) (congrFun he x)).trans (r181ResponseStar_pair p T x y))

theorem cl104_lateral_not_primitive_word (p : N) (g : FFLateralSite)
    (r : Bool) (w : List OmegaHaarAnchorIndex) :
    L p g r ≠ p3psWord p w := by
  intro h
  apply cl104_lateral_not_cut_expr p g r (p3dkPrimitiveWordExpr (p3dnReverseWord w))
  funext x
  exact (congrFun h x).trans (p3ps_word_existing p w x)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_lateral_not_cut_expr
#print axioms LocalStar.Rootless.cl104_lateral_not_primitive_word
