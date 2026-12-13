import Phase3_0051.LimitCoordinates
import Phase3_0050.GeometricElimination

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => omegaSelectedWordNode TreeN.zero o (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "H" => P3hPairSpace o b x ρ

def p3baArity (b n : TreeN) : TreeN := r248Arity (b+n)

def p3baProfileWeight (b : TreeN) (π : R248Word b) (n : TreeN) : QStar :=
  r249NormSq b (Word.depth π) * ((natCast (TreeN.succ b) * inv (natCast (r248Arity b))) * inv (natCast (p3baArity b n)))

local notation "q" => p3baArity b
local notation "v" => p3baProfileWeight b (x::ρ)

theorem p3ba_arity_succ (n : TreeN) : q (TreeN.succ n) = TreeN.succ (q n) := by
  unfold p3baArity r248Arity
  rw [TreeN.add_succ]

theorem p3ba_arity_mono (n m : TreeN) (h : TreeN.PathLE n m) : TreeN.PathLE (q n) (q m) :=
  TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.add_le_add_left b h))

theorem p3ba_arity_strict (n m : TreeN) (h : TreeN.PathLT n m) : TreeN.PathLT (q n) (q m) :=
  TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ (TreeN.add_lt_add_left b h))

theorem p3ba_profile_weight_pos (n : TreeN) : (𝟘 : QStar) < v n := by
  unfold p3baProfileWeight
  exact TOField.mul_pos (r249C_norm_pos b x ρ) (TOField.mul_pos
    (TOField.mul_pos (TOField.natCast_pos (TreeN.zero_lt_succ b))
      (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _))))
    (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _))))

theorem p3ba_root_stage_read (n j : TreeN) : r164EdgeCoord o (Y j) (t,q n) =
    if TreeN.PathLT n j then TreeR.ofQ (v j) else 𝟘 := by
  by_cases hn : TreeN.PathLT n j
  · rw [ite_eq_left hn]
    let c : Child (r248Arity (b+j)) := ⟨q n,p3ba_arity_strict b n j hn⟩
    have hb : TreeN.PathLE (r248Arity b) (q n) := by
      have he := p3ba_arity_mono b TreeN.zero n (TreeN.zero_le n)
      unfold p3baArity at he
      rw [TreeN.add_zero] at he
      exact he
    exact p3az_root_extra_edge o b (b+j) (TreeN.le_add b j) (x::ρ) c (TreeN.not_lt_of_le hb)
  · rw [ite_eq_right hn]
    exact p3az_root_omitted o b (b+j) (x::ρ) (q n)
      (TreeN.not_lt_of_le (p3ba_arity_mono b j n (TreeN.le_of_not_lt hn)))

def p3baRootProbe (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) : R174Vector o :=
  omegaHaarCompletion_difference o
    (r163EdgeUnit o (omegaSelectedWordNode TreeN.zero o π,p3baArity b n))
    (r163EdgeUnit o (omegaSelectedWordNode TreeN.zero o π,p3baArity b (TreeN.succ n)))

local notation "Z" => p3baRootProbe o b (x::ρ)

theorem p3ba_probe_read (n : TreeN) (X : R174Vector o) : E (Z n) X =
    r164EdgeCoord o X (t,q n) + -r164EdgeCoord o X (t,q (TreeN.succ n)) := by
  unfold p3baRootProbe r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm o (r163EdgeUnit o (t,q n)) X,
    omegaHaarCompletion_pair_comm o (r163EdgeUnit o (t,q (TreeN.succ n))) X]

theorem p3ba_probe_stage (n j : TreeN) : E (Z n) (Y j) =
    if j = TreeN.succ n then TreeR.ofQ (v j) else 𝟘 := by
  rw [p3ba_probe_read,p3ba_root_stage_read,p3ba_root_stage_read]
  rcases TreeN.lt_or_eq_or_gt j (TreeN.succ n) with hj | hj | hj
  · rw [ite_eq_right (TreeN.not_lt_of_le (TreeN.le_of_lt_succ hj)),
      ite_eq_right (TreeN.not_lt_of_le (TreeN.le_of_lt hj)),ite_eq_right (TreeN.ne_of_lt hj),neg_zero,add_zero]
  · subst j
    rw [ite_eq_left (TreeN.lt_succ_self n),ite_eq_right (TreeN.lt_irrefl _),ite_eq_left rfl,neg_zero,add_zero]
  · rw [ite_eq_left (TreeN.lt_trans (TreeN.lt_succ_self n) hj),ite_eq_left hj,
      ite_eq_right (Ne.symm (TreeN.ne_of_lt hj)),add_neg_cancel]

theorem p3ba_probe_unit (n i : TreeN) : E (Z n) (U i) =
    s i * ((if TreeN.succ i = TreeN.succ n then TreeR.ofQ (v (TreeN.succ i)) else 𝟘) +
      -(if i = TreeN.succ n then TreeR.ofQ (v i) else 𝟘)) := by
  unfold p3fUnitIncrement p3bPathIncrement
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right]
  change s i * (E (Z n) (Y (TreeN.succ i)) + -E (Z n) (Y i)) = _
  rw [p3ba_probe_stage,p3ba_probe_stage]

theorem p3ba_probe_pair (n : TreeN) (A : H) : E (Z n) (R A) =
    TreeR.ofQ (v (TreeN.succ n)) * (s n * E (U n) (R A) + -(s (TreeN.succ n) * E (U (TreeN.succ n)) (R A))) := by
  have hn : n ≠ TreeN.succ n := TreeN.ne_of_lt (TreeN.lt_succ_self n)
  have hs : ∀ i, i ≠ n → i ≠ TreeN.succ n → E (Z n) (U i) = 𝟘 := by
    intro i hi hj
    rw [p3ba_probe_unit,ite_eq_right (fun h => hi (TreeN.succ_injective h)),ite_eq_right hj,neg_zero,add_zero,mul_zero]
  rw [p3ay_two_probe_read o b x ρ (Z n) n (TreeN.succ n) hn hs A]
  have h0 : E (Z n) (U n) = s n * TreeR.ofQ (v (TreeN.succ n)) := by
    rw [p3ba_probe_unit,ite_eq_left rfl,ite_eq_right hn,neg_zero,add_zero]
  have h1 : E (Z n) (U (TreeN.succ n)) = -(s (TreeN.succ n) * TreeR.ofQ (v (TreeN.succ n))) := by
    rw [p3ba_probe_unit,ite_eq_right (fun h => hn (TreeN.succ_injective h).symm),ite_eq_left rfl,zero_add,mul_neg]
  rw [h0,h1,neg_mul,mul_comm (s n) (TreeR.ofQ (v (TreeN.succ n))),
    mul_comm (s (TreeN.succ n)) (TreeR.ofQ (v (TreeN.succ n))),mul_assoc,mul_assoc,← mul_neg,← left_distrib]

theorem p3ba_probe_tail_step (F : List (OmegaOrientedEdge TreeN.zero)) (A : H) (hF : r178FiniteSupported o F (R A))
    (n : TreeN) (hn : TreeN.PathLE (ArityEmbedding.bound (mapL Prod.snd F)) n) :
    s n * E (U n) (R A) = s (TreeN.succ n) * E (U (TreeN.succ n)) (R A) := by
  have hq : TreeN.PathLE n (q n) := by
    apply TreeN.le_trans _ (TreeN.le_succ _)
    apply TreeN.le_trans _ (TreeN.le_succ _)
    change TreeN.PathLE n (b+n)
    rw [TreeN.add_comm b n]
    exact TreeN.le_add n b
  have h0 := p3az_root_support_bound o t F (R A) hF (q n) (TreeN.le_trans hn hq)
  have h1 := p3az_root_support_bound o t F (R A) hF (q (TreeN.succ n))
    (TreeN.le_trans (TreeN.le_trans hn hq) (p3ba_arity_mono b n (TreeN.succ n) (TreeN.le_succ n)))
  have hz := p3ba_probe_read o b x ρ n (R A)
  rw [h0,h1,neg_zero,add_zero,p3ba_probe_pair] at hz
  exact CRing.eq_of_add_neg_eq_zero (p3az_rational_scalar_cancel _ (LocalStar.ne_zero_of_pos (p3ba_profile_weight_pos b x ρ (TreeN.succ n))) _ hz)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3baArity
#print axioms LocalStar.Rootless.p3baProfileWeight
#print axioms LocalStar.Rootless.p3ba_arity_succ
#print axioms LocalStar.Rootless.p3ba_arity_mono
#print axioms LocalStar.Rootless.p3ba_arity_strict
#print axioms LocalStar.Rootless.p3ba_profile_weight_pos
#print axioms LocalStar.Rootless.p3ba_root_stage_read
#print axioms LocalStar.Rootless.p3baRootProbe
#print axioms LocalStar.Rootless.p3ba_probe_read
#print axioms LocalStar.Rootless.p3ba_probe_stage
#print axioms LocalStar.Rootless.p3ba_probe_unit
#print axioms LocalStar.Rootless.p3ba_probe_pair
#print axioms LocalStar.Rootless.p3ba_probe_tail_step
