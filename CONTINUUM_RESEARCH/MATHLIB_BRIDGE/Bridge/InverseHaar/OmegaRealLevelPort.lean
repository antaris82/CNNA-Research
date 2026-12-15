import Bridge.InverseHaar.OmegaRealIntertwining
import Bridge.FiniteIndexPort
import Mathlib.Data.Fintype.BigOperators
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaRealLevelPort.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaRealLevelPort.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.InverseHaar

open LocalStar LocalStar.Rootless

noncomputable section

local instance (q : TreeN) : Fintype (Child q) := p96ChildFintype q

private theorem p96_count_length (q : TreeN) : count q = IndexPort.count q := by
  induction q with
  | nil => rfl
  | cons c q ih => change count q + 1 = IndexPort.count q + 1; rw [ih]

private theorem p96_child_card (q : TreeN) : Fintype.card (Child q) = count q := by
  let e : Child q ≃ Fin (IndexPort.count q) :=
    ⟨IndexPort.encode,IndexPort.decode,IndexPort.decode_encode,IndexPort.encode_decode⟩
  rw [Fintype.card_congr e,Fintype.card_fin,p96_count_length]

private theorem p96_depth_length {α : Type} (w : Word α) : count (Word.depth w) = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih => change count (Word.depth w) + 1 = w.length + 1; rw [ih]

abbrev p96Level (b : TreeN) (i : p96ModeIndex b) := i.1.length

private def p96LevelProduct (b : TreeN) (n : ℕ) :
    {i : p96ModeIndex b // p96Level b i = n} ≃
      List.Vector (Child (p96Q b)) n × Child (TreeN.succ b) where
  toFun i := (⟨i.val.1,i.property⟩,i.val.2)
  invFun v := ⟨(v.1.val,v.2),v.1.property⟩
  left_inv := fun _ => rfl
  right_inv := fun v => by rcases v with ⟨⟨w,hw⟩,j⟩; rfl

private def p96LevelFin (b : TreeN) (n : ℕ) :
    {i : p96ModeIndex b // p96Level b i = n} ≃ Fin ((count (p96Q b) - 1) * count (p96Q b) ^ n) :=
  (p96LevelProduct b n).trans (Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,card_vector,p96_child_card,p96_child_card,Fintype.card_fin]
    change count (p96Q b) ^ n * (count b + 1) =
      (count b + 1 + 1 - 1) * count (p96Q b) ^ n
    rw [Nat.add_sub_cancel,Nat.mul_comm]))

def p96ModePort (b : TreeN) : Mode (count (p96Q b)) ≃ p96ModeIndex b :=
  (Equiv.sigmaCongrRight (fun n => (p96LevelFin b n).symm)).trans (Equiv.sigmaFiberEquiv (p96Level b))

theorem p96_mode_port_level (b : TreeN) (i : Mode (count (p96Q b))) :
    count (Word.depth (p96ModePort b i).1) = i.1 := by
  rw [p96_depth_length]
  exact ((p96LevelFin b i.1).symm i.2).property

def p96GradedBasis (b : TreeN) : HilbertBasis (Mode (count (p96Q b))) ℝ (p96H b) := by
  letI : CompleteSpace (p96H b) := isClosed_closure.completeSpace_coe
  apply HilbertBasis.mk ((p96_actual_orthonormal b).comp (p96ModePort b) (p96ModePort b).injective)
  rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  exact p96_actual_basis_dense b

theorem p96_graded_basis_apply (b : TreeN) (i : Mode (count (p96Q b))) :
    p96GradedBasis b i = p96ONVector b (p96ModePort b i) := by
  let : CompleteSpace (p96H b) := isClosed_closure.completeSpace_coe
  exact congrFun (HilbertBasis.coe_mk _ _) i

theorem p96_grade_inverse_eigen (b : TreeN) (i : Mode (count (p96Q b))) :
    p96Inverse b (p96GradedBasis b i) =
      inverseValue (count (p96Q b)) i.1 • p96GradedBasis b i := by
  rw [p96_graded_basis_apply,← p96_mode_port_level b i]
  exact p96_fibre_inverse_eigen b _ _ (p96FibreONB b _ _).property

theorem p96_inverse_eq_integrated (b : TreeN) (hq : 1 < count (p96Q b)) :
    p96Inverse b = hilbertInverse (count (p96Q b)) hq (p96GradedBasis b) := by
  apply hilbertInverse_unique
  exact p96_grade_inverse_eigen b

theorem p96_actual_inverse_compact (b : TreeN) (hq : 1 < count (p96Q b)) :
    IsCompactOperator (p96Inverse b) := by
  rw [p96_inverse_eq_integrated b hq]
  exact hilbertInverse_compact _ _ _

theorem p96_graded_energy_graph (b : TreeN) (hq : 1 < count (p96Q b)) (x y : p96H b) :
    p96EnergyGraph b x y ↔
      ∀ i, (p96GradedBasis b).repr y i =
        eig (count (p96Q b) : ℝ) i.1 * (p96GradedBasis b).repr x i := by
  rw [p96_energy_graph_iff_inverse,p96_inverse_eq_integrated b hq]
  constructor
  · intro h i
    have hc := congrArg (fun z : p96H b => (p96GradedBasis b).repr z i) h
    rw [hilbertInverse_coeff] at hc
    have hq' : (1 : ℝ) < (count (p96Q b) : ℝ) := by exact_mod_cast hq
    rw [← hc,inverseValue,← mul_assoc,mul_inv_cancel₀ (ne_of_gt (eig_pos hq' _)),one_mul]
  · intro h
    apply (p96GradedBasis b).repr.injective
    ext i
    rw [hilbertInverse_coeff,h,inverseValue,← mul_assoc]
    have hq' : (1 : ℝ) < (count (p96Q b) : ℝ) := by exact_mod_cast hq
    rw [inv_mul_cancel₀ (ne_of_gt (eig_pos hq' _)),one_mul]

theorem p96_graded_operator_domain (b : TreeN) (hq : 1 < count (p96Q b)) (x : p96H b) :
    (∃ y, p96EnergyGraph b x y) ↔ OperatorDomain (count (p96Q b)) ((p96GradedBasis b).repr x) := by
  constructor
  · rintro ⟨y,hy⟩
    have hc := (p96_graded_energy_graph b hq x y).mp hy
    change Memℓp (fun i => eig (count (p96Q b) : ℝ) i.1 * (p96GradedBasis b).repr x i) 2
    simpa only [← hc] using lp.memℓp ((p96GradedBasis b).repr y)
  · intro h
    let y := (p96GradedBasis b).repr.symm (energyCoeff _ _ h)
    refine ⟨y,(p96_graded_energy_graph b hq x y).mpr ?_⟩
    intro i
    change (p96GradedBasis b).repr ((p96GradedBasis b).repr.symm (energyCoeff _ _ h)) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl

theorem p96_inverse_basis_squares (b : TreeN) (hq : 1 < count (p96Q b)) :
    HasSum (fun i => ‖p96Inverse b (p96GradedBasis b i)‖ ^ 2)
      ((count (p96Q b) : ℝ) / ((count (p96Q b) : ℝ) - 1) ^ 2) := by
  rw [p96_inverse_eq_integrated b hq]
  exact hilbertInverse_squares_hasSum _ _ _

theorem p96_inverse_basis_norms_not_summable (b : TreeN) (hq : 1 < count (p96Q b)) :
    ¬ Summable (fun i => ‖p96Inverse b (p96GradedBasis b i)‖) := by
  rw [p96_inverse_eq_integrated b hq]
  exact hilbertInverse_norms_not_summable _ _ _


end

end CNNAComparison.InverseHaar
