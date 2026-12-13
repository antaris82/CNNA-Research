import Phase3_0008.PairSpace
import Rootless_Global.G668HaarSectorFiniteSupportObstruction
import Rootless_Global.G706HaarRegionalBoundaryObstruction
import Rootless_Global.G599MarkedShellCliffordPlane

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)

theorem p3ax_unit_not_finite_supported (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) :
    ¬ r178FiniteSupported o F (p3fUnitIncrement o b (x::ρ) n) := by
  intro hF
  have hf := p3f_unit_projector_fixed o b (x::ρ) (TreeN.succ n) n (TreeN.lt_succ_self n)
  have hz := r178Sector_finite_fixed_zero o (r249Deep o b (b+TreeN.succ n) (x::ρ)) F _ hF hf
  have he := p3f_unit_increment_self o b x ρ n
  rw [hz,omegaHaarCompletion_pair_zero_left] at he
  exact TreeR.zero_ne_one he

theorem p3ax_unit_edge_read (n : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    r164EdgeCoord o (p3fUnitIncrement o b (x::ρ) n) e = p3fUnitScale b (x::ρ) n *
      (r164EdgeCoord o (p3bPathProjection o b (b+TreeN.succ n) (x::ρ)) e +
        -r164EdgeCoord o (p3bPathProjection o b (b+n) (x::ρ)) e) := by
  unfold r164EdgeCoord p3fUnitIncrement p3bPathIncrement
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_left]

theorem p3ax_unit_edge_omitted (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (h0 : r185OmitRegion e (r249Deep o b (b+n) (x::ρ)))
    (h1 : r185OmitRegion e (r249Deep o b (b+TreeN.succ n) (x::ρ))) :
    r164EdgeCoord o (p3fUnitIncrement o b (x::ρ) n) e = 𝟘 := by
  have hz (d : TreeN) (hd : r185OmitRegion e (r249Deep o b d (x::ρ))) :
      r164EdgeCoord o (p3bPathProjection o b d (x::ρ)) e = 𝟘 := by
    rw [r164EdgeCoord_drop]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero o _ _ e hd
  rw [p3ax_unit_edge_read,hz _ h1,hz _ h0,neg_zero,add_zero,mul_zero]

theorem p3ax_pair_orthogonal_of_units (Z : R174Vector o)
    (hZ : ∀ i, omegaHaarCompletion_pair o Z (p3fUnitIncrement o b (x::ρ) i) = 𝟘)
    (A : P3hPairSpace o b x ρ) :
    omegaHaarCompletion_pair o Z (p3hPairRealize o b x ρ A) = 𝟘 := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_pair o Z (p3gBlockLimit o b x ρ D) = 𝟘
    apply p3f_pair_zero_of_strong_limit o (p3gBlockPartial o b (x::ρ) D) _ Z (p3g_block_limit_converges o b x ρ D)
    intro n
    unfold p3gBlockPartial p3gPartial
    rw [p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_eq_zero
    intro i hi
    rw [hZ i,mul_zero]

theorem p3ax_pair_edge_omitted (e : OmegaOrientedEdge TreeN.zero)
    (he : ∀ n, r185OmitRegion e (r249Deep o b (b+n) (x::ρ)))
    (A : P3hPairSpace o b x ρ) : r164EdgeCoord o (p3hPairRealize o b x ρ A) e = 𝟘 := by
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_comm]
  apply p3ax_pair_orthogonal_of_units o b x ρ
  intro i
  rw [omegaHaarCompletion_pair_comm]
  exact p3ax_unit_edge_omitted o b x ρ i e (he i) (he (TreeN.succ i))

theorem p3ax_pair_incoming_zero (A : P3hPairSpace o b x ρ) :
    r164EdgeCoord o (p3hPairRealize o b x ρ A)
      (omegaParent TreeN.zero (r249Deep o b b (x::ρ)).root,omegaIncoming TreeN.zero (r249Deep o b b (x::ρ)).root) = 𝟘 := by
  apply p3ax_pair_edge_omitted o b x ρ
  intro n
  exact r185OmitRegion_incoming (r249Deep o b (b+n) (x::ρ))

end

theorem p3ax_shell_incoming (o t : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN)
    (hc : NodupL cs) (hm : InL c cs) :
    r164EdgeCoord o (r165ShellMode o t c cs) (omegaParent TreeN.zero t,omegaIncoming TreeN.zero t) = r164MarkedShellReciprocal cs := by
  let e : OmegaOrientedEdge TreeN.zero := (omegaParent TreeN.zero t,omegaIncoming TreeN.zero t)
  let f : OmegaOrientedEdge TreeN.zero := (t,c)
  have hne : e ≠ f := fun h => omega_parent_ne_self TreeN.zero t (congrArg Prod.fst h)
  have he : InL e (r164MarkedShellEdges t cs) := Or.inl rfl
  have hf : InL f (r164MarkedShellEdges t cs) := Or.inr (inL_mapL (fun a => (t,a)) hm)
  have hsignE : r164MarkedShellSign t e = -𝟙 := by
    unfold r164MarkedShellSign
    rw [ite_eq_left (show e = (omegaParent TreeN.zero t,omegaIncoming TreeN.zero t) from rfl)]
  have hsignF : r164MarkedShellSign t f = 𝟙 := by
    unfold r164MarkedShellSign
    rw [ite_eq_right (show f ≠ (omegaParent TreeN.zero t,omegaIncoming TreeN.zero t) from Ne.symm hne)]
  have hn : omegaHaarCompletion_pair o (r163EdgeUnit o f)
      (r164ShellNormal o (r164MarkedShellEdges t cs) (r164MarkedShellSign t)) = 𝟙 := by
    rw [omegaHaarCompletion_pair_comm]
    change r164EdgeCoord o (r164ShellNormal o (r164MarkedShellEdges t cs) (r164MarkedShellSign t)) f = 𝟙
    unfold r164ShellNormal
    rw [r164EdgeSum_coord_in o _ (r164MarkedShell_nodup t cs hc) _ f hf,hsignF]
  change r164EdgeCoord o (r164ShellProjection o (r164MarkedShellEdges t cs) (r164MarkedShellSign t)
    (r164MarkedShellReciprocal cs) (r163EdgeUnit o f)) e = _
  rw [r164ShellProjection_coord_in o _ (r164MarkedShell_nodup t cs hc) _ _ _ e he,hn,hsignE]
  have hz : r164EdgeCoord o (r163EdgeUnit o f) e = 𝟘 := r163EdgeUnit_pair_distinct o f e hne
  rw [hz,mul_one,mul_neg,mul_one,neg_neg,zero_add]

theorem p3ax_shell_at_pair_root_not_realized (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : TreeN) (cs : List TreeN) (hc : NodupL cs) (hm : InL c cs) :
    ¬ p3hRealized o b x ρ (r165ShellMode o (r249Deep o b b (x::ρ)).root c cs) := by
  intro hr
  obtain ⟨A,hA⟩ := (p3h_pair_realize_image o b x ρ _).mpr hr
  have hz := p3ax_pair_incoming_zero o b x ρ A
  rw [hA,p3ax_shell_incoming o _ c cs hc hm] at hz
  have hn := r164MarkedShell_normalizes (r249Deep o b b (x::ρ)).root cs
  rw [hz,zero_mul] at hn
  exact TreeR.zero_ne_one hn

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ax_unit_not_finite_supported
#print axioms LocalStar.Rootless.p3ax_unit_edge_read
#print axioms LocalStar.Rootless.p3ax_unit_edge_omitted
#print axioms LocalStar.Rootless.p3ax_pair_orthogonal_of_units
#print axioms LocalStar.Rootless.p3ax_pair_edge_omitted
#print axioms LocalStar.Rootless.p3ax_pair_incoming_zero
#print axioms LocalStar.Rootless.p3ax_shell_incoming
#print axioms LocalStar.Rootless.p3ax_shell_at_pair_root_not_realized
