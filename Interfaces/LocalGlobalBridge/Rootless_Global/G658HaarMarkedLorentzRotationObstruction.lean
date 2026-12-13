import Rootless_Global.G657HaarHolonomyLieOperatorConnection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r176Marked_twisted_rotation_obstruction (p v : OmegaNode TreeN.zero) (c : TreeN)
    (cs ds : List TreeN) (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds)) :
    let P := r164MarkedShellProjector p v cs
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let m := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal ds
    ∃ r s : R175Scalar, 𝟘 < r ∧ 𝟘 < s ∧
      let U := omegaHaarCompletion_scale p r A
      let V := omegaHaarCompletion_scale p s (r168Residual p B A m)
      r170OrthonormalFrame p U V ∧ P U=U ∧ P V=omegaHaarCompletion_zero p ∧
      r176TwistedPair p (r165ProjectorReflection p P) U U=𝟙 ∧
      r176TwistedPair p (r165ProjectorReflection p P) V V= -𝟙 ∧
      ¬ r176TwistedSkew p (r165ProjectorReflection p P) (r175SimpleAction p U V) := by
  dsimp only
  let P := r164MarkedShellProjector p v cs
  let A := r165ShellMode p v c cs
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  let m := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal ds
  have hP : R165SelfAdjoint p P := r164MarkedShellProjector_selfAdjoint p v cs
  have hA : P A=A := r164MarkedShellProjector_idem p v cs hc _
  have hB : P B=omegaHaarCompletion_scale p m A := by
    unfold P B
    rw [r176MarkedShell_reverse_transfer p v c cs ds hc hd,
      r167MarkedShell_mode_coord_self p (omegaStep TreeN.zero v c) ds hd (v,c)
        (r167MarkedShell_incoming_mem v c ds)] <;> rfl
  have hZ : P (r168Residual p B A m)=omegaHaarCompletion_zero p := by
    unfold r168Residual
    rw [r165SelfAdjoint_difference p P hP,r165SelfAdjoint_scale p P hP,hA,hB]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  obtain ⟨r,hr,hrn⟩ := r174NormalizeWeight_exists cs hb
  obtain ⟨s,hs,hsn⟩ := r174NormalizeResidual_exists cs ds hm
  obtain ⟨hAA,hZA,hZZ⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  let U := omegaHaarCompletion_scale p r A
  let V := omegaHaarCompletion_scale p s (r168Residual p B A m)
  have hF : r170OrthonormalFrame p U V := r170NormalizeFrame p A _ _ _ r s hAA hZZ hZA hrn hsn
  have hU : P U=U := by
    unfold U
    rw [r165SelfAdjoint_scale p P hP,hA]
  have hV : P V=omegaHaarCompletion_zero p := by
    unfold V
    rw [r165SelfAdjoint_scale p P hP,hZ,omegaHaarCompletion_scale_zeroVector]
  exact ⟨r,s,hr,hs,hF,hU,hV,(r176Reflection_pair_image p P U U hU).trans hF.1,
    (r176Reflection_pair_kernel p P V V hV).trans (congrArg (fun x : R175Scalar => -x) hF.2.1),
    r176TwistedSimple_not_skew p P U V hF hU hV⟩

end Rootless
end LocalStar
