import Rootless_Global.G610HaarAdjacentPlaneTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r168Residual (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) (a : TreeR QStar) :=
  omegaHaarCompletion_difference p A (omegaHaarCompletion_scale p a B)

theorem r168Residual_pair (p : OmegaNode TreeN.zero) (A B V : OmegaHaarNamedEnergyCompletion p) (a : TreeR QStar) :
    omegaHaarCompletion_pair p (r168Residual p A B a) V =
      omegaHaarCompletion_pair p A V + -(a * omegaHaarCompletion_pair p B V) := by
  unfold r168Residual
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]

theorem r168Residual_right_pair (p : OmegaNode TreeN.zero) (A B V : OmegaHaarNamedEnergyCompletion p) (a : TreeR QStar) :
    omegaHaarCompletion_pair p V (r168Residual p A B a) =
      omegaHaarCompletion_pair p V A + -(a * omegaHaarCompletion_pair p V B) := by
  unfold r168Residual
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem r168Residual_orthogonal (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (a m : TreeR QStar) (hAB : omegaHaarCompletion_pair p A B = a*m)
    (hBB : omegaHaarCompletion_pair p B B = m) :
    omegaHaarCompletion_pair p (r168Residual p A B a) B = 𝟘 := by
  rw [r168Residual_pair,hAB,hBB,add_neg_cancel]

theorem r168Residual_norm (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (a m : TreeR QStar) (hAA : omegaHaarCompletion_pair p A A = a)
    (hAB : omegaHaarCompletion_pair p A B = a*m) (hBB : omegaHaarCompletion_pair p B B = m) :
    omegaHaarCompletion_pair p (r168Residual p A B a) (r168Residual p A B a) = a*(𝟙 + -(a*m)) := by
  rw [r168Residual_right_pair,r168Residual_orthogonal p A B a m hAB hBB,mul_zero,neg_zero,add_zero,
    r168Residual_pair,hAA,omegaHaarCompletion_pair_comm p B A,hAB,← mul_neg]
  exact (calc a + a * -(a*m) = a*𝟙 + a * -(a*m) := congrArg (fun k => k + a * -(a*m)) (mul_one a).symm
              _ = a*(𝟙 + -(a*m)) := (left_distrib a 𝟙 (-(a*m))).symm)

theorem r168Diagonal_cross (p : OmegaNode TreeN.zero) (A B C D : OmegaHaarNamedEnergyCompletion p)
    (a z h : TreeR QStar) (hAC : omegaHaarCompletion_pair p A C = a*h)
    (hAD : omegaHaarCompletion_pair p A D = 𝟘) (hBC : omegaHaarCompletion_pair p B C = h)
    (hBD : omegaHaarCompletion_pair p B D = h*z) :
    omegaHaarCompletion_pair p B C = h ∧
    omegaHaarCompletion_pair p B (r168Residual p D C z) = 𝟘 ∧
    omegaHaarCompletion_pair p (r168Residual p A B a) C = 𝟘 ∧
    omegaHaarCompletion_pair p (r168Residual p A B a) (r168Residual p D C z) = -(a*(h*z)) := by
  have hXC : omegaHaarCompletion_pair p (r168Residual p A B a) C = 𝟘 := by
    rw [r168Residual_pair,hAC,hBC,add_neg_cancel]
  refine ⟨hBC,?_,hXC,?_⟩
  · rw [r168Residual_right_pair,hBD,hBC,mul_comm z h,add_neg_cancel]
  · rw [r168Residual_right_pair,hXC,mul_zero,neg_zero,add_zero,r168Residual_pair,hAD,hBD,zero_add]

theorem r168Marked_mode_pair_adjacent (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs) :
    omegaHaarCompletion_pair p (r165ShellMode p v c cs)
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) =
      (𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal ds) := by
  unfold r165ShellMode
  rw [r167MarkedShell_adjacent_pair p v c cs ds hc hd,
    r167MarkedShell_mode_coord_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv),
    r167MarkedShell_mode_coord_self p (omegaStep TreeN.zero v c) ds hd (v,c) (r167MarkedShell_incoming_mem v c ds)]

theorem r168Marked_diagonal_cross (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds) :
    let w := omegaStep TreeN.zero v c
    let x := omegaStep TreeN.zero w d
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let h := r164MarkedShellReciprocal ds
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let D := r164MarkedShellProjector p x es (r163EdgeUnit p (w,d))
    omegaHaarCompletion_pair p B C = h ∧
    omegaHaarCompletion_pair p B (r168Residual p D C z) = 𝟘 ∧
    omegaHaarCompletion_pair p (r168Residual p A B a) C = 𝟘 ∧
    omegaHaarCompletion_pair p (r168Residual p A B a) (r168Residual p D C z) = -(a*(h*z)) := by
  dsimp only
  exact r168Diagonal_cross p _ _ _ _ _ _ _
    (r167AdjacentPlane_first_first p v c d cs ds hc hd hv hm)
    (r167MarkedShell_twoStep_pair_zero p v c d cs es hc he (r163EdgeUnit p (v,c)) (r163EdgeUnit p (omegaStep TreeN.zero v c,d)))
    (r167MiddleShell_modes_pair p v c d ds hd hm)
    (r167AdjacentPlane_second_second p v c d ds es hd he hm)

theorem r168Marked_diagonal_source (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs) :
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    let X := r168Residual p A B a
    omegaHaarCompletion_pair p B B = m ∧ omegaHaarCompletion_pair p X B = 𝟘 ∧
      omegaHaarCompletion_pair p X X = a*(𝟙 + -(a*m)) := by
  dsimp only
  have hAA := r167MarkedShell_mode_pair_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv)
  have hBB := r167MarkedShell_mode_pair_self p (omegaStep TreeN.zero v c) ds hd (v,c) (r167MarkedShell_incoming_mem v c ds)
  have hAB := r168Marked_mode_pair_adjacent p v c cs ds hc hd hv
  exact ⟨hBB,r168Residual_orthogonal p _ _ _ _ hAB hBB,r168Residual_norm p _ _ _ _ hAA hAB hBB⟩

theorem r168Marked_diagonal_target (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs) :
    let C := r165ShellMode p v c cs
    let D := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    let Y := r168Residual p D C z
    omegaHaarCompletion_pair p C C = m ∧ omegaHaarCompletion_pair p Y C = 𝟘 ∧
      omegaHaarCompletion_pair p Y Y = z*(𝟙 + -(m*z)) := by
  dsimp only
  have hCC := r167MarkedShell_mode_pair_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv)
  have hDD := r167MarkedShell_mode_pair_self p (omegaStep TreeN.zero v c) ds hd (v,c) (r167MarkedShell_incoming_mem v c ds)
  have hCD := (omegaHaarCompletion_pair_comm p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) (r165ShellMode p v c cs)).trans
    (r168Marked_mode_pair_adjacent p v c cs ds hc hd hv)
  have hDC : omegaHaarCompletion_pair p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) (r165ShellMode p v c cs) =
      (𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal cs) := hCD.trans (mul_comm _ _)
  refine ⟨hCC,r168Residual_orthogonal p _ _ _ _ hDC hCC,?_⟩
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal cs) (𝟙 + -r164MarkedShellReciprocal ds)]
  exact r168Residual_norm p _ _ _ _ hDD hDC hCC

end Rootless
end LocalStar
