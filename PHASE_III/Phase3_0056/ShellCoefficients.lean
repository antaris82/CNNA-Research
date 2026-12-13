import Phase3_0055.ShellCoupling
set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem p3bf_gap_alg_cert : polyCheck (((PE.var TreeN.zero) * ((PE.var (TreeN.succ TreeN.zero)) + (-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) + (-((PE.var TreeN.zero) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) ((PE.var TreeN.zero) * ((PE.var (TreeN.succ TreeN.zero)) + (-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem p3bf_gap_alg (C u v z : QStar) : ((C * (u + (-z))) + (-(C * (v + (-z))))) = (C * (u + (-v))) :=
  polyCheck_sound (ρ := lookup [C,u,v,z]) p3bf_gap_alg_cert

private theorem p3bf_square_factor_alg_cert : polyCheck ((((PE.var TreeN.zero) * (PE.var TreeN.zero)) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) * ((((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero))) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) * (((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero))) * (((PE.var TreeN.zero) * (-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) * ((PE.var TreeN.zero) * (-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))) = true := by decide +kernel
private theorem p3bf_square_factor_alg (C h m im iq ir : QStar) : (((C * C) * (im * iq)) * (((h * h) * (m * iq)) * (ir * ir))) = ((im * m) * ((h * h) * ((C * (-(iq * ir))) * (C * (-(iq * ir)))))) :=
  polyCheck_sound (ρ := lookup [C,h,m,im,iq,ir]) p3bf_square_factor_alg_cert

private theorem p3bf_square_reorder_cert : polyCheck (((PE.var TreeN.zero) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) * ((PE.var TreeN.zero) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) (((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero))) * (((PE.var TreeN.zero) * (PE.var TreeN.zero)) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem p3bf_square_reorder (h s z : TreeR QStar) : ((h * (s * z)) * (h * (s * z))) = ((s * s) * ((h * h) * (z * z))) :=
  polyCheck_sound (ρ := lookup [h,s,z]) p3bf_square_reorder_cert

def p3bfShellSquare (d : TreeN) : QStar :=
  (eps (K := QStar) TreeN.one * eps TreeN.one) * (r249M d * inv (r249P d)) *
    (inv (r249P (TreeN.succ d)) * inv (r249P (TreeN.succ d)))

theorem p3bf_shell_half (c : TreeN) :
    (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal [c] = TreeR.ofQ (eps (K := QStar) TreeN.one) := by
  change (𝟙 : TreeR QStar) + -TreeR.ofQ (eps (K := QStar) TreeN.one) = TreeR.ofQ (eps (K := QStar) TreeN.one)
  rw [← r165Half_add,add_assoc,add_neg_cancel,add_zero]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => OmegaHaarAnchorIndex.root (r249Deep o b b (x::ρ))
local notation "C" => p3bbProfileC b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)

theorem p3bf_stage_root_edge (n : TreeN) (c : Child (r248Arity b)) :
    r164EdgeCoord o (p3dStage o b (x::ρ) n) (t,c.idx) =
      TreeR.ofQ (C * (inv (r249P (b+n)) + -inv (r249P b))) := by
  have he := p3az_pure_edge_closed o b (b+n) (TreeN.le_add b n) (x::ρ) [] c
  change r164EdgeCoord o (p3dStage o b (x::ρ) n) (t,c.idx) = TreeR.ofQ
    (r249NormSq b (Word.depth (x::ρ)) * ((r249M b * inv (r249P b)) *
      (inv (r249P (b+n))*𝟙 + -(inv (r249P b)*𝟙)))) at he
  rw [mul_one,mul_one,← mul_assoc] at he
  exact he

theorem p3bf_unit_root_edge (n : TreeN) (c : Child (r248Arity b)) :
    r164EdgeCoord o (U n) (t,c.idx) = s n *
      TreeR.ofQ (C * (inv (r249P (b+TreeN.succ n)) + -inv (r249P (b+n)))) := by
  rw [p3ax_unit_edge_read o b x ρ n (t,c.idx),p3bf_stage_root_edge o b x ρ (TreeN.succ n) c,
    p3bf_stage_root_edge o b x ρ n c,← TreeR.ofQ_neg,← TreeR.ofQ_add,p3bf_gap_alg]

theorem p3bf_shell_coefficient_square (n : TreeN) (c : Child (r248Arity b)) :
    E (U n) (r165ShellMode o t c.idx [c.idx]) * E (U n) (r165ShellMode o t c.idx [c.idx]) =
      TreeR.ofQ (p3bfShellSquare (b+n)) := by
  let d := b+n
  let m := r249M d
  let q := r249P d
  let r := r249P (TreeN.succ d)
  let h : QStar := eps TreeN.one
  have hm : m ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) d
  have hq : q ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) (TreeN.succ d)
  have hr : r ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) (TreeN.succ (TreeN.succ d))
  have hnext : b+TreeN.succ n = TreeN.succ d := TreeN.add_succ b n
  have hg := p3bb_inv_consecutive q r hq hr rfl
  have hd := p3bb_inv_consecutive m q hm hq rfl
  have hn := p3f_unit_scale_certificate b x ρ n
  rw [p3bb_increment_factor,hnext] at hn
  change (s n * s n) * TreeR.ofQ ((C*C)*(inv m + -inv q)) = 𝟙 at hn
  rw [hd] at hn
  have hf := p3bf_square_factor_alg C h m (inv m) (inv q) (inv r)
  rw [inv_mul_cancel' hm,one_mul] at hf
  rw [p3be_unit_shell_pair o b x ρ n c.idx,p3bf_shell_half,p3bf_unit_root_edge o b x ρ n c,hnext]
  change (TreeR.ofQ h * (s n * TreeR.ofQ (C*(inv r + -inv q)))) *
    (TreeR.ofQ h * (s n * TreeR.ofQ (C*(inv r + -inv q)))) = TreeR.ofQ (p3bfShellSquare d)
  rw [← LocalStar.neg_sub_eq (inv q) (inv r),hg,p3bf_square_reorder,
    ← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← hf,TreeR.ofQ_mul,← mul_assoc,hn,one_mul] <;> rfl

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bfShellSquare
#print axioms LocalStar.Rootless.p3bf_shell_half
#print axioms LocalStar.Rootless.p3bf_stage_root_edge
#print axioms LocalStar.Rootless.p3bf_unit_root_edge
#print axioms LocalStar.Rootless.p3bf_shell_coefficient_square
