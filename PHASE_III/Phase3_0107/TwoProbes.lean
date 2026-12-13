import Rootless_Global.G613HaarRationalTransportLaws
import Rootless_Global.G685HaarGeneratedResponseAlgebra

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy PolyId

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => r164EdgeCoord p
local notation "sc" => omegaHaarCompletion_scale p
local notation "ad" => omegaHaarCompletion_add p
local notation "sub" => omegaHaarCompletion_difference p

theorem cnnaTwo_fixed_response_component (U : R181ResponseExpr) (X Y : H) :
    sub (r181ResponseEval p U (ad X Y)) (r181ResponseEval p U Y) = r181ResponseEval p U X := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [r181ResponseEval_add,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right,add_assoc,add_neg_cancel,add_zero]

theorem cnnaTwo_disjoint_bilinear (e f : OmegaOrientedEdge TreeN.zero) (hne : f ≠ e) :
    B (r163EdgeUnit p e) (r163EdgeUnit p f) = 𝟘 :=
  r163EdgeUnit_pair_distinct p e f hne

def cnnaTwoInput (e f : OmegaOrientedEdge TreeN.zero) (s t : TreeR QStar) : H :=
  ad (sc s (r163EdgeUnit p e)) (sc t (r163EdgeUnit p f))

def cnnaTwoCell (v : OmegaNode TreeN.zero) (cs : List TreeN) (X : H) : H :=
  r165ProjectorReflection p (r164EdgeProjection p (r164MarkedShellEdges v cs))
    (r165ProjectorReflection p (r164MarkedShellProjector p v cs) X)

private theorem cnnaTwo_input_coord (v : OmegaNode TreeN.zero) (c d : TreeN) (hne : c ≠ d)
    (s t : TreeR QStar) (j : TreeN) :
    E (cnnaTwoInput p (v,c) (v,d) s t) (v,j) =
      (if j = c then s else 𝟘) + (if j = d then t else 𝟘) := by
  unfold cnnaTwoInput r164EdgeCoord
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left]
  by_cases hc : j = c
  · subst j
    rw [r163EdgeUnit_pair_self,r163EdgeUnit_pair_distinct p (v,d) (v,c) (fun h => hne (congrArg Prod.snd h)),
      mul_zero,mul_one,ite_eq_left rfl,ite_eq_right hne]
  · by_cases hd : j = d
    · subst j
      rw [r163EdgeUnit_pair_self,r163EdgeUnit_pair_distinct p (v,c) (v,d) (fun h => hc (congrArg Prod.snd h)),
        mul_zero,mul_one,ite_eq_left rfl,ite_eq_right hc]
    · rw [r163EdgeUnit_pair_distinct p (v,c) (v,j) (fun h => hc (congrArg Prod.snd h)),
        r163EdgeUnit_pair_distinct p (v,d) (v,j) (fun h => hd (congrArg Prod.snd h)),
        mul_zero,mul_zero,ite_eq_right hc,ite_eq_right hd]

private def X : PE := PE.var TreeN.zero
private def Y : PE := PE.var TreeN.one
private def R : PE := PE.var TreeN.two
private def S : PE := PE.var (TreeN.succ TreeN.two)
private theorem cnnaTwo_cell_alg_cert :
    polyCheck (S*(X + -(R*(X+Y))) + -X) ((S + -PE.one + -(S*R))*X + -(S*R*Y)) = true := by decide +kernel

theorem cnnaTwo_cell_first (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (c d : TreeN) (hcd : c ≠ d) (he : InL c cs) (hf : InL d cs)
    (s t : TreeR QStar) :
    E (cnnaTwoCell p v cs (cnnaTwoInput p (v,c) (v,d) s t)) (v,c) =
      (𝟙 + -(omegaRealTwo*r164MarkedShellReciprocal cs))*s + -(omegaRealTwo*r164MarkedShellReciprocal cs*t) := by
  let F := r164MarkedShellEdges v cs
  let X0 := cnnaTwoInput p (v,c) (v,d) s t
  let N := r164ShellNormal p F (r164MarkedShellSign v)
  let A := r164MarkedShellProjector p v cs
  let Y0 := r165ProjectorReflection p A X0
  have hn := r164MarkedShell_nodup v cs hc
  have hm : InL (v,c) F := r167MarkedShell_outgoing_mem v c cs he
  have hm' : InL (v,d) F := r167MarkedShell_outgoing_mem v d cs hf
  have hN : B X0 N = s+t := by
    change B (ad (sc s (r163EdgeUnit p (v,c))) (sc t (r163EdgeUnit p (v,d)))) N = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_comm p (r163EdgeUnit p (v,c)) N,
      omegaHaarCompletion_pair_comm p (r163EdgeUnit p (v,d)) N]
    change s*E N (v,c)+t*E N (v,d)=_
    rw [show E N (v,c) = r164MarkedShellSign v (v,c) from r164EdgeSum_coord_in p F hn _ _ hm,
      show E N (v,d) = r164MarkedShellSign v (v,d) from r164EdgeSum_coord_in p F hn _ _ hm',
      r167MarkedShell_outgoing_sign,r167MarkedShell_outgoing_sign,mul_one,mul_one]
  have hx : E X0 (v,c) = s := by
    change E (cnnaTwoInput p (v,c) (v,d) s t) (v,c) = _
    rw [cnnaTwo_input_coord p v c d hcd,ite_eq_left rfl,ite_eq_right hcd,add_zero]
  have hp : E (A X0) (v,c) = s + -(r164MarkedShellReciprocal cs*(s+t)) := by
    change E (r164ShellProjection p F (r164MarkedShellSign v) (r164MarkedShellReciprocal cs) X0) (v,c) = _
    rw [r164ShellProjection_coord_in p F hn _ _ _ _ hm,hN,hx,r167MarkedShell_outgoing_sign,mul_one]
  have hRead (D : R165Endo p) (Z : H) :
      E (r165ProjectorReflection p D Z) (v,c) = omegaRealTwo*E (D Z) (v,c) + -(E Z (v,c)) := by
    unfold r165ProjectorReflection r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  have hY : E Y0 (v,c) = omegaRealTwo*E (A X0) (v,c) + -(E X0 (v,c)) := hRead A X0
  have hFix : E (r164EdgeProjection p F Y0) (v,c) = E Y0 (v,c) :=
    r164EdgeSum_coord_in p F hn _ _ hm
  change E (r165ProjectorReflection p (r164EdgeProjection p F) Y0) (v,c) = _
  rw [hRead,hFix,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero,hY,hp,hx]
  have htwo : omegaRealTwo + -(𝟙 : TreeR QStar) = 𝟙 := by
    unfold omegaRealTwo
    rw [add_assoc,add_neg_cancel,add_zero]
  have h := polyCheck_sound (lookup [s,t,r164MarkedShellReciprocal cs,omegaRealTwo]) cnnaTwo_cell_alg_cert
  change omegaRealTwo*(s + -(r164MarkedShellReciprocal cs*(s+t))) + -s =
    (omegaRealTwo + -𝟙 + -(omegaRealTwo*r164MarkedShellReciprocal cs))*s + -(omegaRealTwo*r164MarkedShellReciprocal cs*t) at h
  rw [htwo] at h
  exact h

theorem cnnaTwo_cell_second (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (c d : TreeN) (hcd : c ≠ d) (he : InL c cs) (hf : InL d cs)
    (s t : TreeR QStar) :
    E (cnnaTwoCell p v cs (cnnaTwoInput p (v,c) (v,d) s t)) (v,d) =
      (𝟙 + -(omegaRealTwo*r164MarkedShellReciprocal cs))*t + -(omegaRealTwo*r164MarkedShellReciprocal cs*s) := by
  have hh : cnnaTwoInput p (v,c) (v,d) s t = cnnaTwoInput p (v,d) (v,c) t s :=
    omegaHaarCompletion_add_comm p _ _
  rw [hh]
  exact cnnaTwo_cell_first p v cs hc d c (fun h => hcd h.symm) hf he t s

theorem cnnaTwo_cell_four (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (c d : TreeN) (hcd : c ≠ d) (he : InL c cs) (hf : InL d cs)
    (h4 : countL cs = TreeN.succ (TreeN.succ TreeN.two)) (s t : TreeR QStar) :
    let k : QStar := (𝟙+𝟙)*inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
    let Z := cnnaTwoCell p v cs (cnnaTwoInput p (v,c) (v,d) s t)
    E Z (v,c) = TreeR.ofQ (𝟙 + -k)*s + -(TreeR.ofQ k*t) ∧
    E Z (v,d) = TreeR.ofQ (𝟙 + -k)*t + -(TreeR.ofQ k*s) := by
  dsimp only
  constructor
  · rw [cnnaTwo_cell_first p v cs hc c d hcd he hf s t]
    unfold r164MarkedShellReciprocal
    rw [h4,r167Two_real, ← TreeR.ofQ_mul, ← TreeR.ofQ_neg, ← TreeR.ofQ_one, ← TreeR.ofQ_add]
  · rw [cnnaTwo_cell_second p v cs hc c d hcd he hf s t]
    unfold r164MarkedShellReciprocal
    rw [h4,r167Two_real, ← TreeR.ofQ_mul, ← TreeR.ofQ_neg, ← TreeR.ofQ_one, ← TreeR.ofQ_add]

private theorem cnnaTwo_parallelogram_cert :
    polyCheck ((X+Y)*(X+Y)+(X + -Y)*(X + -Y)) ((X*X+Y*Y)+(X*X+Y*Y)) = true := by decide +kernel

theorem cnnaTwo_polarity_average (x y : TreeR QStar) :
    (x+y)*(x+y)+(x + -y)*(x + -y) = (x*x+y*y)+(x*x+y*y) :=
  polyCheck_sound (lookup [x,y]) cnnaTwo_parallelogram_cert

theorem cnnaTwo_cell_outside (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (X : H) (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (r164MarkedShellEdges v cs)) :
    E (cnnaTwoCell p v cs X) e = E X e := by
  let F := r164MarkedShellEdges v cs
  let A := r164MarkedShellProjector p v cs
  let Y0 := r165ProjectorReflection p A X
  have hRead (D : R165Endo p) (Z : H) :
      E (r165ProjectorReflection p D Z) e = omegaRealTwo*E (D Z) e + -(E Z e) := by
    unfold r165ProjectorReflection r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change E (r165ProjectorReflection p (r164EdgeProjection p F) Y0) e = _
  rw [hRead,show E (r164EdgeProjection p F Y0) e = 𝟘 from r164EdgeSum_coord_out p F
    (r164MarkedShell_nodup v cs hc) _ e he,mul_zero,zero_add]
  change -(E (r165ProjectorReflection p A X) e) = _
  rw [hRead,show E (A X) e = 𝟘 from r164ShellProjection_coord_out p F
    (r164MarkedShell_nodup v cs hc) _ _ _ e he,mul_zero,zero_add,neg_neg]

private theorem cnnaTwo_reflection_cert :
    polyCheck
      ((PE.one+PE.one)*((PE.one+PE.one)*X + -X) + -((PE.one+PE.one)*X + -Y)) Y = true := by
  decide +kernel

theorem cnnaTwo_reflection_energy (P : R165Endo p) (hp : R165SelfAdjoint p P) (hi : ∀ X, P (P X) = P X)
    (X : H) : omegaHaarCompletion_energy p (r165ProjectorReflection p P X) = omegaHaarCompletion_energy p X := by
  rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self]
  have hs : B (P X) X = B (P X) (P X) := by
    rw [← hp,hi]
  have ht : B X (P X) = B (P X) (P X) := (omegaHaarCompletion_pair_comm p _ _).trans hs
  unfold r165ProjectorReflection
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,hs,ht]
  unfold omegaRealTwo
  exact polyCheck_sound (lookup [B (P X) (P X),B X X]) cnnaTwo_reflection_cert

theorem cnnaTwo_cell_energy (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs) (X : H) :
    omegaHaarCompletion_energy p (cnnaTwoCell p v cs X) = omegaHaarCompletion_energy p X := by
  unfold cnnaTwoCell
  rw [cnnaTwo_reflection_energy _ _ (r164EdgeProjection_selfAdjoint p _)
    (r164EdgeProjection_idem p _ (r164MarkedShell_nodup v cs hc)),
    cnnaTwo_reflection_energy _ _ (r164MarkedShellProjector_selfAdjoint p v cs) (r164MarkedShellProjector_idem p v cs hc)]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaTwo_fixed_response_component
#print axioms LocalStar.Rootless.cnnaTwo_disjoint_bilinear
#print axioms LocalStar.Rootless.cnnaTwo_cell_first

#print axioms LocalStar.Rootless.cnnaTwo_cell_second
#print axioms LocalStar.Rootless.cnnaTwo_cell_four
#print axioms LocalStar.Rootless.cnnaTwo_polarity_average

#print axioms LocalStar.Rootless.cnnaTwo_cell_outside
#print axioms LocalStar.Rootless.cnnaTwo_reflection_energy
#print axioms LocalStar.Rootless.cnnaTwo_cell_energy

#print axioms LocalStar.Rootless.cnnaTwoInput

#print axioms LocalStar.Rootless.cnnaTwoCell
