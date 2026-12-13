import Rootless_Global.G609HaarHalfPlaneCrossGram

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r167PlaneProjection (p : OmegaNode TreeN.zero) (V W : OmegaHaarNamedEnergyCompletion p)
    (t : TreeR QStar) (X : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p
    (omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p X V) V)
    (omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p X W) W)

theorem r167PlaneProjection_pair_first (p : OmegaNode TreeN.zero) (V W : OmegaHaarNamedEnergyCompletion p)
    (t : TreeR QStar) (h : t * omegaHaarCompletion_pair p V V = 𝟙)
    (ho : omegaHaarCompletion_pair p W V = 𝟘) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r167PlaneProjection p V W t X) V = omegaHaarCompletion_pair p X V := by
  unfold r167PlaneProjection
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    ho,mul_zero,add_zero,mul_right_comm t (omegaHaarCompletion_pair p X V),h,one_mul]

theorem r167PlaneProjection_pair_second (p : OmegaNode TreeN.zero) (V W : OmegaHaarNamedEnergyCompletion p)
    (t : TreeR QStar) (h : t * omegaHaarCompletion_pair p W W = 𝟙)
    (ho : omegaHaarCompletion_pair p V W = 𝟘) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r167PlaneProjection p V W t X) W = omegaHaarCompletion_pair p X W := by
  unfold r167PlaneProjection
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    ho,mul_zero,zero_add,mul_right_comm t (omegaHaarCompletion_pair p X W),h,one_mul]

theorem r167PlaneProjection_idem (p : OmegaNode TreeN.zero) (V W : OmegaHaarNamedEnergyCompletion p)
    (t : TreeR QStar) (hV : t * omegaHaarCompletion_pair p V V = 𝟙)
    (hW : t * omegaHaarCompletion_pair p W W = 𝟙) (ho : omegaHaarCompletion_pair p V W = 𝟘)
    (X : OmegaHaarNamedEnergyCompletion p) :
    r167PlaneProjection p V W t (r167PlaneProjection p V W t X) = r167PlaneProjection p V W t X := by
  have ho' : omegaHaarCompletion_pair p W V = 𝟘 := (omegaHaarCompletion_pair_comm p W V).trans ho
  change omegaHaarCompletion_add p
    (omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p (r167PlaneProjection p V W t X) V) V)
    (omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p (r167PlaneProjection p V W t X) W) W) = _
  rw [r167PlaneProjection_pair_first p V W t hV ho',r167PlaneProjection_pair_second p V W t hW ho] <;> rfl

def r167TransportThreeQ : QStar := natCast (TreeN.succ (TreeN.succ TreeN.one))

def r167TernaryPlaneInverse : TreeR QStar := TreeR.ofQ (inv r167TernaryWeightQ)

theorem r167TransportScale_cert : (r167TransportThreeQ * inv r167TernaryWeightQ) * r167CrossMagnitudeQ = r167BinaryWeightQ :=
  of_decide_eq_true (inst := decEqK _ _) rfl

theorem r167TernaryPlaneInverse_cert : inv r167TernaryWeightQ * r167TernaryWeightQ = 𝟙 :=
  inv_mul_cancel' (of_decide_eq_true (inst := @instDecidableNot _ (decEqK _ _)) rfl)

theorem r167TransportScale (x : TreeR QStar) :
    TreeR.ofQ r167TransportThreeQ * (r167TernaryPlaneInverse * (TreeR.ofQ r167CrossMagnitudeQ * x)) = TreeR.ofQ r167BinaryWeightQ * x := by
  unfold r167TernaryPlaneInverse
  rw [← mul_assoc (TreeR.ofQ (inv r167TernaryWeightQ)) (TreeR.ofQ r167CrossMagnitudeQ) x,
    ← mul_assoc (TreeR.ofQ r167TransportThreeQ) _ x,
    ← TreeR.ofQ_mul,← TreeR.ofQ_mul]
  have h : r167TransportThreeQ * (inv r167TernaryWeightQ * r167CrossMagnitudeQ) = r167BinaryWeightQ := by
    rw [← mul_assoc,r167TransportScale_cert]
  rw [h]

theorem r167TernaryBinary_frame (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (h3 : countL cs = TreeN.succ (TreeN.succ TreeN.one)) (h2 : countL ds = TreeN.succ TreeN.one) :
    let V := r165ShellMode p v c cs
    let W := r165ShellComplex p v c cs ds V
    omegaHaarCompletion_pair p V V = TreeR.ofQ r167TernaryWeightQ ∧
    omegaHaarCompletion_pair p W W = TreeR.ofQ r167TernaryWeightQ ∧
    omegaHaarCompletion_pair p V W = 𝟘 := by
  dsimp only
  have ha : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs) * (𝟙 + -r164MarkedShellReciprocal ds) = TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor ds cs h2 h3
  have hV := (r167MarkedShell_mode_pair_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv)).trans
    (r167TernaryWeight_real cs h3)
  have hW := r165HalfMode_complex_pair p (r164MarkedShellProjector p v cs)
    (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds)
    (r164MarkedShellProjector_selfAdjoint p v cs) (r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero v c) ds)
    (r165ShellMode p v c cs) (r164MarkedShellProjector_idem p v cs hc _)
    (r167MarkedHalfMode_product p v c cs ds hc hd hv ha) (r164MarkedShellProjector_idem p (omegaStep TreeN.zero v c) ds hd _)
  exact ⟨hV,hW.trans hV,r165HalfMode_orthogonal p _ _ (r164MarkedShellProjector_selfAdjoint p v cs)
    (r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero v c) ds) _⟩
def r167BinaryTernaryBinary_transport (p v : OmegaNode TreeN.zero) (c d : TreeN) (ds es : List TreeN)
    (X : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  let w := omegaStep TreeN.zero v c
  let V := r165ShellMode p w d ds
  let W := r165ShellComplex p w d ds es V
  omegaHaarCompletion_scale p (TreeR.ofQ r167TransportThreeQ) (r167PlaneProjection p V W r167TernaryPlaneInverse X)

theorem r167BinaryTernaryBinary_transport_coordinates (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2' : countL es = TreeN.succ TreeN.one) (x y : TreeR QStar) :
    r167BinaryTernaryBinary_transport p v c d ds es (r165ShellPlane p v c cs ds x y) =
      r165ShellPlane p (omegaStep TreeN.zero v c) d ds es
        (TreeR.ofQ r167BinaryWeightQ * (x + -y)) (TreeR.ofQ r167BinaryWeightQ * (x+y)) := by
  obtain ⟨h00,h01,h10,h11⟩ := r167BinaryTernaryBinary_crossGram p v c d cs ds es hc hd he hv hm h2 h3 h2'
  let w := omegaStep TreeN.zero v c
  let V := r165ShellMode p w d ds
  let W := r165ShellComplex p w d ds es V
  let X := r165ShellPlane p v c cs ds x y
  have hx : omegaHaarCompletion_pair p X V = TreeR.ofQ r167CrossMagnitudeQ * (x + -y) := by
    dsimp only [X,r165ShellPlane,r165HalfPlane,V,w]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left]
    change x * omegaHaarCompletion_pair p (r165ShellMode p v c cs) V + y * omegaHaarCompletion_pair p
      (r165ShellComplex p v c cs ds (r165ShellMode p v c cs)) V = _
    rw [h00,h10,left_distrib,mul_neg,mul_neg,mul_comm x (TreeR.ofQ r167CrossMagnitudeQ),mul_comm y (TreeR.ofQ r167CrossMagnitudeQ)]
  have hy : omegaHaarCompletion_pair p X W = TreeR.ofQ r167CrossMagnitudeQ * (x+y) := by
    dsimp only [X,r165ShellPlane,r165HalfPlane,W,V,w]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left]
    change x * omegaHaarCompletion_pair p (r165ShellMode p v c cs) W + y * omegaHaarCompletion_pair p
      (r165ShellComplex p v c cs ds (r165ShellMode p v c cs)) W = _
    rw [h01,h11,left_distrib,mul_comm x (TreeR.ofQ r167CrossMagnitudeQ),mul_comm y (TreeR.ofQ r167CrossMagnitudeQ)]
  change omegaHaarCompletion_scale p (TreeR.ofQ r167TransportThreeQ) (r167PlaneProjection p V W r167TernaryPlaneInverse X) = _
  unfold r167PlaneProjection
  rw [hx,hy,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    r167TransportScale,r167TransportScale] <;> rfl

end Rootless
end LocalStar
