import Rootless_Global.G613HaarRationalTransportLaws

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy PolyId

structure CNNAWaveTransportContext where
    p : OmegaNode TreeN.zero
    v : OmegaNode TreeN.zero
    c : TreeN
    d : TreeN
    cs : List TreeN
    ds : List TreeN
    es : List TreeN
    hc : NodupL cs
    hd : NodupL ds
    he : NodupL es
    hv : InL c cs
    hm : InL d ds
    h2 : countL cs = TreeN.succ TreeN.one
    h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)
    h2' : countL es = TreeN.succ TreeN.one

namespace CNNAWaveTransportContext

abbrev R := TreeR QStar

def source (o : CNNAWaveTransportContext) (x y : R) :=
    r165ShellPlane o.p o.v o.c o.cs o.ds x y

def target (o : CNNAWaveTransportContext) (x y : R) :=
    r165ShellPlane o.p (omegaStep TreeN.zero o.v o.c) o.d o.ds o.es x y

def transport (o : CNNAWaveTransportContext) :=
    r167BinaryTernaryBinary_transport o.p o.v o.c o.d o.ds o.es

def cx (a b x y : R) : R := a*x + -(b*y)
def cy (a b x y : R) : R := b*x + a*y

def sourceStep (o : CNNAWaveTransportContext) (a b x y : R) :=
    o.source (cx a b x y) (cy a b x y)

def targetStep (o : CNNAWaveTransportContext) (a b x y : R) :=
    o.target (cx a b x y) (cy a b x y)

def tx (x y : R) : R := TreeR.ofQ r167BinaryWeightQ*(x + -y)
def ty (x y : R) : R := TreeR.ofQ r167BinaryWeightQ*(x+y)

theorem transport_coordinates (o : CNNAWaveTransportContext) (x y : R) :
    o.transport (o.source x y) = o.target (tx x y) (ty x y) :=
    r167BinaryTernaryBinary_transport_coordinates o.p o.v o.c o.d o.cs o.ds o.es
        o.hc o.hd o.he o.hv o.hm o.h2 o.h3 o.h2' x y

theorem transport_pair (o : CNNAWaveTransportContext) (x y u v : R) :
    omegaHaarCompletion_pair o.p (o.transport (o.source x y)) (o.transport (o.source u v)) =
        omegaHaarCompletion_pair o.p (o.source x y) (o.source u v) :=
    r168BinaryTernaryBinary_pair_preserved o.p o.v o.c o.d o.cs o.ds o.es
        o.hc o.hd o.he o.hv o.hm o.h2 o.h3 o.h2' x y u v

private def A : PE := PE.var TreeN.zero
private def B : PE := PE.var TreeN.one
private def X : PE := PE.var TreeN.two
private def Y : PE := PE.var (TreeN.succ TreeN.two)
private def W : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def SX : PE := A*X+ -(B*Y)
private def SY : PE := B*X+A*Y

private theorem txCert :
    polyCheck (W*(SX + -SY)) (A*(W*(X + -Y)) + -(B*(W*(X+Y)))) = true := by decide +kernel

private theorem tyCert :
    polyCheck (W*(SX+SY)) (B*(W*(X + -Y)) + A*(W*(X+Y))) = true := by decide +kernel

private theorem tx_step (a b x y : R) :
    tx (cx a b x y) (cy a b x y) = cx a b (tx x y) (ty x y) :=
    polyCheck_sound (lookup [a,b,x,y,TreeR.ofQ r167BinaryWeightQ]) txCert

private theorem ty_step (a b x y : R) :
    ty (cx a b x y) (cy a b x y) = cy a b (tx x y) (ty x y) :=
    polyCheck_sound (lookup [a,b,x,y,TreeR.ofQ r167BinaryWeightQ]) tyCert

theorem transport_step (o : CNNAWaveTransportContext) (a b x y : R) :
    o.transport (o.sourceStep a b x y) = o.targetStep a b (tx x y) (ty x y) := by
    unfold sourceStep targetStep
    rw [o.transport_coordinates, tx_step, ty_step]

theorem target_step_on_transport (o : CNNAWaveTransportContext) (a b x y : R) :
    let U := o.transport (o.source x y)
    o.targetStep a b (tx x y) (ty x y) =
        omegaHaarCompletion_add o.p (omegaHaarCompletion_scale o.p a U)
          (omegaHaarCompletion_scale o.p b
            (r165ShellComplex o.p (omegaStep TreeN.zero o.v o.c) o.d o.ds o.es U)) := by
    have ha : ((𝟙 : R) + -r164MarkedShellReciprocal o.ds)*(𝟙 + -r164MarkedShellReciprocal o.es) =
        TreeR.ofQ (eps (K := QStar) TreeN.one) := by
        rw [mul_comm]
        exact r164BinaryTernaryShell_angleFactor o.es o.ds o.h2' o.h3
    dsimp only
    rw [o.transport_coordinates]
    unfold targetStep target cx cy
    rw [r168MarkedHalfPlane_complex _ _ _ _ _ o.hd o.he o.hm ha,
        r166ShellPlane_scale, r166ShellPlane_scale, r166ShellPlane_add, mul_neg,
        add_comm (a*ty x y) (b*tx x y)]

theorem transport_intertwines_step (o : CNNAWaveTransportContext) (a b x y : R) :
    let U := o.transport (o.source x y)
    o.transport (o.sourceStep a b x y) =
        omegaHaarCompletion_add o.p (omegaHaarCompletion_scale o.p a U)
          (omegaHaarCompletion_scale o.p b
            (r165ShellComplex o.p (omegaStep TreeN.zero o.v o.c) o.d o.ds o.es U)) :=
    (o.transport_step a b x y).trans (o.target_step_on_transport a b x y)

private theorem target_pair (o : CNNAWaveTransportContext) (x y u v : R) :
    omegaHaarCompletion_pair o.p (o.target x y) (o.target u v) =
        (𝟙 + -r164MarkedShellReciprocal o.ds)*(x*u+y*v) := by
    have ha : ((𝟙 : R) + -r164MarkedShellReciprocal o.ds)*(𝟙 + -r164MarkedShellReciprocal o.es) =
        TreeR.ofQ (eps (K := QStar) TreeN.one) := by
        rw [mul_comm]
        exact r164BinaryTernaryShell_angleFactor o.es o.ds o.h2' o.h3
    exact r168MarkedHalfPlane_pair _ _ _ _ _ o.hd o.he o.hm ha x y u v

private theorem target_difference (o : CNNAWaveTransportContext) (x y u v : R) :
    omegaHaarCompletion_difference o.p (o.target x y) (o.target u v) =
        o.target (x + -u) (y + -v) := by
    have h : omegaHaarCompletion_add o.p (o.target x y) (omegaHaarCompletion_neg o.p (o.target u v)) =
        o.target (x + -u) (y + -v) := by
        unfold target
        rw [r166ShellPlane_neg, r166ShellPlane_add]
    apply omegaHaarCompletion_pair_ext o.p
    intro Z
    rw [omegaHaarCompletion_pair_difference_right, ← h, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_neg_right]

def stepGap (a b c d : R) : R := (a + -c)*(a + -c)+(b + -d)*(b + -d)

private def C : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def D : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
private def DX : PE := SX + -(C*X+ -(D*Y))
private def DY : PE := SY + -(D*X+C*Y)

private theorem gapCert :
    polyCheck (DX*DX+DY*DY) (((A + -C)*(A + -C)+(B + -D)*(B + -D))*(X*X+Y*Y)) = true := by
    decide +kernel

private theorem gap_coordinates (a b c d x y : R) :
    let dx := cx a b x y + -cx c d x y
    let dy := cy a b x y + -cy c d x y
    dx*dx+dy*dy = stepGap a b c d*(x*x+y*y) :=
    polyCheck_sound (lookup [a,b,x,y,c,d]) gapCert

def defect (o : CNNAWaveTransportContext) (a b c d x y : R) :=
    omegaHaarCompletion_difference o.p
        (o.transport (o.sourceStep a b x y)) (o.targetStep c d (tx x y) (ty x y))

theorem defect_energy (o : CNNAWaveTransportContext) (a b c d x y : R) :
    omegaHaarCompletion_pair o.p (o.defect a b c d x y) (o.defect a b c d x y) =
        stepGap a b c d * omegaHaarCompletion_pair o.p (o.source x y) (o.source x y) := by
    have hp := o.transport_pair x y x y
    rw [o.transport_coordinates, o.target_pair] at hp
    unfold defect
    rw [o.transport_step]
    unfold targetStep
    rw [o.target_difference, o.target_pair, gap_coordinates, mul_left_comm, hp]

private theorem real_sum_left_zero {a b : R} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) (h : a+b=𝟘) : a=𝟘 := by
    have hh := TreeR.add_le_add_left a hb
    rw [add_zero, h] at hh
    exact TreeR.le_antisymm hh ha

theorem transport_step_eq_iff (o : CNNAWaveTransportContext) (a b c d x y : R)
    (hne : omegaHaarCompletion_pair o.p (o.source x y) (o.source x y) ≠ 𝟘) :
    o.transport (o.sourceStep a b x y) = o.targetStep c d (tx x y) (ty x y) ↔ a=c ∧ b=d := by
    constructor
    · intro h
      have hz : o.defect a b c d x y = omegaHaarCompletion_zero o.p :=
          (omegaHaarCompletion_difference_zero_iff o.p _ _).mpr h
      have he := o.defect_energy a b c d x y
      rw [hz, omegaHaarCompletion_pair_zero_left, mul_comm] at he
      have hg := TreeR.eq_zero_of_mul_eq_zero_of_ne hne he.symm
      change (a + -c)*(a + -c)+(b + -d)*(b + -d) = 𝟘 at hg
      have hA := omegaReal_square_nonneg (a + -c)
      have hB := omegaReal_square_nonneg (b + -d)
      exact ⟨CRing.eq_of_add_neg_eq_zero ((omegaReal_square_eq_zero_iff _).mp
          (real_sum_left_zero hA hB hg)),
        CRing.eq_of_add_neg_eq_zero ((omegaReal_square_eq_zero_iff _).mp
          (real_sum_left_zero hB hA ((add_comm _ _).trans hg)))⟩
    · intro h
      rw [← h.1, ← h.2]
      exact o.transport_step a b x y

end CNNAWaveTransportContext

def cnnaCayleyCos (s : QStar) : QStar := (𝟙 + -s)*inv (𝟙+s)

private theorem numeratorSplitCert :
    polyCheck (PE.one + -(PE.var TreeN.zero)) ((PE.one+PE.one) + -(PE.one+PE.var TreeN.zero)) = true := by decide +kernel

private theorem cnnaCayleyCos_split (s : QStar) (hs : 𝟙+s ≠ 𝟘) :
    cnnaCayleyCos s = (𝟙+𝟙)*inv (𝟙+s) + -𝟙 := by
    have h : 𝟙 + -s = (𝟙+𝟙) + -(𝟙+s) := polyCheck_sound (lookup [s]) numeratorSplitCert
    unfold cnnaCayleyCos
    rw [h, right_distrib, neg_mul, TField.mul_inv_cancel' hs]

theorem cnnaCayleyCos_eq_iff (s t : QStar) (hs : 𝟙+s ≠ 𝟘) (ht : 𝟙+t ≠ 𝟘) :
    cnnaCayleyCos s = cnnaCayleyCos t ↔ s=t := by
    constructor
    · intro h
      rw [cnnaCayleyCos_split s hs, cnnaCayleyCos_split t ht] at h
      have htwo : (𝟙+𝟙 : QStar) ≠ 𝟘 := two_ne_zero'
      have hi := TField.mul_left_cancel' htwo (CRing.add_right_cancel h)
      have h2 := congrArg TField.inv hi
      rw [TOField.inv_inv' hs, TOField.inv_inv' ht] at h2
      exact CRing.add_left_cancel h2
    · intro h
      rw [h]

theorem cnnaWaveDiagonal_eq_iff (k l rate other : QStar) (hk : 𝟙+k*k*rate ≠ 𝟘) (hl : 𝟙+l*l*other ≠ 𝟘) :
    cnnaCayleyCos (k*k*rate) = cnnaCayleyCos (l*l*other) ↔ k*k*rate=l*l*other :=
    cnnaCayleyCos_eq_iff _ _ hk hl

def cnnaCayleySin (u : QStar) : QStar := (u+u)*inv (𝟙+u*u)

theorem cnnaCayleyCoefficients_eq_iff (u v : QStar) (hu : 𝟙+u*u ≠ 𝟘) (hv : 𝟙+v*v ≠ 𝟘) :
    (cnnaCayleyCos (u*u)=cnnaCayleyCos (v*v) ∧ cnnaCayleySin u=cnnaCayleySin v) ↔ u=v := by
    constructor
    · intro h
      have hh := (cnnaCayleyCos_eq_iff _ _ hu hv).mp h.1
      have he := h.2
      unfold cnnaCayleySin at he
      rw [hh, mul_comm (u+u), mul_comm (v+v)] at he
      have hsum := TField.mul_left_cancel' (TOField.inv_ne_zero hv) he
      have hd (z : QStar) : (𝟙+𝟙)*z = z+z := by rw [right_distrib, one_mul]
      rw [← hd u, ← hd v] at hsum
      exact TField.mul_left_cancel' two_ne_zero' hsum
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩

namespace CNNAWaveTransportContext

theorem transport_cayley_eq_iff (o : CNNAWaveTransportContext) (u v : QStar) (x y : R)
    (hu : 𝟙+u*u ≠ 𝟘) (hv : 𝟙+v*v ≠ 𝟘)
    (hne : omegaHaarCompletion_pair o.p (o.source x y) (o.source x y) ≠ 𝟘) :
    o.transport (o.sourceStep (TreeR.ofQ (cnnaCayleyCos (u*u))) (TreeR.ofQ (cnnaCayleySin u)) x y) =
        o.targetStep (TreeR.ofQ (cnnaCayleyCos (v*v))) (TreeR.ofQ (cnnaCayleySin v)) (tx x y) (ty x y) ↔ u=v := by
    rw [o.transport_step_eq_iff _ _ _ _ x y hne]
    constructor
    · intro h
      exact (cnnaCayleyCoefficients_eq_iff u v hu hv).mp
          ⟨TreeR.ofQ_injective h.1, TreeR.ofQ_injective h.2⟩
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩

end CNNAWaveTransportContext

end LocalStar.Rootless

#print axioms LocalStar.Rootless.CNNAWaveTransportContext
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.R
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.source
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.target
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.cx
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.cy
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.sourceStep
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.targetStep
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.tx
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.ty
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_coordinates
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_pair
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_step
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.target_step_on_transport
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_intertwines_step
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.stepGap
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.defect
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.defect_energy
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_step_eq_iff
#print axioms LocalStar.Rootless.cnnaCayleyCos
#print axioms LocalStar.Rootless.cnnaCayleyCos_eq_iff
#print axioms LocalStar.Rootless.cnnaWaveDiagonal_eq_iff
#print axioms LocalStar.Rootless.cnnaCayleySin
#print axioms LocalStar.Rootless.cnnaCayleyCoefficients_eq_iff
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_cayley_eq_iff
