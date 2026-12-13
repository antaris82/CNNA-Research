import Rootless_Global.G613HaarRationalTransportLaws
import LocalStar.ResponseLorentzB13GramMatrix

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => r164EdgeCoord p
local notation "Z" => omegaHaarCompletion_zero p
local notation "sc" => omegaHaarCompletion_scale p
local notation "ad" => omegaHaarCompletion_add p

theorem cnnaNeighbor_supported_pair (X : H) (F : List (OmegaOrientedEdge TreeN.zero))
    (v : OmegaNode TreeN.zero) (ds : List TreeN) (hd : NodupL ds) (Y : H)
    (e : OmegaOrientedEdge TreeN.zero)
    (hx : ∀ f, ¬ InL f F → E X f = 𝟘)
    (he : ∀ f, InL f F → InL f (r164MarkedShellEdges v ds) → f = e) :
    B X (r164MarkedShellProjector p v ds Y) = E X e * E (r164MarkedShellProjector p v ds Y) e := by
  rw [r164EdgeCoord_drop,r164EdgeCoord_drop]
  apply r163Completion_pair_overlap p _ _ F (r164MarkedShellEdges v ds) e
  · intro f hf
    rw [← r164EdgeCoord_drop]
    exact hx f hf
  · intro f hf
    rw [← r164EdgeCoord_drop]
    exact r164ShellProjection_coord_out p _ (r164MarkedShell_nodup v ds hd) _ _ Y f hf
  · exact he

theorem cnnaNeighbor_supported_pair_zero (X : H) (F : List (OmegaOrientedEdge TreeN.zero))
    (v : OmegaNode TreeN.zero) (ds : List TreeN) (hd : NodupL ds) (Y : H)
    (hx : ∀ f, ¬ InL f F → E X f = 𝟘)
    (he : ∀ f, InL f F → InL f (r164MarkedShellEdges v ds) → False) :
    B X (r164MarkedShellProjector p v ds Y) = 𝟘 := by
  rw [cnnaNeighbor_supported_pair p X F v ds hd Y (p,TreeN.zero) hx (fun f ha hb => (he f ha hb).elim)]
  cases h : memB (p,TreeN.zero) F with
  | false => rw [hx _ ((memB_false_iff _ _).mp h),zero_mul]
  | true =>
    have hn : ¬ InL (p,TreeN.zero) (r164MarkedShellEdges v ds) := he _ ((memB_iff _ _).mp h)
    rw [show E (r164MarkedShellProjector p v ds Y) (p,TreeN.zero) = 𝟘 from
      r164ShellProjection_coord_out p _ (r164MarkedShell_nodup v ds hd) _ _ Y _ hn,mul_zero]

private theorem cnnaNeighbor_gateScale (x : TreeR QStar) :
    TreeR.ofQ r167TransportThreeQ * (r167TernaryPlaneInverse * (x * TreeR.ofQ r167QuarterQ)) = x := by
  have hc : r167TransportThreeQ * (inv r167TernaryWeightQ * r167QuarterQ) = 𝟙 :=
    of_decide_eq_true (inst := decEqK _ _) rfl
  calc
    _ = (TreeR.ofQ r167TransportThreeQ * (r167TernaryPlaneInverse * TreeR.ofQ r167QuarterQ))*x := by
      rw [mul_comm x, ← mul_assoc, ← mul_assoc, mul_assoc (TreeR.ofQ r167TransportThreeQ) r167TernaryPlaneInverse]
    _ = x := by
      unfold r167TernaryPlaneInverse
      rw [← TreeR.ofQ_mul, ← TreeR.ofQ_mul,hc,TreeR.ofQ_one,one_mul]

theorem cnnaNeighbor_one_edge (v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hd : NodupL ds) (he : NodupL es) (hm : InL d ds)
    (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2 : countL es = TreeN.succ TreeN.one) (X : H)
    (hx : ∀ f, ¬ InL f (r164MarkedShellEdges v cs) → E X f = 𝟘) :
    let w := omegaStep TreeN.zero v c
    let V := r165ShellMode p w d ds
    let W := r165ShellComplex p w d ds es V
    r167BinaryTernaryBinary_transport p v c d ds es X =
      ad (sc (E X (v,c)) V) (sc (E X (v,c)) W) := by
  dsimp only
  let w := omegaStep TreeN.zero v c
  let V := r165ShellMode p w d ds
  let W := r165ShellComplex p w d ds es V
  have hV : B X V = E X (v,c)*TreeR.ofQ r167QuarterQ := by
    change B X (r164MarkedShellProjector p w ds (r163EdgeUnit p (w,d))) = _
    rw [cnnaNeighbor_supported_pair p X _ w ds hd _ (v,c) hx (r164MarkedShell_adjacent_overlap v c cs ds),
      r167MiddleShell_cross_coord_reverse p v c d ds hd hm,r167Quarter_real ds h3]
  have hw : (𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es) =
      TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor es ds h2 h3
  have h0 : B X (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) = 𝟘 :=
    cnnaNeighbor_supported_pair_zero p X _ _ es he _ hx (r167MarkedShell_twoStep_disjoint v c d cs es)
  have hW : B X W = E X (v,c)*TreeR.ofQ r167QuarterQ := by
    dsimp only [W,V]
    rw [r167MarkedHalfMode_complex p w d ds es hd he hm hw,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,h0,mul_zero,neg_zero,add_zero]
    exact hV
  change sc (TreeR.ofQ r167TransportThreeQ)
    (r167PlaneProjection p V W r167TernaryPlaneInverse X) = _
  unfold r167PlaneProjection
  rw [hV,hW,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    cnnaNeighbor_gateScale]

theorem cnnaNeighbor_transport_coord_outside (v : OmegaNode TreeN.zero) (c d : TreeN) (ds es : List TreeN)
    (hd : NodupL ds) (he : NodupL es) (hm : InL d ds)
    (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2 : countL es = TreeN.succ TreeN.one) (j : TreeN) (hj : ¬ InL j ds) :
    let w := omegaStep TreeN.zero v c
    let V := r165ShellMode p w d ds
    let W := r165ShellComplex p w d ds es V
    E (ad V W) (w,j) = 𝟘 := by
  dsimp only
  let w := omegaStep TreeN.zero v c
  have hw : (𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es) =
      TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor es ds h2 h3
  have hds : ¬ InL (w,j) (r164MarkedShellEdges w ds) := by
    intro hh
    rcases hh with hh | hh
    · exact omega_parent_ne_self TreeN.zero w (congrArg Prod.fst hh).symm
    · obtain ⟨k,hk,hkj⟩ := inL_mapL_inv hh
      have hkEq : j = k := congrArg Prod.snd hkj
      exact hj (hkEq.symm ▸ hk)
  have hes : ¬ InL (w,j) (r164MarkedShellEdges (omegaStep TreeN.zero w d) es) := by
    intro hh
    have hhj := r164MarkedShell_adjacent_overlap w d [j] es (w,j)
      (r167MarkedShell_outgoing_mem w j [j] (Or.inl rfl)) hh
    have hjEq : j = d := congrArg Prod.snd hhj
    exact hj (hjEq.symm ▸ hm)
  change E (ad (r165ShellMode p w d ds) (r165ShellComplex p w d ds es (r165ShellMode p w d ds))) (w,j) = _
  rw [r167MarkedHalfMode_complex p w d ds es hd he hm hw]
  unfold r164EdgeCoord at *
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change E (r165ShellMode p w d ds) (w,j) + (E (r165ShellMode p w d ds) (w,j) +
    -((omegaRealTwo*(𝟙 + -r164MarkedShellReciprocal ds))*
      E (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) (w,j))) = 𝟘
  rw [show E (r165ShellMode p w d ds) (w,j) = 𝟘 from
      r164ShellProjection_coord_out p _ (r164MarkedShell_nodup w ds hd) _ _ _ _ hds,
    show E (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) (w,j) = 𝟘 from
      r164ShellProjection_coord_out p _ (r164MarkedShell_nodup _ es he) _ _ _ _ hes,
    mul_zero,neg_zero,add_zero,add_zero]

theorem cnnaNeighbor_transport_coord_mark (v : OmegaNode TreeN.zero) (c d : TreeN) (ds es : List TreeN)
    (hd : NodupL ds) (he : NodupL es) (hm : InL d ds)
    (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2 : countL es = TreeN.succ TreeN.one) :
    let w := omegaStep TreeN.zero v c
    let V := r165ShellMode p w d ds
    let W := r165ShellComplex p w d ds es V
    E (ad V W) (w,d) = TreeR.ofQ (eps (K := QStar) TreeN.one) := by
  dsimp only
  let w := omegaStep TreeN.zero v c
  have hw : (𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es) =
      TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor es ds h2 h3
  change E (ad (r165ShellMode p w d ds) (r165ShellComplex p w d ds es (r165ShellMode p w d ds))) (w,d) = _
  rw [r167MarkedHalfMode_complex p w d ds es hd he hm hw]
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change E (r165ShellMode p w d ds) (w,d) + (E (r165ShellMode p w d ds) (w,d) +
    -((omegaRealTwo*(𝟙 + -r164MarkedShellReciprocal ds))*
      E (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) (w,d))) = _
  rw [show E (r165ShellMode p w d ds) (w,d) = 𝟙 + -r164MarkedShellReciprocal ds from
      r167MarkedShell_mode_coord_self p w ds hd _ (r167MarkedShell_outgoing_mem _ _ _ hm),
    r167MarkedShell_mode_coord_self p _ es he _ (r167MarkedShell_incoming_mem w d es),
    mul_assoc omegaRealTwo,hw,r165Two_half,r167TernaryWeight_real ds h3]
  rw [show -(𝟙 : TreeR QStar) = TreeR.ofQ (-𝟙) from by rw [TreeR.ofQ_neg,TreeR.ofQ_one],
    ← TreeR.ofQ_add, ← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

theorem cnnaNeighbor_transport_coord_other (v : OmegaNode TreeN.zero) (c d : TreeN) (ds es : List TreeN)
    (hd : NodupL ds) (he : NodupL es) (hm : InL d ds)
    (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2 : countL es = TreeN.succ TreeN.one) (j : TreeN) (hj : InL j ds) (hne : j ≠ d) :
    let w := omegaStep TreeN.zero v c
    let V := r165ShellMode p w d ds
    let W := r165ShellComplex p w d ds es V
    E (ad V W) (w,j) = -TreeR.ofQ (eps (K := QStar) TreeN.one) := by
  dsimp only
  let w := omegaStep TreeN.zero v c
  have hw : (𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es) =
      TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor es ds h2 h3
  have hes : ¬ InL (w,j) (r164MarkedShellEdges (omegaStep TreeN.zero w d) es) := by
    intro hh
    exact hne (congrArg Prod.snd (r164MarkedShell_adjacent_overlap w d ds es (w,j)
      (r167MarkedShell_outgoing_mem w j ds hj) hh))
  have hv : E (r165ShellMode p w d ds) (w,j) = -r164MarkedShellReciprocal ds := by
    have h := r167ShellProjection_crossCoord p _ (r164MarkedShell_nodup w ds hd)
      (r164MarkedShellSign w) (r164MarkedShellReciprocal ds) (w,d) (w,j)
      (r167MarkedShell_outgoing_mem w d ds hm) (r167MarkedShell_outgoing_mem w j ds hj) (fun h => hne (congrArg Prod.snd h))
    rw [r167MarkedShell_outgoing_sign,r167MarkedShell_outgoing_sign,mul_one,mul_one] at h
    exact h
  change E (ad (r165ShellMode p w d ds) (r165ShellComplex p w d ds es (r165ShellMode p w d ds))) (w,j) = _
  rw [r167MarkedHalfMode_complex p w d ds es hd he hm hw]
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change E (r165ShellMode p w d ds) (w,j) + (E (r165ShellMode p w d ds) (w,j) +
    -((omegaRealTwo*(𝟙 + -r164MarkedShellReciprocal ds))*
      E (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) (w,j))) = _
  rw [hv,show E (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) (w,j) = 𝟘 from
      r164ShellProjection_coord_out p _ (r164MarkedShell_nodup _ es he) _ _ _ _ hes,
    mul_zero,neg_zero,add_zero,r167Quarter_real ds h3, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, ← TreeR.ofQ_neg]
  exact congrArg TreeR.ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

def cnnaNeighbor_heightLift (v : OmegaNode TreeN.zero) (cs : List TreeN) : H :=
  r164EdgeSum p (omegaMarkedStarEdges v cs) (fun _ => -𝟙)

theorem cnnaNeighbor_height_drop (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (c : TreeN) (hm : InL c cs) :
    E (cnnaNeighbor_heightLift p v cs) (v,c) = -𝟙 :=
  r164EdgeSum_coord_in p _ (r164MarkedOutgoing_nodup v cs hc) _ _
    (inL_mapL (fun j => (v,j)) hm)

theorem cnnaNeighbor_height_transport (v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hh : InL c cs) (hd : NodupL ds) (he : NodupL es) (hm : InL d ds)
    (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2 : countL es = TreeN.succ TreeN.one) :
    let w := omegaStep TreeN.zero v c
    let V := r165ShellMode p w d ds
    let W := r165ShellComplex p w d ds es V
    r167BinaryTernaryBinary_transport p v c d ds es (cnnaNeighbor_heightLift p v cs) =
      ad (sc (-𝟙) V) (sc (-𝟙) W) := by
  dsimp only
  have hx : ∀ f, ¬ InL f (r164MarkedShellEdges v cs) →
      E (cnnaNeighbor_heightLift p v cs) f = 𝟘 := by
    intro f hf
    exact r164EdgeSum_coord_out p _ (r164MarkedOutgoing_nodup v cs hc) _ f (fun he' => hf (Or.inr he'))
  rw [cnnaNeighbor_one_edge p v c d cs ds es hd he hm h3 h2 _ hx,
    cnnaNeighbor_height_drop p v cs hc c hh]

theorem cnnaNeighbor_remote_edge (v : OmegaNode TreeN.zero) (c d j : TreeN) (ds es : List TreeN)
    (hd : NodupL ds) (he : NodupL es) (hm : InL d ds) (hj : InL j ds) (hne : j ≠ d)
    (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2 : countL es = TreeN.succ TreeN.one) :
    let w := omegaStep TreeN.zero v c
    let V := r165ShellMode p w d ds
    let W := r165ShellComplex p w d ds es V
    r167BinaryTernaryBinary_transport p v c d ds es (r163EdgeUnit p (w,j)) =
      ad (sc (-𝟙) V) (sc (-𝟙) W) := by
  dsimp only
  let w := omegaStep TreeN.zero v c
  let V := r165ShellMode p w d ds
  let W := r165ShellComplex p w d ds es V
  let X := r163EdgeUnit p (w,j)
  have hw : (𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es) =
      TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor es ds h2 h3
  have hes : ¬ InL (w,j) (r164MarkedShellEdges (omegaStep TreeN.zero w d) es) := by
    intro hh
    exact hne (congrArg Prod.snd (r164MarkedShell_adjacent_overlap w d ds es (w,j)
      (r167MarkedShell_outgoing_mem w j ds hj) hh))
  have hV : B X V = (-𝟙)*TreeR.ofQ r167QuarterQ := by
    rw [omegaHaarCompletion_pair_comm]
    change E V (w,j) = _
    have h := r167ShellProjection_crossCoord p _ (r164MarkedShell_nodup w ds hd)
      (r164MarkedShellSign w) (r164MarkedShellReciprocal ds) (w,d) (w,j)
      (r167MarkedShell_outgoing_mem w d ds hm) (r167MarkedShell_outgoing_mem w j ds hj) (fun h => hne (congrArg Prod.snd h))
    rw [r167MarkedShell_outgoing_sign,r167MarkedShell_outgoing_sign,mul_one,mul_one] at h
    rw [neg_mul,one_mul,← r167Quarter_real ds h3]
    exact h
  have h0 : B X (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]
    exact r164ShellProjection_coord_out p _ (r164MarkedShell_nodup _ es he) _ _ _ _ hes
  have hW : B X W = (-𝟙)*TreeR.ofQ r167QuarterQ := by
    dsimp only [W,V]
    rw [r167MarkedHalfMode_complex p w d ds es hd he hm hw,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,h0,mul_zero,neg_zero,add_zero]
    exact hV
  change sc (TreeR.ofQ r167TransportThreeQ) (r167PlaneProjection p V W r167TernaryPlaneInverse X) = _
  unfold r167PlaneProjection
  rw [hV,hW,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    cnnaNeighbor_gateScale]

theorem cnnaNeighbor_remote_invisible_on_source (v : OmegaNode TreeN.zero) (c j k : TreeN) :
    E (r163EdgeUnit p (omegaStep TreeN.zero v c,j)) (v,k) = 𝟘 :=
  r163EdgeUnit_pair_distinct p _ _ (fun h => omega_step_ne_self TreeN.zero v c (congrArg Prod.fst h).symm)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaNeighbor_supported_pair
#print axioms LocalStar.Rootless.cnnaNeighbor_supported_pair_zero
#print axioms LocalStar.Rootless.cnnaNeighbor_one_edge
#print axioms LocalStar.Rootless.cnnaNeighbor_transport_coord_outside
#print axioms LocalStar.Rootless.cnnaNeighbor_transport_coord_mark
#print axioms LocalStar.Rootless.cnnaNeighbor_transport_coord_other

#print axioms LocalStar.Rootless.cnnaNeighbor_height_drop
#print axioms LocalStar.Rootless.cnnaNeighbor_height_transport

#print axioms LocalStar.Rootless.cnnaNeighbor_remote_edge
#print axioms LocalStar.Rootless.cnnaNeighbor_remote_invisible_on_source

#print axioms LocalStar.Rootless.cnnaNeighbor_heightLift
