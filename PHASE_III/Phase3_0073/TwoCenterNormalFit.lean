import Phase3_0071.NormalGalerkin
import Phase3_0068.OutgoingCoherence
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "df" => omegaHaarCompletion_difference p
local notation "sc" => omegaHaarCompletion_scale p

theorem p3bw_marked_normal_energy (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs) :
    E (p3boMarkedNormal p v cs) (p3boMarkedNormal p v cs) = TreeR.ofQ (natCast (TreeN.succ (countL cs))) := by
  have h := p3br_normal_nested_pair p (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) cs cs hc hc (fun _ hi => hi)
  rw [omegaStep_parent, ← TreeR.ofQ_one, ← TreeR.ofQ_add, add_comm] at h
  exact h

theorem p3bw_marked_unit_parent_pair (v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN)
    (hc : NodupL cs) (he : InL c cs) : E (p3boMarkedNormal p v cs) (r163EdgeUnit p (v,c)) = 𝟙 := by
  change r164EdgeCoord p (p3boMarkedNormal p v cs) (v,c) = 𝟙
  have hF : InL (v,c) (r164MarkedShellEdges v cs) := Or.inr (inL_mapL (fun a => (v,a)) he)
  rw [p3bo_marked_normal_coord_in p v cs hc _ hF]
  unfold r164MarkedShellSign
  exact ite_eq_right (fun h => omega_parent_ne_self TreeN.zero v (congrArg Prod.fst h).symm)











def p3bwTwoCenterFit (A B : H) (s : TreeR QStar) : H := sc s (df A B)

theorem p3bw_two_center_pair_left (A B : H) (s d : TreeR QStar)
    (ha : E A A = d) (hab : E A B = -𝟙) (hs : s*(d+𝟙) = 𝟙) :
    E A (p3bwTwoCenterFit p A B s) = 𝟙 := by
  unfold p3bwTwoCenterFit
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,ha,hab,neg_neg,hs]

theorem p3bw_two_center_pair_right (A B : H) (s d : TreeR QStar)
    (hb : E B B = d) (hab : E A B = -𝟙) (hs : s*(d+𝟙) = 𝟙) :
    E B (p3bwTwoCenterFit p A B s) = -𝟙 := by
  unfold p3bwTwoCenterFit
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p B A,hab,hb]
  rw [show -(𝟙 : TreeR QStar) + -d = -(d+𝟙) by rw [neg_add,add_comm],mul_neg,hs]

theorem p3bw_two_center_fit_energy (A B : H) (s d : TreeR QStar)
    (ha : E A A = d) (hb : E B B = d) (hab : E A B = -𝟙) (hs : s*(d+𝟙) = 𝟙) :
    E (p3bwTwoCenterFit p A B s) (p3bwTwoCenterFit p A B s) = s*(𝟙+𝟙) := by
  let U := p3bwTwoCenterFit p A B s
  have hA := p3bw_two_center_pair_left p A B s d ha hab hs
  have hB := p3bw_two_center_pair_right p A B s d hb hab hs
  change E (sc s (df A B)) U = _
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_left,hA,hB,neg_neg]

theorem p3bw_two_center_residual_pairs (A B X : H) (s d : TreeR QStar)
    (ha : E A A = d) (hb : E B B = d) (hab : E A B = -𝟙) (hs : s*(d+𝟙) = 𝟙)
    (hx : E A X = 𝟙) (hy : E B X = -𝟙) :
    E A (df X (p3bwTwoCenterFit p A B s)) = 𝟘 ∧ E B (df X (p3bwTwoCenterFit p A B s)) = 𝟘 := by
  constructor
  · rw [omegaHaarCompletion_pair_difference_right,hx,p3bw_two_center_pair_left p A B s d ha hab hs,add_neg_cancel]
  · rw [omegaHaarCompletion_pair_difference_right,hy,p3bw_two_center_pair_right p A B s d hb hab hs,add_neg_cancel]

theorem p3bw_adjacent_two_center_normal_equations (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (hcount : countL cs = countL ds)
    (s : TreeR QStar) (hs : s*(TreeR.ofQ (natCast (TreeN.succ (countL cs)))+𝟙) = 𝟙) :
    let A := p3boMarkedNormal p v cs
    let B := p3boMarkedNormal p (omegaStep TreeN.zero v c) ds
    let X := r163EdgeUnit p (v,c)
    E A (df X (p3bwTwoCenterFit p A B s)) = 𝟘 ∧ E B (df X (p3bwTwoCenterFit p A B s)) = 𝟘 := by
  dsimp only
  have hb := p3bw_marked_normal_energy p (omegaStep TreeN.zero v c) ds hd
  rw [← hcount] at hb
  exact p3bw_two_center_residual_pairs p _ _ _ s _ (p3bw_marked_normal_energy p v cs hc) hb
    (p3bo_adjacent_normal_pair p v c cs ds hc hd he) hs
    (p3bw_marked_unit_parent_pair p v c cs hc he) (p3bq_incoming_normal_pair p v c ds hd)

def p3bwTwoCenterFactor (cs : List TreeN) : TreeR QStar :=
  TreeR.ofQ (inv (natCast (TreeN.succ (TreeN.succ (countL cs)))))

theorem p3bw_two_center_factor_normalizes (cs : List TreeN) :
    p3bwTwoCenterFactor cs * (TreeR.ofQ (natCast (TreeN.succ (countL cs)))+𝟙) = 𝟙 := by
  unfold p3bwTwoCenterFactor
  have h : TreeR.ofQ (natCast (K := QStar) (TreeN.succ (countL cs))) + 𝟙 = TreeR.ofQ (natCast (TreeN.succ (TreeN.succ (countL cs)))) := by
    change TreeR.ofQ (natCast (K := QStar) (TreeN.succ (countL cs))) + 𝟙 = TreeR.ofQ (𝟙 + natCast (TreeN.succ (countL cs)))
    rw [TreeR.ofQ_add,TreeR.ofQ_one,add_comm]
  rw [h,← TreeR.ofQ_mul]
  rw [inv_mul_cancel' (natCast_succ_ne_zero (TreeN.succ (countL cs))),TreeR.ofQ_one]

theorem p3bw_adjacent_two_center_captured (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (hcount : countL cs = countL ds) :
    let U := p3bwTwoCenterFit p (p3boMarkedNormal p v cs) (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds) (p3bwTwoCenterFactor cs)
    E U U = p3bwTwoCenterFactor cs * (𝟙+𝟙) := by
  dsimp only
  have hb := p3bw_marked_normal_energy p (omegaStep TreeN.zero v c) ds hd
  rw [← hcount] at hb
  exact p3bw_two_center_fit_energy p _ _ _ _ (p3bw_marked_normal_energy p v cs hc) hb
    (p3bo_adjacent_normal_pair p v c cs ds hc hd he) (p3bw_two_center_factor_normalizes cs)

theorem p3bw_adjacent_two_center_orthogonal (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (hcount : countL cs = countL ds) :
    let U := p3bwTwoCenterFit p (p3boMarkedNormal p v cs) (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds) (p3bwTwoCenterFactor cs)
    E U (df (r163EdgeUnit p (v,c)) U) = 𝟘 := by
  dsimp only
  have h := p3bw_adjacent_two_center_normal_equations p v c cs ds hc hd he hcount _ (p3bw_two_center_factor_normalizes cs)
  dsimp only at h
  let A := p3boMarkedNormal p v cs
  let B := p3boMarkedNormal p (omegaStep TreeN.zero v c) ds
  let U := p3bwTwoCenterFit p A B (p3bwTwoCenterFactor cs)
  change E (sc (p3bwTwoCenterFactor cs) (df A B)) (df (r163EdgeUnit p (v,c)) U) = 𝟘
  change E A (df (r163EdgeUnit p (v,c)) U) = 𝟘 ∧ E B (df (r163EdgeUnit p (v,c)) U) = 𝟘 at h
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_left,h.1,h.2,neg_zero,add_zero,mul_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bw_marked_normal_energy
#print axioms LocalStar.Rootless.p3bw_marked_unit_parent_pair

#print axioms LocalStar.Rootless.p3bwTwoCenterFit
#print axioms LocalStar.Rootless.p3bw_two_center_pair_left
#print axioms LocalStar.Rootless.p3bw_two_center_pair_right
#print axioms LocalStar.Rootless.p3bw_two_center_fit_energy
#print axioms LocalStar.Rootless.p3bw_two_center_residual_pairs
#print axioms LocalStar.Rootless.p3bw_adjacent_two_center_normal_equations
#print axioms LocalStar.Rootless.p3bwTwoCenterFactor
#print axioms LocalStar.Rootless.p3bw_two_center_factor_normalizes
#print axioms LocalStar.Rootless.p3bw_adjacent_two_center_captured
#print axioms LocalStar.Rootless.p3bw_adjacent_two_center_orthogonal
