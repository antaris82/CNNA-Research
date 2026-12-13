import Phase3_0067.CoupledAlgebra
import Rootless_Global.G616HaarNestedShellFrames

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "w" => omegaStep TreeN.zero v c
local notation "e" => r163EdgeUnit p (v,c)
local notation "C" => p3bqOutgoingNormal p v c
local notation "F" => omegaMarkedStarEdges w

theorem p3br_outgoing_as_sum : C cs = r164EdgeSum p (F cs) (fun _ => 𝟙) := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  unfold p3bqOutgoingNormal p3boMarkedNormal r164ShellNormal
  rw [omegaHaarCompletion_pair_add_right,r164EdgeSum_pair_right,r164EdgeSum_pair_right]
  change (r164MarkedShellSign w (omegaParent TreeN.zero w,omegaIncoming TreeN.zero w) *
    r164EdgeCoord p Y (omegaParent TreeN.zero w,omegaIncoming TreeN.zero w) +
    SComplex.sumRL (F cs) (fun f => r164MarkedShellSign w f * r164EdgeCoord p Y f)) + E Y e = _
  have hs : ∀ f, InL f (F cs) → r164MarkedShellSign w f = 𝟙 := by
    intro f hf
    obtain ⟨d,_,he⟩ := inL_mapL_inv hf
    unfold r164MarkedShellSign
    apply ite_eq_right
    intro he'
    exact omega_parent_ne_self TreeN.zero w ((congrArg Prod.fst he').symm.trans (congrArg Prod.fst he))
  rw [SComplex.sumRL_congr (F cs) (fun f hf => congrArg (fun z => z * r164EdgeCoord p Y f) (hs f hf)),
    show r164MarkedShellSign w (omegaParent TreeN.zero w,omegaIncoming TreeN.zero w) = -𝟙 from ite_eq_left rfl,
    omegaChildStar_parentEdge TreeN.zero v c,neg_mul,one_mul]
  change (-E Y e + _) + E Y e = _
  rw [add_comm (-E Y e),add_assoc,neg_add_cancel,add_zero]

theorem p3br_outgoing_coord_in (hc : NodupL cs) (f : OmegaOrientedEdge TreeN.zero) (hf : InL f (F cs)) :
    r164EdgeCoord p (C cs) f = 𝟙 := by
  rw [p3br_outgoing_as_sum p v c cs,r164EdgeSum_coord_in p _ (r164MarkedOutgoing_nodup w cs hc) _ f hf]

theorem p3br_outgoing_coord_out (hc : NodupL cs) (f : OmegaOrientedEdge TreeN.zero) (hf : ¬ InL f (F cs)) :
    r164EdgeCoord p (C cs) f = 𝟘 := by
  rw [p3br_outgoing_as_sum p v c cs,r164EdgeSum_coord_out p _ (r164MarkedOutgoing_nodup w cs hc) _ f hf]

theorem p3br_outgoing_nested_pair (hd : NodupL ds) (hsub : ∀ i, InL i cs → InL i ds) :
    E (C cs) (C ds) = TreeR.ofQ (natCast (countL cs)) := by
  rw [omegaHaarCompletion_pair_comm p (C cs) (C ds),p3br_outgoing_as_sum p v c cs,r164EdgeSum_pair_right]
  have h : ∀ f, InL f (F cs) → (𝟙 : TreeR QStar) * r164EdgeCoord p (C ds) f = 𝟙 := by
    intro f hf
    obtain ⟨i,hi,he⟩ := inL_mapL_inv hf
    rw [one_mul]
    apply p3br_outgoing_coord_in p v c ds hd f
    rw [he]
    exact inL_mapL (fun j => (w,j)) (hsub i hi)
  rw [SComplex.sumRL_congr (F cs) h,r164RealSumOnes]
  exact congrArg (fun n => TreeR.ofQ (natCast n : QStar))
    (LocalStar.countL_mapL (fun j => (w,j)) cs)
  -- Hostkorrektur 3.0068: Induktion (generalisierte hsub/h) durch Bestandslemma ersetzt
  -- (zeilenerhaltend)

theorem p3br_outgoing_normalized_cross (hd : NodupL ds) (hsub : ∀ i, InL i cs → InL i ds)
    (r s : TreeR QStar) :
    E (omegaHaarCompletion_scale p r (C cs)) (omegaHaarCompletion_scale p s (C ds)) =
      (r*s)*TreeR.ofQ (natCast (countL cs)) := by
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,p3br_outgoing_nested_pair p v c cs ds hd hsub,mul_assoc]

theorem p3br_normal_nested_pair (hc : NodupL cs) (hd : NodupL ds) (hsub : ∀ i, InL i cs → InL i ds) :
    E (p3boMarkedNormal p w cs) (p3boMarkedNormal p w ds) = TreeR.ofQ (natCast (countL cs)) + 𝟙 := by
  have h := p3br_outgoing_nested_pair p v c cs ds hd hsub
  unfold p3bqOutgoingNormal at h
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    p3bq_incoming_normal_pair p v c cs hc,omegaHaarCompletion_pair_comm p e (p3boMarkedNormal p w ds),
    p3bq_incoming_normal_pair p v c ds hd,r163EdgeUnit_pair_self,neg_add_cancel,add_zero] at h
  have h' := congrArg (fun x : TreeR QStar => x + 𝟙) h
  rw [add_assoc,neg_add_cancel,add_zero] at h'
  exact h'

theorem p3br_outgoing_permutation (hc : NodupL cs) (hd : NodupL ds) (h : ∀ i, InL i cs ↔ InL i ds) :
    C cs = C ds := by
  rw [p3br_outgoing_as_sum p v c cs,p3br_outgoing_as_sum p v c ds]
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [r164EdgeSum_pair_right,r164EdgeSum_pair_right]
  apply SComplex.sumRL_perm (r164MarkedOutgoing_nodup w cs hc) (r164MarkedOutgoing_nodup w ds hd)
  intro f
  constructor
  · intro hf
    obtain ⟨i,hi,he⟩ := inL_mapL_inv hf
    rw [he]
    exact inL_mapL (fun j => (w,j)) ((h i).mp hi)
  · intro hf
    obtain ⟨i,hi,he⟩ := inL_mapL_inv hf
    rw [he]
    exact inL_mapL (fun j => (w,j)) ((h i).mpr hi)

theorem p3br_outgoing_normalized_distance (hc : NodupL cs) (hd : NodupL ds) (hsub : ∀ i, InL i cs → InL i ds)
    (r s : TreeR QStar) (hr : (r*r)*TreeR.ofQ (natCast (countL cs)) = 𝟙)
    (hs : (s*s)*TreeR.ofQ (natCast (countL ds)) = 𝟙) :
    let A := omegaHaarCompletion_scale p r (C cs)
    let B := omegaHaarCompletion_scale p s (C ds)
    let D := omegaHaarCompletion_difference p A B
    let z := (r*s)*TreeR.ofQ (natCast (countL cs))
    E D D = (𝟙 + -z) + (𝟙 + -z) := by
  dsimp only
  let A := omegaHaarCompletion_scale p r (C cs)
  let B := omegaHaarCompletion_scale p s (C ds)
  let z := (r*s)*TreeR.ofQ (natCast (countL cs))
  have ha : E A A = 𝟙 := (p3br_outgoing_normalized_cross p v c cs cs hc (fun _ h => h) r r).trans hr
  have hb : E B B = 𝟙 := (p3br_outgoing_normalized_cross p v c ds ds hd (fun _ h => h) s s).trans hs
  have hab : E A B = z := p3br_outgoing_normalized_cross p v c cs ds hd hsub r s
  change E (omegaHaarCompletion_difference p A B) (omegaHaarCompletion_difference p A B) = (𝟙 + -z) + (𝟙 + -z)
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,ha,hb,hab,omegaHaarCompletion_pair_comm p B A,hab,neg_add,neg_neg,add_comm (-z) 𝟙]

end

theorem p3br_distinct_incoming_centres (v u : OmegaNode TreeN.zero) (c d : TreeN)
    (hne : (v,c) ≠ (u,d)) : omegaStep TreeN.zero v c ≠ omegaStep TreeN.zero u d := by
  intro h
  apply hne
  calc
    (v,c) = (omegaParent TreeN.zero (omegaStep TreeN.zero v c),omegaIncoming TreeN.zero (omegaStep TreeN.zero v c)) :=
      (omegaChildStar_parentEdge TreeN.zero v c).symm
    _ = (omegaParent TreeN.zero (omegaStep TreeN.zero u d),omegaIncoming TreeN.zero (omegaStep TreeN.zero u d)) :=
      congrArg (fun w => (omegaParent TreeN.zero w,omegaIncoming TreeN.zero w)) h
    _ = (u,d) := omegaChildStar_parentEdge TreeN.zero u d

theorem p3br_outgoing_distinct_centres (p v u : OmegaNode TreeN.zero) (c d : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hne : (v,c) ≠ (u,d)) :
    omegaHaarCompletion_pair p (p3bqOutgoingNormal p v c cs) (p3bqOutgoingNormal p u d ds) = 𝟘 := by
  rw [p3br_outgoing_as_sum p u d ds,r164EdgeSum_pair_right]
  apply SComplex.sumRL_eq_zero
  intro f hf
  rw [one_mul]
  apply p3br_outgoing_coord_out p v c cs hc f
  intro hg
  obtain ⟨i,_,he⟩ := inL_mapL_inv hg
  obtain ⟨j,_,hf'⟩ := inL_mapL_inv hf
  exact p3br_distinct_incoming_centres v u c d hne (congrArg Prod.fst (he.symm.trans hf'))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3br_outgoing_as_sum
#print axioms LocalStar.Rootless.p3br_outgoing_coord_in
#print axioms LocalStar.Rootless.p3br_outgoing_coord_out
#print axioms LocalStar.Rootless.p3br_outgoing_nested_pair
#print axioms LocalStar.Rootless.p3br_outgoing_normalized_cross

#print axioms LocalStar.Rootless.p3br_normal_nested_pair
#print axioms LocalStar.Rootless.p3br_outgoing_permutation

#print axioms LocalStar.Rootless.p3br_outgoing_normalized_distance

#print axioms LocalStar.Rootless.p3br_distinct_incoming_centres
#print axioms LocalStar.Rootless.p3br_outgoing_distinct_centres
