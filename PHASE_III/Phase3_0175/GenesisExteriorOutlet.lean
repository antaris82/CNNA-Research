import Phase3_0174.GenesisHaarExteriorReturn
import Phase3_0174.GenesisParallelCommutation
import Phase3_0115.PrimitiveObservation

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "a" => (fun p => r249Base p o)
local notation "d" => (fun p => r249Deep p o (s (s (s TreeN.one))) [p3daBinaryChild,p3daBinaryChild])
local notation "q" => (s (s (s TreeN.one)))
local notation "c" => p3daBinaryChild
local notation "U" => ffOutsideU
local notation "eta" => ffOutsideEta
local notation "h" => ffOutsideHidden

private theorem ff_outlet_angle (p : N) : OmegaHaarAngleMode p (a p) (d p) r247L4 (eta p) := by
  refine ⟨r249_eta_fixed p o [c,c], ?_⟩
  have he := r249_eta_eigen p o q (TreeN.zero_le _) [c,c]
  change omegaHaarAngle p (a p) (d p) (eta p) = S p (r249CL o q [c,c]) (eta p) at he
  rw [cnnaMixedBinarySixAngle] at he
  exact he

def ffOutletNormQ : QStar := (𝟙 + -r240LambdaQ6) * (r240LambdaQ6 * r249NormSq o (s (s o)))

theorem ff_outlet_hidden_norm (p : N) : B p (h p) (h p) = ofQ ffOutletNormQ := by
  have hh := cnna_primitive_transverse_norm p (a p) (d p) r247L4 (eta p) (ff_outlet_angle p)
  change B p (h p) (h p) = (𝟙 + -r247L4) * (r247L4 * B p (eta p) (eta p)) at hh
  rw [show B p (eta p) (eta p) = ofQ (r249NormSq o (s (s o))) from r249_eta_norm p o [c,c]] at hh
  unfold ffOutletNormQ
  change B p (h p) (h p) = ofQ ((𝟙 + -r240LambdaQ6) * (r240LambdaQ6 * r249NormSq o (s (s o))))
  rw [hh]
  change (ofQ (𝟙 : QStar) + -ofQ r240LambdaQ6) * (ofQ r240LambdaQ6 * ofQ (r249NormSq o (s (s o)))) = _
  rw [← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_mul]

private def ffOutletEighth : QStar := eps (K := QStar) (s (s TreeN.one))
private def ffOutletA : QStar := (𝟙+𝟙+𝟙 : QStar)*ffOutletEighth
private def ffOutletB : QStar := (𝟙+𝟙 : QStar)*ffOutletEighth

private theorem ffOutletNormSqVal : r249NormSq o (s (s o)) = 𝟙 + r240LambdaQ6 :=
  of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
private theorem ffOutletLamEighth : r240LambdaQ6 = (𝟙+𝟙 : QStar)*ffOutletEighth :=
  of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
private theorem ffOutletEightEighth : ((𝟙+𝟙)+(𝟙+𝟙)+((𝟙+𝟙)+(𝟙+𝟙)) : QStar)*ffOutletEighth = 𝟙 :=
  of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
private def ffOutletX : PE := PE.var o
private def ffOutletTwo : PE := PE.one + PE.one
-- (1-2x)(2x)(1+2x) = 15x^2 + x(1-8x)(2+x); the last term vanishes because 8x = 1 (x = 1/8)
private theorem ffOutletCert : polyCheck
    ((PE.one + -(ffOutletTwo*ffOutletX)) * ((ffOutletTwo*ffOutletX) * (PE.one + ffOutletTwo*ffOutletX)))
    (((PE.one+PE.one+PE.one)*ffOutletX*((PE.one+PE.one+PE.one)*ffOutletX) +
      (ffOutletTwo*ffOutletX*(ffOutletTwo*ffOutletX) + (ffOutletX*ffOutletX + ffOutletX*ffOutletX))) +
      ffOutletX*((PE.one + -((ffOutletTwo+ffOutletTwo+(ffOutletTwo+ffOutletTwo))*ffOutletX))*(ffOutletTwo+ffOutletX))) = true := by
  decide +kernel
theorem ff_outlet_four_square_certificate :
    ffOutletNormQ = ffOutletA*ffOutletA + (ffOutletB*ffOutletB +
      (ffOutletEighth*ffOutletEighth + ffOutletEighth*ffOutletEighth)) := by
  have hc := polyCheck_sound (ρ := lookup [ffOutletEighth]) ffOutletCert
  change (𝟙 + -((𝟙+𝟙)*ffOutletEighth)) * (((𝟙+𝟙)*ffOutletEighth) * (𝟙 + (𝟙+𝟙)*ffOutletEighth)) =
    ((𝟙+𝟙+𝟙)*ffOutletEighth*((𝟙+𝟙+𝟙)*ffOutletEighth) +
      ((𝟙+𝟙)*ffOutletEighth*((𝟙+𝟙)*ffOutletEighth) + (ffOutletEighth*ffOutletEighth + ffOutletEighth*ffOutletEighth))) +
      ffOutletEighth*((𝟙 + -(((𝟙+𝟙)+(𝟙+𝟙)+((𝟙+𝟙)+(𝟙+𝟙)))*ffOutletEighth))*((𝟙+𝟙)+ffOutletEighth)) at hc
  rw [ffOutletEightEighth,add_neg_cancel,zero_mul,mul_zero,add_zero] at hc
  unfold ffOutletNormQ
  rw [ffOutletNormSqVal,ffOutletLamEighth]
  exact hc

def ffOutletPacket (p : N) (u v w z : H p) : H p :=
  A p (S p (ofQ ffOutletA) u) (A p (S p (ofQ ffOutletB) v)
    (A p (S p (ofQ ffOutletEighth) w) (S p (ofQ ffOutletEighth) z)))

theorem ff_outlet_packet_norm (p : N) (u v w z : H p)
    (hu : B p u u = 𝟙) (hv : B p v v = 𝟙) (hw : B p w w = 𝟙) (hz : B p z z = 𝟙)
    (huv : B p u v = 𝟘) (huw : B p u w = 𝟘) (huz : B p u z = 𝟘)
    (hvw : B p v w = 𝟘) (hvz : B p v z = 𝟘) (hwz : B p w z = 𝟘) :
    B p (ffOutletPacket p u v w z) (ffOutletPacket p u v w z) = ofQ ffOutletNormQ := by
  unfold ffOutletPacket
  have hvu := (omegaHaarCompletion_pair_comm p v u).trans huv
  have hwu := (omegaHaarCompletion_pair_comm p w u).trans huw
  have hzu := (omegaHaarCompletion_pair_comm p z u).trans huz
  have hwv := (omegaHaarCompletion_pair_comm p w v).trans hvw
  have hzv := (omegaHaarCompletion_pair_comm p z v).trans hvz
  have hzw := (omegaHaarCompletion_pair_comm p z w).trans hwz
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    hu,hv,hw,hz,huv,huw,huz,hvw,hvz,hwz,hvu,hwu,hzu,hwv,hzv,hzw,
    mul_zero,mul_one,zero_add,add_zero]
  simp only [← ofQ_mul,← ofQ_add]
  rw [← ff_outlet_four_square_certificate]

def ffOutletRankReflection (p : N) (k : R) (v x : H p) : H p :=
  D p x (S p (k * B p v x) v)

theorem ff_outlet_rank_adjoint (p : N) (k : R) (v x y : H p) :
    B p x (ffOutletRankReflection p k v y) = B p (ffOutletRankReflection p k v x) y := by
  unfold ffOutletRankReflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_comm p x v,mul_assoc,mul_assoc,mul_comm (B p v y) (B p v x)]

theorem ff_outlet_rank_flip (p : N) (k : R) (v x : H p)
    (hk : k * B p v v = 𝟙+𝟙) :
    B p v (ffOutletRankReflection p k v x) = -(B p v x) := by
  unfold ffOutletRankReflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    mul_comm k (B p v x),mul_assoc,hk,left_distrib,mul_one,neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem ff_outlet_rank_involutive (p : N) (k : R) (v x : H p)
    (hk : k * B p v v = 𝟙+𝟙) :
    ffOutletRankReflection p k v (ffOutletRankReflection p k v x) = x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (D p (ffOutletRankReflection p k v x)
    (S p (k * B p v (ffOutletRankReflection p k v x)) v)) = B p z x
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    ff_outlet_rank_flip p k v x hk]
  unfold ffOutletRankReflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    mul_neg,neg_mul,neg_neg,add_assoc,neg_add_cancel,add_zero]

theorem ff_outlet_rank_pair (p : N) (k : R) (v x y : H p)
    (hk : k * B p v v = 𝟙+𝟙) :
    B p (ffOutletRankReflection p k v x) (ffOutletRankReflection p k v y) = B p x y := by
  rw [← ff_outlet_rank_adjoint,ff_outlet_rank_involutive p k v y hk]

theorem ff_outlet_rank_pass (p : N) (k : R) (v x : H p) (hv : B p v x = 𝟘) :
    ffOutletRankReflection p k v x = x := by
  unfold ffOutletRankReflection
  rw [hv,mul_zero,omegaHaarCompletion_scale_zero,p3gp_difference_zero_right]

private def ffOutletP0 : PE := PE.var o
private def ffOutletP1 : PE := PE.var (s o)
private def ffOutletP2 : PE := PE.var (s (s o))
private def ffOutletP3 : PE := PE.var (s (s (s o)))
private def ffOutletP4 : PE := PE.var (s (s (s (s o))))
private def ffOutletP5 : PE := PE.var (s (s (s (s (s o)))))

private theorem ffOutletScaleCert : polyCheck
    (ffOutletP0*ffOutletP2 + -((ffOutletP1*(ffOutletP0*ffOutletP3))*ffOutletP4))
    (ffOutletP0*(ffOutletP2 + -((ffOutletP1*ffOutletP3)*ffOutletP4))) = true := by decide +kernel

private theorem ffOutletAddCert : polyCheck
    ((ffOutletP0+ffOutletP1) + -((ffOutletP2*(ffOutletP3+ffOutletP4))*ffOutletP5))
    ((ffOutletP0 + -((ffOutletP2*ffOutletP3)*ffOutletP5)) +
      (ffOutletP1 + -((ffOutletP2*ffOutletP4)*ffOutletP5))) = true := by decide +kernel

theorem ff_outlet_rank_scale (p : N) (k t : R) (v x : H p) :
    ffOutletRankReflection p k v (S p t x) = S p t (ffOutletRankReflection p k v x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold ffOutletRankReflection
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  exact polyCheck_sound (ρ := lookup [t,k,B p z x,B p v x,B p z v]) ffOutletScaleCert

theorem ff_outlet_rank_add (p : N) (k : R) (v x y : H p) :
    ffOutletRankReflection p k v (A p x y) = A p (ffOutletRankReflection p k v x) (ffOutletRankReflection p k v y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold ffOutletRankReflection
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (ρ := lookup [B p z x,B p z y,k,B p v x,B p v y,B p z v]) ffOutletAddCert

theorem ff_outlet_matched_swap (p : N) (k : R) (u v : H p)
    (hu : k * B p u u = 𝟙) (hv : B p v u = 𝟘) :
    ffOutletRankReflection p k (D p u v) u = v := by
  unfold ffOutletRankReflection
  rw [omegaHaarCompletion_pair_difference_left,hv,neg_zero,add_zero,hu,omegaHaarCompletion_scale_one]
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem ff_outlet_matched_reflection (p : N) (k : R) (u v : H p)
    (hu : k * B p u u = 𝟙) (hm : B p v v = B p u u) (hv : B p v u = 𝟘) :
    k * B p (D p u v) (D p u v) = 𝟙+𝟙 := by
  have hz := (omegaHaarCompletion_pair_comm p u v).trans hv
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,hv,hz,hm,neg_zero,add_zero,zero_add,neg_neg,left_distrib,hu]

def ffOutletStep (p : N) (k : R) (v : H p) (T : H p → H p) (x : H p) : H p :=
  T (ffOutletRankReflection p k (D p (h p) v) (U p x))

theorem ff_outlet_step_eta (p : N) (k : R) (v w : H p) (T : H p → H p)
    (hu : k * B p (h p) (h p) = 𝟙) (hv : B p v (h p) = 𝟘)
    (he : B p (D p (h p) v) (eta p) = 𝟘)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ t x, T (S p t x) = S p t (T x))
    (hf : T (eta p) = eta p) (ht : T v = w) :
    ffOutletStep p k v T (eta p) = A p (S p ffOutsideDecay (eta p)) (S p (-omegaRealTwo) w) := by
  unfold ffOutletStep
  rw [ff_outside_eta_step,ff_outlet_rank_add,ff_outlet_rank_scale,ff_outlet_rank_scale,
    ff_outlet_rank_pass p k _ _ he,ff_outlet_matched_swap p k _ _ hu hv,
    ha,hs,hs,hf,ht]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_outlet_hidden_norm
#print axioms LocalStar.Rootless.ff_outlet_four_square_certificate
#print axioms LocalStar.Rootless.ff_outlet_packet_norm
#print axioms LocalStar.Rootless.ff_outlet_rank_adjoint
#print axioms LocalStar.Rootless.ff_outlet_rank_flip
#print axioms LocalStar.Rootless.ff_outlet_rank_involutive
#print axioms LocalStar.Rootless.ff_outlet_rank_pair
#print axioms LocalStar.Rootless.ff_outlet_rank_pass
#print axioms LocalStar.Rootless.ff_outlet_rank_scale
#print axioms LocalStar.Rootless.ff_outlet_rank_add
#print axioms LocalStar.Rootless.ff_outlet_matched_swap
#print axioms LocalStar.Rootless.ff_outlet_matched_reflection
#print axioms LocalStar.Rootless.ff_outlet_step_eta
