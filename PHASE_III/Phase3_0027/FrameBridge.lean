import Phase3_0026.QuaternionPath
import Phase3_0012.FrameResponse
import Phase3_0008.PairSpaceLaws
import Phase3_0009.PairDynamics

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "F" => p3fFrame4 o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n3" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
local notation "ev" => p3gTwice
local notation "T" => p3zConjugatedJ o b x ρ n1 n2

def p3aaFrameLift (v : R175Coordinates) : V :=
  A₊ (A₊ (Aₛ v.y1 (u n0)) (Aₛ v.y2 (u n1))) (A₊ (Aₛ v.y3 (u n2)) (Aₛ v.y4 (u n3)))

def p3aaFrameRead (A : V) : R175Coordinates := ⟨c A n0,c A n1,c A n2,c A n3⟩

local notation "L" => p3aaFrameLift o b x ρ
local notation "C" => p3aaFrameRead o b x ρ

theorem p3aa_frame_lift_realize (v : R175Coordinates) : R (L v) = r175Embed o F v := by
  unfold p3aaFrameLift
  rw [p3h_pair_realize_add,p3h_pair_realize_add,p3h_pair_realize_add,
    p3h_pair_realize_scale,p3h_pair_realize_scale,p3h_pair_realize_scale,p3h_pair_realize_scale,
    p3i_pair_unit_realize,p3i_pair_unit_realize,p3i_pair_unit_realize,p3i_pair_unit_realize] <;> rfl

theorem p3aa_frame_read_realize (A : V) : C A = r175Coords o F (R A) := by
  apply Cliff.v4_ext
  · change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) n0) (R A) = _
    exact omegaHaarCompletion_pair_comm o (p3fUnitIncrement o b (x::ρ) n0) (R A)
  · change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) n1) (R A) = _
    exact omegaHaarCompletion_pair_comm o (p3fUnitIncrement o b (x::ρ) n1) (R A)
  · change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) n2) (R A) = _
    exact omegaHaarCompletion_pair_comm o (p3fUnitIncrement o b (x::ρ) n2) (R A)
  · change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) n3) (R A) = _
    exact omegaHaarCompletion_pair_comm o (p3fUnitIncrement o b (x::ρ) n3) (R A)

theorem p3aa_frame_read_lift (v : R175Coordinates) : C (L v) = v := by
  rw [p3aa_frame_read_realize,p3aa_frame_lift_realize,r175Coords_embed]

theorem p3aa_frame_lift_injective (v w : R175Coordinates) (h : L v = L w) : v = w := by
  have hh := congrArg C h
  rw [p3aa_frame_read_lift,p3aa_frame_read_lift] at hh
  exact hh

theorem p3aa_frame_lift_coeff_0 (v : R175Coordinates) : c (L v) n0 = v.y1 := by
  exact congrArg (fun w : R175Coordinates => w.y1) (p3aa_frame_read_lift o b x ρ v)

theorem p3aa_frame_lift_coeff_1 (v : R175Coordinates) : c (L v) n1 = v.y2 := by
  exact congrArg (fun w : R175Coordinates => w.y2) (p3aa_frame_read_lift o b x ρ v)

theorem p3aa_frame_lift_coeff_2 (v : R175Coordinates) : c (L v) n2 = v.y3 := by
  exact congrArg (fun w : R175Coordinates => w.y3) (p3aa_frame_read_lift o b x ρ v)

theorem p3aa_frame_lift_coeff_3 (v : R175Coordinates) : c (L v) n3 = v.y4 := by
  exact congrArg (fun w : R175Coordinates => w.y4) (p3aa_frame_read_lift o b x ρ v)

theorem p3aa_frame_lift_pair (v w : R175Coordinates) : p3hPairE o b x ρ (L v) (L w) =
    (v.y1*w.y1+v.y2*w.y2)+(v.y3*w.y3+v.y4*w.y4) := by
  unfold p3hPairE
  rw [p3aa_frame_lift_realize o b x ρ v,r175Embed_pair_left]
  change (v.y1*c (L w) n0+v.y2*c (L w) n1)+(v.y3*c (L w) n2+v.y4*c (L w) n3) = _
  rw [p3aa_frame_lift_coeff_0,p3aa_frame_lift_coeff_1,p3aa_frame_lift_coeff_2,p3aa_frame_lift_coeff_3]

theorem p3aa_frame_lift_outside (v : R175Coordinates) (k : TreeN) (h0 : k ≠ n0) (h1 : k ≠ n1) (h2 : k ≠ n2) (h3 : k ≠ n3) : c (L v) k = 𝟘 := by
  unfold p3aaFrameLift
  rw [p3i_coeff_add,p3i_coeff_add,p3i_coeff_add,p3i_coeff_scale,p3i_coeff_scale,p3i_coeff_scale,p3i_coeff_scale,
    p3j_unit_offdiag o b x ρ k n0 h0,p3j_unit_offdiag o b x ρ k n1 h1,p3j_unit_offdiag o b x ρ k n2 h2,p3j_unit_offdiag o b x ρ k n3 h3]
  simp only [mul_zero,add_zero]

private theorem p3aa_frame_outside_address (k : TreeN) (h0 : (p3gPairAddress k).1 ≠ n0) (h1 : (p3gPairAddress k).1 ≠ n1) :
    k ≠ n0 ∧ k ≠ n1 ∧ k ≠ n2 ∧ k ≠ n3 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h; exact h0 (congrArg (fun j => (p3gPairAddress j).1) h)
  · intro h; exact h0 (congrArg (fun j => (p3gPairAddress j).1) h)
  · intro h; exact h1 (congrArg (fun j => (p3gPairAddress j).1) h)
  · intro h; exact h1 (congrArg (fun j => (p3gPairAddress j).1) h)

private theorem p3aa_frame_lift_tail (v : R175Coordinates) (n : TreeN) (h0 : n ≠ n0) (h1 : n ≠ n1) :
    c (L v) (ev n) = 𝟘 ∧ c (L v) (TreeN.succ (ev n)) = 𝟘 := by
  have h (k : TreeN) (hk : (p3gPairAddress k).1 = n) : c (L v) k = 𝟘 := by
    have h' := p3aa_frame_outside_address k (fun he => h0 (hk.symm.trans he)) (fun he => h1 (hk.symm.trans he))
    exact p3aa_frame_lift_outside o b x ρ v k h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
  exact ⟨h _ (congrArg Prod.fst (p3g_address_even n)),h _ (congrArg Prod.fst (p3g_address_odd n))⟩

end

def p3aaFrameMix (a d : TreeR QStar) (v : R175Coordinates) : R175Coordinates :=
  ⟨-(a*v.y2+d*v.y3),a*v.y1+d*v.y4,-(a*v.y4)+d*v.y1,a*v.y3+ -(d*v.y2)⟩

theorem p3aa_quat_J_coords (v : R175Coordinates) : Cliff.actG 𝟙 𝟙 𝟙 𝟙 p3lQuatJ v = ⟨-v.y2,v.y1,-v.y4,v.y3⟩ := by
  cases v
  simp only [p3lQuatJ,Cliff.actG,Cliff.negB,Cliff.addB,r175E12,r175E34,zero_add,add_zero,neg_zero,mul_one,one_mul,zero_mul,neg_mul,neg_neg]

theorem p3aa_quat_I_coords (v : R175Coordinates) : Cliff.actG 𝟙 𝟙 𝟙 𝟙 p3lQuatI v = ⟨-v.y3,v.y4,v.y1,-v.y2⟩ := by
  cases v
  simp only [p3lQuatI,Cliff.actG,Cliff.negB,Cliff.addB,r175E13,r175E24,zero_add,add_zero,neg_zero,mul_one,one_mul,zero_mul,neg_mul,neg_neg]

theorem p3aa_frame_mix_quaternion (a d : TreeR QStar) (v : R175Coordinates) : p3aaFrameMix a d v =
    Cliff.addV4 (Cliff.smulV4 a (Cliff.actG 𝟙 𝟙 𝟙 𝟙 p3lQuatJ v)) (Cliff.smulV4 d (Cliff.actG 𝟙 𝟙 𝟙 𝟙 p3lQuatI v)) := by
  rw [p3aa_quat_J_coords,p3aa_quat_I_coords]
  apply Cliff.v4_ext
  · change -(a*v.y2+d*v.y3) = a*(-v.y2)+d*(-v.y3)
    rw [mul_neg,mul_neg,neg_add]
  · rfl
  · change -(a*v.y4)+d*v.y1 = a*(-v.y4)+d*v.y1
    rw [mul_neg]
  · change a*v.y3+ -(d*v.y2) = a*v.y3+d*(-v.y2)
    rw [mul_neg]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "F" => p3fFrame4 o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n3" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
local notation "ev" => p3gTwice
local notation "T" => p3zConjugatedJ o b x ρ n1 n2
local notation "L" => p3aaFrameLift o b x ρ
local notation "C" => p3aaFrameRead o b x ρ

theorem p3aa_conjugated_read (a d : TreeR QStar) (A : V) : C (T a d A) = p3aaFrameMix a d (C A) := by
  apply Cliff.v4_ext
  · exact p3z_quaternion_coeff_zero o b x ρ a d A
  · exact p3z_quaternion_coeff_one o b x ρ a d A
  · exact p3z_quaternion_coeff_two o b x ρ a d A
  · exact p3z_quaternion_coeff_three o b x ρ a d A

theorem p3aa_conjugated_frame_coords (a d : TreeR QStar) (A : V) : r175Coords o F (R (T a d A)) =
    p3aaFrameMix a d (r175Coords o F (R A)) := by
  rw [← p3aa_frame_read_realize,← p3aa_frame_read_realize]
  exact p3aa_conjugated_read o b x ρ a d A

theorem p3aa_conjugated_frame_lift (a d : TreeR QStar) (v : R175Coordinates) : T a d (L v) = L (p3aaFrameMix a d v) := by
  have h : C (T a d (L v)) = C (L (p3aaFrameMix a d v)) := by
    rw [p3aa_conjugated_read,p3aa_frame_read_lift,p3aa_frame_read_lift]
  apply p3h_pair_coefficient_ext o b x ρ
  intro k
  change c (T a d (L v)) k = c (L (p3aaFrameMix a d v)) k
  rcases p3i_index_cases k with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · by_cases h0 : n = n0
    · subst n; exact congrArg (fun w : R175Coordinates => w.y1) h
    · by_cases h1 : n = n1
      · subst n; exact congrArg (fun w : R175Coordinates => w.y3) h
      · rw [(p3z_quaternion_tail o b x ρ n h0 h1 a d (L v)).1,p3i_pair_J_even,
          (p3aa_frame_lift_tail o b x ρ v n h0 h1).2,neg_zero,(p3aa_frame_lift_tail o b x ρ (p3aaFrameMix a d v) n h0 h1).1]
  · by_cases h0 : n = n0
    · subst n; exact congrArg (fun w : R175Coordinates => w.y2) h
    · by_cases h1 : n = n1
      · subst n; exact congrArg (fun w : R175Coordinates => w.y4) h
      · rw [(p3z_quaternion_tail o b x ρ n h0 h1 a d (L v)).2,p3i_pair_J_odd,
          (p3aa_frame_lift_tail o b x ρ v n h0 h1).1,(p3aa_frame_lift_tail o b x ρ (p3aaFrameMix a d v) n h0 h1).2]

theorem p3aa_conjugated_frame_realize (a d : TreeR QStar) (v : R175Coordinates) :
    R (T a d (L v)) = r175Embed o F (Cliff.addV4 (Cliff.smulV4 a (Cliff.actG 𝟙 𝟙 𝟙 𝟙 p3lQuatJ v))
      (Cliff.smulV4 d (Cliff.actG 𝟙 𝟙 𝟙 𝟙 p3lQuatI v))) := by
  rw [p3aa_conjugated_frame_lift,p3aa_frame_lift_realize,p3aa_frame_mix_quaternion]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3aaFrameLift
#print axioms LocalStar.Rootless.p3aaFrameRead
#print axioms LocalStar.Rootless.p3aa_frame_lift_realize
#print axioms LocalStar.Rootless.p3aa_frame_read_realize
#print axioms LocalStar.Rootless.p3aa_frame_read_lift
#print axioms LocalStar.Rootless.p3aa_frame_lift_injective
#print axioms LocalStar.Rootless.p3aa_frame_lift_coeff_0
#print axioms LocalStar.Rootless.p3aa_frame_lift_coeff_1
#print axioms LocalStar.Rootless.p3aa_frame_lift_coeff_2
#print axioms LocalStar.Rootless.p3aa_frame_lift_coeff_3
#print axioms LocalStar.Rootless.p3aa_frame_lift_pair
#print axioms LocalStar.Rootless.p3aa_frame_lift_outside
#print axioms LocalStar.Rootless.p3aaFrameMix
#print axioms LocalStar.Rootless.p3aa_quat_J_coords
#print axioms LocalStar.Rootless.p3aa_quat_I_coords
#print axioms LocalStar.Rootless.p3aa_frame_mix_quaternion
#print axioms LocalStar.Rootless.p3aa_conjugated_read
#print axioms LocalStar.Rootless.p3aa_conjugated_frame_coords
#print axioms LocalStar.Rootless.p3aa_conjugated_frame_lift
#print axioms LocalStar.Rootless.p3aa_conjugated_frame_realize
