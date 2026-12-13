import Phase3_0146.OutputRecord
import Phase3_0148.IntrinsicAuxCompletion

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "subV" => omegaHaarCompletion_difference
local notation "zV" => omegaHaarCompletion_zero
local notation "fr" => r169Frame
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : Node))
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "i" => p3raIncoming
local notation "r" => p3csEmitted
local notation "L" => p3csStep
local notation "B" => p3caBack
local notation "n3" => TreeN.succ (TreeN.succ TreeN.one)
local notation "n4" => TreeN.succ n3
local notation "n5" => TreeN.succ n4
local notation "c" => TreeR.ofQ ((natCast n4 : QStar)*inv (natCast n5))
local notation "dQ" => ((natCast n3 : QStar)*inv (natCast n5))
local notation "d" => TreeR.ofQ dQ

structure P3tsLinear (o : Node) (P : H o → Prop) : Prop where
  zero : P (zV o)
  add : ∀ {x y}, P x → P y → P (ad o x y)
  scale : ∀ k {x}, P x → P (sc o k x)
  difference : ∀ {x y}, P x → P y → P (subV o x y)

theorem p3ts_step_injective (z : TreeZ) {x y : H (oZ z)} (he : L z x = L z y) : x = y := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  rw [← p3cs_step_pair z w x, ← p3cs_step_pair z w y,he]

private theorem p3ts_scalar_mix (a b : TreeR QStar) :
    c*(c*a+d*b)+(-d)*((-d)*a+c*b) = a := by
  rw [left_distrib,left_distrib,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    neg_mul_neg, neg_mul, mul_comm d c,
    neg_mul (c*d) b, add_add_add_comm, add_neg_cancel, add_zero,
    ← right_distrib, add_comm (c*c) (d*d), p3ca_unit,one_mul]

theorem p3ts_back_held (z : TreeZ) :
    B z (hld z) = fr (oZ z) (hld z) (i z TreeN.zero) c (-d) := by
  apply p3ts_step_injective z
  rw [p3ca_step_back, p3tb_linear_frame (oZ z) (L z) _ _ _ _ (p3ca_step_add z) (p3ca_step_scale z),
    p3ca_actual_h, show L z (i z TreeN.zero) = fr (oZ z) (hld z) (r z TreeN.zero) (-d) c from p3ca_actual_i z]
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  rw [r169Frame_pair_right,r169Frame_pair_right,r169Frame_pair_right,p3ts_scalar_mix]

private theorem p3ts_d_ne_zero : dQ ≠ 𝟘 :=
  of_decide_eq_false (inst := LocalStar.decEqK dQ 𝟘) rfl

private theorem p3ts_neg_d_ne_zero : (-dQ : QStar) ≠ 𝟘 := by
  intro h
  apply p3ts_d_ne_zero
  have hh := congrArg (fun x : QStar => -x) h
  rwa [neg_neg,neg_zero] at hh

private theorem p3ts_d_inv : TreeR.ofQ (inv dQ) * d = 𝟙 := by
  rw [← TreeR.ofQ_mul, TField.inv_mul_cancel' p3ts_d_ne_zero, TreeR.ofQ_one]

private theorem p3ts_neg_d_inv : TreeR.ofQ (inv (-dQ)) * (-d) = 𝟙 := by
  rw [← TreeR.ofQ_neg, ← TreeR.ofQ_mul, TField.inv_mul_cancel' p3ts_neg_d_ne_zero, TreeR.ofQ_one]

theorem p3ts_extract_second (o : Node) (P : H o → Prop)
    (hP : P3tsLinear o P) (x y : H o) (a b k : TreeR QStar) (hb : k*b = 𝟙)
    (hx : P x) (hF : P (fr o x y a b)) : P y := by
  have he : sc o k (subV o (fr o x y a b) (sc o a x)) = y := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right,
      r169Frame_pair_right, omegaHaarCompletion_pair_scale_right,
      add_comm (a * ip o w x) (b * ip o w y), add_assoc, add_neg_cancel, add_zero,
      ← mul_assoc, hb, one_mul]
  rw [← he]
  exact hP.scale _ (hP.difference hF (hP.scale _ hx))

theorem p3ts_all_incoming (z : TreeZ) (P : H (oZ z) → Prop)
    (hP : P3tsLinear (oZ z) P) (hh : P (hld z))
    (hB : ∀ x, P x → P (B z x)) (k : TreeN) : P (i z k) := by
  induction k with
  | nil =>
      exact p3ts_extract_second (oZ z) P hP (hld z) _ c (-d) _ p3ts_neg_d_inv hh
        ((congrArg P (p3ts_back_held z)).mp (hB _ hh))
  | cons _ k ih =>
      change P (B z (i z k))
      exact hB _ ih

theorem p3ts_all_outgoing (z : TreeZ) (P : H (oZ z) → Prop)
    (hP : P3tsLinear (oZ z) P) (hh : P (hld z))
    (hL : ∀ x, P x → P (L z x)) (k : TreeN) : P (r z k) := by
  induction k with
  | nil =>
      exact p3ts_extract_second (oZ z) P hP (hld z) _ c d _ p3ts_d_inv hh
        ((congrArg P (p3ca_actual_h z)).mp (hL _ hh))
  | cons _ k ih =>
      change P (r z (TreeN.succ k))
      rw [← p3cs_actual_shift]
      exact hL _ ih

theorem p3ts_reducing_contains_bank (z : TreeZ) (P : H (oZ z) → Prop)
    (hP : P3tsLinear (oZ z) P) (hh : P (hld z))
    (hB : ∀ x, P x → P (B z x)) (hL : ∀ x, P x → P (L z x)) :
    (∀ k, P (i z k)) ∧ ∀ k, P (r z k) :=
  ⟨p3ts_all_incoming z P hP hh hB, p3ts_all_outgoing z P hP hh hL⟩

def P3tsClosed (o : Node) (P : H o → Prop) : Prop :=
  ∀ (u : TreeN → H o) (v : H o), OmegaHaarCompletionConverges o u v → (∀ n, P (u n)) → P v

theorem p3ts_back_step (z : TreeZ) (x : H (oZ z)) : B z (L z x) = x :=
  p3or_back_step z x

theorem p3ts_main_inlet_seed (z : TreeZ) (k : TreeN) :
    p3icInlet z (L z (i z TreeN.zero)) k = i z k := by
  induction k with
  | nil => exact p3ts_back_step z (i z TreeN.zero)
  | cons _ k ih =>
      change B z (p3icInlet z (L z (i z TreeN.zero)) k) = B z (i z k)
      exact congrArg (B z) ih

theorem p3ts_finite_incoming_sum (z : TreeZ) (P : H (oZ z) → Prop)
    (hP : P3tsLinear (oZ z) P) (hh : P (hld z)) (hB : ∀ x, P x → P (B z x))
    (F : List TreeN) (a : TreeN → TreeR QStar) :
    P (p3bFiniteLinearSum (oZ z) F (i z) a) := by
  induction F with
  | nil => exact hP.zero
  | cons j F ih =>
      exact hP.add (hP.scale (a j) (p3ts_all_incoming z P hP hh hB j)) ih

theorem p3ts_closed_contains_signed_geometric (z : TreeZ) (P : H (oZ z) → Prop)
    (hP : P3tsLinear (oZ z) P) (hC : P3tsClosed (oZ z) P)
    (hh : P (hld z)) (hB : ∀ x, P x → P (B z x)) (sgn : TreeN → Bool) :
    ∃ V : H (oZ z), P V ∧ OmegaHaarCompletionConverges (oZ z)
      (p3icPrefix (oZ z) (i z) (p3icCoeff sgn)) V ∧
      (∀ j, ip (oZ z) (i z j) V = p3icCoeff sgn j) ∧
      ip (oZ z) V V = 𝟙 ∧ ip (oZ z) (hld z) V = 𝟘 := by
  have he : p3icInlet z (L z (i z TreeN.zero)) = i z := funext (p3ts_main_inlet_seed z)
  have ex := p3ic_complete_actual_inlet z (L z (i z TreeN.zero)) sgn
    (fun j => by rw [he]; exact p3ra_i_unit z j)
    (fun j k h => by rw [he]; exact p3ra_i_orth z j k h)
  rw [he] at ex
  obtain ⟨V,hV,hCoeff⟩ := ex
  refine ⟨V, hC _ V hV ?_, hV, hCoeff, ?_, ?_⟩
  · intro n
    exact p3ts_finite_incoming_sum z P hP hh hB (p3gPrefix n) (p3icCoeff sgn)
  · exact p3ic_energy_one (oZ z) (i z) sgn (p3ra_i_unit z) (p3ra_i_orth z) V hV
  · exact p3ic_outside_orth (oZ z) (i z) (p3icCoeff sgn) (hld z) V hV (p3ra_h_i z)

theorem p3ts_closed_contains_geometric (z : TreeZ) (P : H (oZ z) → Prop)
    (hP : P3tsLinear (oZ z) P) (hC : P3tsClosed (oZ z) P)
    (hh : P (hld z)) (hB : ∀ x, P x → P (B z x)) :
    ∃ V : H (oZ z), P V ∧ (∀ j, ip (oZ z) (i z j) V = d * p3icPow c j) ∧
      ip (oZ z) V V = 𝟙 ∧ ip (oZ z) (hld z) V = 𝟘 := by
  obtain ⟨V,hV,_,he,hu,ho⟩ := p3ts_closed_contains_signed_geometric z P hP hC hh hB (fun _ => false)
  exact ⟨V,hV,he,hu,ho⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ts_step_injective
#print axioms LocalStar.Rootless.p3ts_back_held
#print axioms LocalStar.Rootless.p3ts_extract_second
#print axioms LocalStar.Rootless.p3ts_all_incoming
#print axioms LocalStar.Rootless.p3ts_all_outgoing
#print axioms LocalStar.Rootless.p3ts_reducing_contains_bank
#print axioms LocalStar.Rootless.p3ts_back_step
#print axioms LocalStar.Rootless.p3ts_main_inlet_seed
#print axioms LocalStar.Rootless.p3ts_finite_incoming_sum
#print axioms LocalStar.Rootless.p3ts_closed_contains_signed_geometric
#print axioms LocalStar.Rootless.p3ts_closed_contains_geometric
