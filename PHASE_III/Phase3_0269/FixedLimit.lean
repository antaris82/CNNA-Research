import Phase3_0269.MomentGap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.MomentGap
namespace CNNA.FixedLimit

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival

def fixed (b n : TreeN) : C := outletFiniteMoment (R b) (rotor b) n
def eight : F := (𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))

theorem emission_eq (b : TreeN) : 𝟙+ -R b = ofQ (c109D b) := by
  rw [native_outlet_emission_factor,(c109_rational_bounds b).2.2.2.2]
  apply congrArg ofQ
  rw [cl104BetaSqQ,right_distrib (𝟙 : QStar) 𝟙 (ffGapAdjacent b),one_mul,mul_assoc]
  rfl

theorem norm_le_eight_over_arity_sq (b n : TreeN) :
    D (fixed b n) ≤ sq (eight*ofQ (c109T b)) := by
  have he := ofQ_le_ofQ (c109_rational_bounds b).2.2.2.1
  rw [← emission_eq] at he
  have hf : 𝟘 ≤ MomentGap.four := by
    have hu := TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar))
    exact c109_add_nonneg (c109_add_nonneg hu hu) (c109_add_nonneg hu hu)
  have hh := TreeR.mul_le_mul_of_nonneg_left hf he
  rw [mul_comm MomentGap.four,ofQ_mul,ofQ_mul] at hh
  have h4 : MomentGap.four = (𝟙+𝟙 : F)*(𝟙+𝟙) := by
    rw [right_distrib,one_mul]
    rfl
  have h16 : ofQ c109Sixteen = MomentGap.four*MomentGap.four := by
    rw [h4,c109Sixteen,ofQ_mul,ofQ_mul,ofQ_add,ofQ_one]
  rw [h16,← mul_assoc] at hh
  have hs : MomentGap.four*(MomentGap.four*MomentGap.four) = eight*eight := by
    rw [h4,eight,mul_mul_mul_comm (𝟙+𝟙 : F) (𝟙+𝟙) ((𝟙+𝟙)*(𝟙+𝟙))]
  rw [hs,mul_mul_mul_comm eight eight] at hh
  exact TreeR.le_trans (rotor_uniform_simple b n) hh

theorem eight_eps (k : TreeN) : eight * ofQ (eps (s (s (s k)))) = (ofQ (eps k) : F) := by
  rw [eight,mul_assoc,mul_assoc]
  simp only [right_distrib,one_mul,← ofQ_add,eps_succ_add]

theorem dyadic_norm (k b n : TreeN) (hb : TreeN.PathLE (twoPow (s (s (s k)))) b) :
    D (fixed b n) ≤ sq (ofQ (eps k)) := by
  have hp : natCast (K := QStar) (twoPow (s (s (s k)))) ≤ r249P b := by
    change natCast (K := QStar) (twoPow (s (s (s k)))) ≤ natCast (s (s b))
    exact TOField.natCast_le (TreeN.le_trans hb (TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b))))
  have he : ofQ (c109T b) ≤ (ofQ (eps (s (s (s k)))) : F) :=
    ofQ_le_ofQ (TOField.inv_le_inv (natCast_twoPow_pos _) hp)
  have ht := ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos b))
  rw [ofQ_zero] at ht
  have h2 := c109_add_nonneg (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
    (TreeR.le_of_lt TreeR.zero_lt_one)
  have h8 : 𝟘 ≤ eight := c109_mul_nonneg h2 (c109_mul_nonneg h2 h2)
  have hl := TreeR.mul_le_mul_of_nonneg_left h8 he
  rw [eight_eps] at hl
  exact TreeR.le_trans (norm_le_eight_over_arity_sq b n) (c109_sq_le_sq (c109_mul_nonneg h8 ht) hl)

private theorem scalar_close (x e : F) (he : 𝟘 ≤ e) (h : x*x ≤ sq e) :
    x ≤ 𝟘+e ∧ 𝟘 ≤ x+e := by
  obtain ⟨hl,hr⟩ := r67C_abs_le_of_sq_le x e he h
  have hh := TreeR.add_le_add_left x hr
  rw [add_neg_cancel] at hh
  rw [zero_add]
  exact ⟨hl,hh⟩

theorem dyadic_converges (f : TreeN → C)
    (h : ∀ k b, TreeN.PathLE (twoPow (s (s (s k)))) b → D (f b) ≤ sq (ofQ (eps k))) :
    CConverges f czero := by
  constructor
  · intro k
    refine ⟨twoPow (s (s (s k))),?_⟩
    intro b hb
    have he := ofQ_le_ofQ (eps_nonneg (K := QStar) k)
    rw [ofQ_zero] at he
    have hh := TreeR.add_le_add_left ((f b).1*(f b).1) (c109_mul_self_nonneg (f b).2)
    rw [add_zero] at hh
    exact scalar_close _ _ he (TreeR.le_trans hh (h k b hb))
  · intro k
    refine ⟨twoPow (s (s (s k))),?_⟩
    intro b hb
    have he := ofQ_le_ofQ (eps_nonneg (K := QStar) k)
    rw [ofQ_zero] at he
    have hh := TreeR.add_le_add_right ((f b).2*(f b).2) (c109_mul_self_nonneg (f b).1)
    rw [zero_add] at hh
    exact scalar_close _ _ he (TreeR.le_trans hh (h k b hb))

theorem fixed_moment_zero (N : TreeN → TreeN) :
    CConverges (fun b => fixed b (N b)) czero :=
  dyadic_converges _ (fun k b hb => dyadic_norm k b (N b) hb)

theorem fixed_long_half (N : TreeN → TreeN) (initial : C) (hn : LongWindow N) :
    ConvergesTo (fun b => leftSum b initial (rotor b) (N b)) c109Half ∧
    ConvergesTo (fun b => rightSum b initial (rotor b) (N b)) c109Half := by
  have hh := register_limit (fun b => b) N initial rotor czero
    (diagonal_tail_limit N hn) (fixed_moment_zero N)
  rw [cmul_zero] at hh
  simp only [czero,neg_zero,add_zero,one_mul] at hh
  exact hh

theorem moving_initial_zero (N : TreeN → TreeN) (initial : TreeN → C)
    (hi : ∀ b, r173RotationUnit (initial b)) :
    CConverges (fun b => M (csq (initial b)) (fixed b (N b))) czero := by
  apply dyadic_converges
  intro k b hb
  have hu : D (csq (initial b)) = 𝟙 := r173Rotation_mul_unit _ _ (hi b) (hi b)
  rw [r173Rotation_norm_mul,hu,one_mul]
  exact dyadic_norm k b (N b) hb

theorem register_difference (b n : TreeN) (initial : C) :
    leftSum b initial (rotor b) n + -rightSum b initial (rotor b) n =
      (M (csq initial) (fixed b n)).2 := by
  obtain ⟨hl,hr,_⟩ := outlet_register_prefix (R b) initial (rotor b) n
  unfold leftSum rightSum
  rw [hl,hr]
  let a := 𝟙+ -cl104Pow (R b) n
  let v := (M (csq initial) (fixed b n)).2
  have he : (a+v)*c109Half + -((a+ -v)*c109Half) = v*(c109Half+c109Half) := by
    let A := PE.var o
    let V := PE.var (s o)
    let H := PE.var (s (s o))
    exact polyCheck_sound (lookup [a,v,c109Half]) (show polyCheck
      ((A+V)*H+ -((A+ -V)*H)) (V*(H+H)) = true from by decide +kernel)
  rw [c109_half_double,mul_one] at he
  exact he

theorem fixed_register_gap_zero (N : TreeN → TreeN) (initial : TreeN → C)
    (hi : ∀ b, r173RotationUnit (initial b)) :
    ConvergesTo (fun b => leftSum b (initial b) (rotor b) (N b) +
      -rightSum b (initial b) (rotor b) (N b)) 𝟘 := by
  simp only [register_difference]
  exact (moving_initial_zero N initial hi).2

theorem fixed_register_half_mass (N : TreeN → TreeN) (initial : TreeN → C)
    (hi : ∀ b, r173RotationUnit (initial b)) (mass : F)
    (hm : ConvergesTo (fun b => 𝟙+ -cl104Pow (R b) (N b)) mass) :
    ConvergesTo (fun b => leftSum b (initial b) (rotor b) (N b)) (mass*c109Half) ∧
    ConvergesTo (fun b => rightSum b (initial b) (rotor b) (N b)) (mass*c109Half) := by
  have hj : ConvergesTo (fun b => (M (csq (initial b)) (fixed b (N b))).2) 𝟘 :=
    (moving_initial_zero N initial hi).2
  have hl := TreeR.converges_mul (TreeR.converges_add hm hj) (omegaRealConverges_constant c109Half)
  have hr := TreeR.converges_mul (TreeR.converges_add hm (TreeR.converges_neg hj))
    (omegaRealConverges_constant c109Half)
  rw [add_zero] at hl
  rw [neg_zero,add_zero] at hr
  have he : (fun b => leftSum b (initial b) (rotor b) (N b)) =
      (fun b => (𝟙 + -cl104Pow (R b) (N b) +
        (M (csq (initial b)) (fixed b (N b))).2) * c109Half) :=
    funext (fun b => (outlet_register_prefix (R b) (initial b) (rotor b) (N b)).1)
  have hd : (fun b => rightSum b (initial b) (rotor b) (N b)) =
      (fun b => (𝟙 + -cl104Pow (R b) (N b) +
        -(M (csq (initial b)) (fixed b (N b))).2) * c109Half) :=
    funext (fun b => (outlet_register_prefix (R b) (initial b) (rotor b) (N b)).2.1)
  rw [he,hd]
  exact ⟨hl,hr⟩

theorem moving_initial_long_half (N : TreeN → TreeN) (initial : TreeN → C)
    (hi : ∀ b, r173RotationUnit (initial b)) (hn : LongWindow N) :
    ConvergesTo (fun b => leftSum b (initial b) (rotor b) (N b)) c109Half ∧
    ConvergesTo (fun b => rightSum b (initial b) (rotor b) (N b)) c109Half := by
  have hm := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
    (TreeR.converges_neg (diagonal_tail_limit N hn))
  rw [neg_zero,add_zero] at hm
  have hh := fixed_register_half_mass N initial hi 𝟙 hm
  rwa [one_mul] at hh

end CNNA.FixedLimit
