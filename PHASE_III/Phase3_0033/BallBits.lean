import Phase3_0032.UnitIntervalBits
import LocalStar.RealTopologyBridge
import TreeAnalysis.ApproxClosure

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

section
variable {K : Type} [TOField K]

abbrev p3agBall (x : TreeR K) (k : TreeN) := {y : TreeR K // Ball x k y}

def p3agMix (a b : TreeR K) (t : p3afUnit K) : TreeR K := (𝟙 + -t.val)*a+t.val*b

theorem p3ag_mix_same (a : TreeR K) (t : p3afUnit K) : p3agMix a a t = a := by
  unfold p3agMix
  rw [← right_distrib,add_assoc,neg_add_cancel,add_zero,one_mul]

theorem p3ag_mix_zero (a b : TreeR K) : p3agMix a b p3afUnitZero = a := by
  change (𝟙 + -(ofQ (𝟘 : K)))*a+ofQ (𝟘 : K)*b = a
  rw [ofQ_zero,neg_zero,add_zero,one_mul,zero_mul,add_zero]

theorem p3ag_mix_one (a b : TreeR K) : p3agMix a b p3afUnitOne = b := by
  change (𝟙 + -(ofQ (𝟙 : K)))*a+ofQ (𝟙 : K)*b = b
  rw [ofQ_one,add_neg_cancel,zero_mul,one_mul,zero_add]

theorem p3ag_mix_left_nonneg (t : p3afUnit K) : (𝟘 : TreeR K) ≤ 𝟙 + -t.val :=
  (TreeR.nonneg_iff _).2 t.property.2

theorem p3ag_mix_strict {a b c d : TreeR K} (hab : a < c) (hbd : b < d) (t : p3afUnit K) :
    p3agMix a b t < p3agMix c d t := by
  have h0 := p3ag_mix_left_nonneg t
  have h1 := t.property.1
  have h2 := TreeR.mul_le_mul_of_nonneg_left h0 (TreeR.le_of_lt hab)
  have h3 := TreeR.mul_le_mul_of_nonneg_left h1 (TreeR.le_of_lt hbd)
  cases TreeR.lt_cotrans t.val (TreeR.zero_lt_one (K := K)) with
  | inl hp =>
    exact TreeR.lt_of_le_of_lt (TreeR.add_le_add_right (t.val*b) h2)
      (TreeR.add_lt_add_left' _ (TreeR.mul_lt_mul_of_pos_left hp hbd))
  | inr hp =>
    have hp' : (𝟘 : TreeR K) < 𝟙 + -t.val := (TreeR.pos_iff _).2 hp
    exact TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right (t.val*b) (TreeR.mul_lt_mul_of_pos_left hp' hab))
      (TreeR.add_le_add_left _ h3)

theorem p3ag_mix_ball {x a b : TreeR K} {k : TreeN} (ha : Ball x k a) (hb : Ball x k b) (t : p3afUnit K) :
    Ball x k (p3agMix a b t) := by
  constructor
  · have h := p3ag_mix_strict ha.1 hb.1 t
    rw [p3ag_mix_same] at h
    exact h
  · have h := p3ag_mix_strict ha.2 hb.2 t
    rw [p3ag_mix_same] at h
    exact h

def p3agBallSegment {x : TreeR K} {k : TreeN} (a b : p3agBall x k) (t : p3afUnit K) : p3agBall x k :=
  ⟨p3agMix a.val b.val t,p3ag_mix_ball a.property b.property t⟩

theorem p3ag_segment_zero {x : TreeR K} {k : TreeN} (a b : p3agBall x k) :
    p3agBallSegment a b p3afUnitZero = a := Subtype.ext (p3ag_mix_zero _ _)

theorem p3ag_segment_one {x : TreeR K} {k : TreeN} (a b : p3agBall x k) :
    p3agBallSegment a b p3afUnitOne = b := Subtype.ext (p3ag_mix_one _ _)

theorem p3ag_mix_affine (a b : TreeR K) (t : p3afUnit K) : p3agMix a b t = a+t.val*(b + -a) := by
  unfold p3agMix
  rw [right_distrib,one_mul,neg_mul,left_distrib,mul_neg,add_assoc,add_comm (-(t.val*a))]

theorem p3ag_ball_difference_bound {x a b : TreeR K} {k : TreeN} (ha : Ball x k a) (hb : Ball x k b) :
    RClose (b + -a) 𝟘 (𝟙+𝟙 : K) := by
  have h := TreeR.rclose_add (TreeR.rclose_symm (TreeR.ball_rclose hb)) (TreeR.rclose_neg (TreeR.rclose_symm (TreeR.ball_rclose ha)))
  rw [add_neg_cancel] at h
  exact TreeR.rclose_mono h (TOField.add_le_add (eps_le_one k) (eps_le_one k))

theorem p3ag_segment_close {x : TreeR K} {k : TreeN} (a b : p3agBall x k) (s t : p3afUnit K) (n : TreeN)
    (h : RClose s.val t.val (eps (TreeN.succ n))) : RClose (p3agBallSegment a b s).val (p3agBallSegment a b t).val (eps n) := by
  have hp := TreeR.rclose_mul_zero (p3ag_ball_difference_bound a.property b.property) ((TreeR.rclose_sub_iff _ _ _).1 h)
  have he : (𝟙+𝟙 : K)*eps (TreeN.succ n) = eps n := by
    rw [right_distrib,one_mul,eps_succ_add]
  rw [he] at hp
  apply (TreeR.rclose_sub_iff _ _ _).2
  change RClose (p3agMix a.val b.val s + -p3agMix a.val b.val t) 𝟘 (eps n)
  rw [p3ag_mix_affine a.val b.val s,p3ag_mix_affine a.val b.val t,CRing.add_sub_add_left,← neg_mul,← right_distrib,mul_comm]
  exact hp

theorem p3ag_ball_bit_constant {x : TreeR K} {k : TreeN} (f : p3agBall x k → Bool)
    (hf : ∀ z, ∃ n : TreeN, ∀ y, RClose z.val y.val (eps n) → f z = f y) (a b : p3agBall x k) : f a = f b := by
  have h : ∀ s : p3afUnit K, ∃ n : TreeN, ∀ t : p3afUnit K, RClose s.val t.val (eps n) →
      f (p3agBallSegment a b s) = f (p3agBallSegment a b t) := by
    intro s
    obtain ⟨n,hn⟩ := hf (p3agBallSegment a b s)
    exact ⟨TreeN.succ n,fun t ht => hn _ (p3ag_segment_close a b s t n ht)⟩
  have he := p3af_unit_bit_endpoints (fun s => f (p3agBallSegment a b s)) h
  change f (p3agBallSegment a b p3afUnitZero) = f (p3agBallSegment a b p3afUnitOne) at he
  rw [p3ag_segment_zero,p3ag_segment_one] at he
  exact he

theorem p3ag_partition_bit_false {x : TreeR K} {k : TreeN} (U V : TreeR K → Prop)
    (hc : ∀ y, Ball x k y → U y ∨ V y) (hd : ∀ y, Ball x k y → U y → V y → False)
    (χ : p3agBall x k → Bool) (hχ : ∀ y, χ y = true ↔ U y.val) (z : p3agBall x k) :
    χ z = false ↔ V z.val := by
  constructor
  · intro h
    cases hc z.val z.property with
    | inl hu => rw [(hχ z).2 hu] at h; contradiction
    | inr hv => exact hv
  · intro hv
    cases h : χ z with
    | false => rfl
    | true => exact False.elim (hd z.val z.property ((hχ z).1 h) hv)

theorem p3ag_connected_ball_of_bits {x : TreeR K} {k : TreeN} (U V : TreeR K → Prop)
    (hU : (realTopology K).IsOpen U) (hV : (realTopology K).IsOpen V)
    (hc : ∀ y, Ball x k y → U y ∨ V y) (hd : ∀ y, Ball x k y → U y → V y → False)
    (χ : p3agBall x k → Bool) (hχ : ∀ y, χ y = true ↔ U y.val)
    (ha : ∃ a, Ball x k a ∧ U a) (hb : ∃ b, Ball x k b ∧ V b) : False := by
  have hv := p3ag_partition_bit_false U V hc hd χ hχ
  have hl : ∀ z : p3agBall x k, ∃ n : TreeN, ∀ y : p3agBall x k, RClose z.val y.val (eps n) → χ z = χ y := by
    intro z
    cases h : χ z with
    | false =>
      obtain ⟨n,hn⟩ := hV z.val ((hv z).1 h)
      exact ⟨TreeN.succ n,fun y hy => ((hv y).2 (hn y.val (TreeR.rclose_ball hy))).symm⟩
    | true =>
      obtain ⟨n,hn⟩ := hU z.val ((hχ z).1 h)
      exact ⟨TreeN.succ n,fun y hy => ((hχ y).2 (hn y.val (TreeR.rclose_ball hy))).symm⟩
  obtain ⟨a,ha,haU⟩ := ha
  obtain ⟨b,hb,hbV⟩ := hb
  let A : p3agBall x k := ⟨a,ha⟩
  let B : p3agBall x k := ⟨b,hb⟩
  have he := p3ag_ball_bit_constant χ hl A B
  rw [(hχ A).2 haU,(hv B).2 hbV] at he
  contradiction

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3agBall
#print axioms LocalStar.Rootless.p3agMix
#print axioms LocalStar.Rootless.p3ag_mix_same
#print axioms LocalStar.Rootless.p3ag_mix_zero
#print axioms LocalStar.Rootless.p3ag_mix_one
#print axioms LocalStar.Rootless.p3ag_mix_left_nonneg
#print axioms LocalStar.Rootless.p3ag_mix_strict
#print axioms LocalStar.Rootless.p3ag_mix_ball
#print axioms LocalStar.Rootless.p3agBallSegment
#print axioms LocalStar.Rootless.p3ag_segment_zero
#print axioms LocalStar.Rootless.p3ag_segment_one
#print axioms LocalStar.Rootless.p3ag_mix_affine
#print axioms LocalStar.Rootless.p3ag_ball_difference_bound
#print axioms LocalStar.Rootless.p3ag_segment_close
#print axioms LocalStar.Rootless.p3ag_ball_bit_constant
#print axioms LocalStar.Rootless.p3ag_partition_bit_false
#print axioms LocalStar.Rootless.p3ag_connected_ball_of_bits
