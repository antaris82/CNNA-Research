import Phase3_0036.OrbitWeights

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun i => TreeN.succ (ev i))
local notation "T" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "L" => p3cArityLimit o b (x::ρ)

def p3akOrbit (A : V) : Type := { B : V // ∃ σ : Ray Bool, B = T σ A }

def p3akOrbitEncode (A : V) (σ : Ray Bool) : p3akOrbit o b x ρ A := ⟨T σ A,σ,rfl⟩

def p3akOrbitRead (A B : V) (i : TreeN) : TreeR QStar :=
  (c B (od i)*c A (ev i))*ofQ (inv (p3fIncrementQ b (x::ρ) (ev i)))

theorem p3ak_orbit_read_signed (A : V) (hA : R A = L) (σ : Ray Bool) (i : TreeN) :
    p3akOrbitRead o b x ρ A (T σ A) i = p3iSign (σ i) := by
  unfold p3akOrbitRead
  rw [p3v_signed_coeff_odd,mul_assoc (p3iSign (σ i)),p3ai_limit_coeff_square o b x ρ A hA,
    mul_assoc,← TreeR.ofQ_mul,TField.mul_inv_cancel' (LocalStar.ne_zero_of_pos (p3f_incrementQ_pos b x ρ (ev i))),TreeR.ofQ_one,mul_one]

theorem p3ak_orbit_read_square (A : V) (hA : R A = L) (B : p3akOrbit o b x ρ A) (i : TreeN) :
    p3akOrbitRead o b x ρ A B.val i*p3akOrbitRead o b x ρ A B.val i = 𝟙 := by
  obtain ⟨σ,hσ⟩ := B.property
  rw [hσ,p3ak_orbit_read_signed o b x ρ A hA]
  cases σ i
  · change (-𝟙 : TreeR QStar)*(-𝟙) = 𝟙
    rw [neg_mul_neg,mul_one]
  · change (𝟙 : TreeR QStar)*𝟙 = 𝟙
    rw [mul_one]

def p3akOrbitDecode (A : V) (hA : R A = L) (B : p3akOrbit o b x ρ A) : Ray Bool :=
  fun i => p3xUnitBit (p3akOrbitRead o b x ρ A B.val i) (p3ak_orbit_read_square o b x ρ A hA B i)

theorem p3ak_orbit_decode_encode (A : V) (hA : R A = L) (σ : Ray Bool) :
    p3akOrbitDecode o b x ρ A hA (p3akOrbitEncode o b x ρ A σ) = σ := by
  funext i
  apply p3x_unit_sign_injective (K := QStar)
  have he := p3x_unit_bit_read (p3akOrbitRead o b x ρ A (T σ A) i)
    (p3ak_orbit_read_square o b x ρ A hA (p3akOrbitEncode o b x ρ A σ) i)
  change p3akOrbitRead o b x ρ A (T σ A) i = p3iSign (p3akOrbitDecode o b x ρ A hA (p3akOrbitEncode o b x ρ A σ) i) at he
  exact he.symm.trans (p3ak_orbit_read_signed o b x ρ A hA σ i)

theorem p3ak_orbit_encode_decode (A : V) (hA : R A = L) (B : p3akOrbit o b x ρ A) :
    p3akOrbitEncode o b x ρ A (p3akOrbitDecode o b x ρ A hA B) = B := by
  obtain ⟨σ,hσ⟩ := B.property
  have he : p3akOrbitEncode o b x ρ A σ = B := Subtype.ext hσ.symm
  rw [← he,p3ak_orbit_decode_encode]

theorem p3ak_orbit_metric_zero (A : V) (B C : p3akOrbit o b x ρ A) : δ (R B.val) (R C.val) = 𝟘 ↔ B = C := by
  constructor
  · intro h
    apply Subtype.ext
    apply p3h_pair_realize_injective o b x ρ
    unfold r73HaarSqDist at h
    have he := (omegaHaarCompletion_energy_zero_iff o _).1 h
    rw [← omegaHaarCompletion_zero_pinned o] at he
    exact (omegaHaarCompletion_difference_zero_iff o _ _).1 (omegaHaarNamedEnergyCompletion_pinned_injective o he)
  · intro h
    rw [h]
    unfold r73HaarSqDist
    rw [(omegaHaarCompletion_difference_zero_iff o _ _).2 rfl]
    exact (omegaHaarCompletion_energy_zero_iff o _).2 (omegaHaarCompletion_zero_pinned o)

theorem p3ak_orbit_metric_triangle (A : V) (B C D : p3akOrbit o b x ρ A) :
    δ (R B.val) (R D.val) ≤ δ (R B.val) (R C.val)+δ (R C.val) (R D.val) := by
  obtain ⟨σ,hσ⟩ := B.property
  obtain ⟨τ,hτ⟩ := C.property
  obtain ⟨υ,hυ⟩ := D.property
  rw [hσ,hτ,hυ]
  exact p3ak_orbit_squared_triangle o b x ρ σ τ υ A

local notation "O" => p3akOrbit o b x ρ
local notation "enc" => p3akOrbitEncode o b x ρ
local notation "dec" => p3akOrbitDecode o b x ρ

def p3akOrbitOpen (A : V) (U : O A → Prop) : Prop :=
  ∀ B, U B → ∃ k : TreeN, ∀ C : O A, δ (R B.val) (R C.val) ≤ ofQ (eps (K := QStar) k) → U C

theorem p3ak_orbit_open_iff (A : V) (hA : R A = L) (U : O A → Prop) :
    p3akOrbitOpen o b x ρ A U ↔ (Ray.prefixTopology Bool).IsOpen (fun σ => U (enc A σ)) := by
  rw [← p3ai_limit_probe_open_iff o b x ρ A hA]
  constructor
  · intro h σ hσ
    obtain ⟨k,hk⟩ := h (enc A σ) hσ
    exact ⟨k,fun τ ht => hk (enc A τ) ht⟩
  · intro h B hB
    have hb : U (enc A (dec A hA B)) := by rw [p3ak_orbit_encode_decode]; exact hB
    obtain ⟨k,hk⟩ := h (dec A hA B) hb
    refine ⟨k,fun C hc => ?_⟩
    have he : U (enc A (dec A hA C)) := hk (dec A hA C) (by
      change δ (R (enc A (dec A hA B)).val) (R (enc A (dec A hA C)).val) ≤ _
      rw [p3ak_orbit_encode_decode,p3ak_orbit_encode_decode]
      exact hc)
    rw [p3ak_orbit_encode_decode] at he
    exact he

def p3akOrbitTopology (A : V) (hA : R A = L) : Topology (O A) where
  IsOpen := p3akOrbitOpen o b x ρ A
  isOpen_univ := (p3ak_orbit_open_iff o b x ρ A hA _).2 (Ray.prefixTopology Bool).isOpen_univ
  isOpen_inter := fun U W hU hW => (p3ak_orbit_open_iff o b x ρ A hA _).2
    ((Ray.prefixTopology Bool).isOpen_inter _ _ ((p3ak_orbit_open_iff o b x ρ A hA U).1 hU)
      ((p3ak_orbit_open_iff o b x ρ A hA W).1 hW))
  isOpen_union := fun ι F hF => (p3ak_orbit_open_iff o b x ρ A hA _).2
    ((Ray.prefixTopology Bool).isOpen_union ι (fun i σ => F i (enc A σ))
      (fun i => (p3ak_orbit_open_iff o b x ρ A hA _).1 (hF i)))

theorem p3ak_orbit_decode_open (A : V) (hA : R A = L) (U : Ray Bool → Prop) (hU : (Ray.prefixTopology Bool).IsOpen U) :
    (p3akOrbitTopology o b x ρ A hA).IsOpen (fun B => U (dec A hA B)) := by
  apply (p3ak_orbit_open_iff o b x ρ A hA _).2
  have he : (fun σ => U (dec A hA (enc A σ))) = U := funext (fun σ => congrArg U (p3ak_orbit_decode_encode o b x ρ A hA σ))
  rw [he]
  exact hU

def p3akOrbitChart (A : V) (hA : R A = L) : Topology.Chart (Ray.prefixTopology Bool) (p3akOrbitTopology o b x ρ A hA) where
  U := fun _ => True
  «V» := fun _ => True
  U_open := (Ray.prefixTopology Bool).isOpen_univ
  V_open := (p3akOrbitTopology o b x ρ A hA).isOpen_univ
  f := enc A
  g := dec A hA
  maps_f := fun _ _ => True.intro
  maps_g := fun _ _ => True.intro
  gf := fun σ _ => p3ak_orbit_decode_encode o b x ρ A hA σ
  fg := fun B _ => p3ak_orbit_encode_decode o b x ρ A hA B
  f_cont := fun W hW => (Ray.prefixTopology Bool).isOpen_inter _ _
    (Ray.prefixTopology Bool).isOpen_univ ((p3ak_orbit_open_iff o b x ρ A hA W).1 hW)
  g_cont := fun W hW => (p3akOrbitTopology o b x ρ A hA).isOpen_inter _ _
    (p3akOrbitTopology o b x ρ A hA).isOpen_univ (p3ak_orbit_decode_open o b x ρ A hA W hW)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3akOrbit
#print axioms LocalStar.Rootless.p3akOrbitEncode
#print axioms LocalStar.Rootless.p3akOrbitRead
#print axioms LocalStar.Rootless.p3ak_orbit_read_signed
#print axioms LocalStar.Rootless.p3ak_orbit_read_square
#print axioms LocalStar.Rootless.p3akOrbitDecode
#print axioms LocalStar.Rootless.p3ak_orbit_decode_encode
#print axioms LocalStar.Rootless.p3ak_orbit_encode_decode
#print axioms LocalStar.Rootless.p3ak_orbit_metric_zero
#print axioms LocalStar.Rootless.p3ak_orbit_metric_triangle
#print axioms LocalStar.Rootless.p3akOrbitOpen
#print axioms LocalStar.Rootless.p3ak_orbit_open_iff
#print axioms LocalStar.Rootless.p3akOrbitTopology
#print axioms LocalStar.Rootless.p3ak_orbit_decode_open
#print axioms LocalStar.Rootless.p3akOrbitChart
