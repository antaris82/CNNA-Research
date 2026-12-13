import Phase3_0034.OptimalBalls

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o

def p3aiOptimalOperator : Type := { T : V → V //
  (∀ A B, E (T A) B = -E A (T B)) ∧ (∀ A, E (T A) (T A) ≤ E A A) ∧ p3tCofinalOptimal o b x ρ T }

local notation "O" => p3aiOptimalOperator o b x ρ

def p3aiEncode (σ : Ray Bool) : O :=
  ⟨Jσ σ,p3v_signed_skew o b x ρ σ,fun A => by rw [p3v_signed_pair]; exact TreeR.le_refl _,p3v_signed_cofinal o b x ρ σ⟩

def p3aiDecode (T : O) : Ray Bool := p3xCofinalBits o b x ρ T.val T.property.1 T.property.2.1 T.property.2.2

local notation "enc" => p3aiEncode o b x ρ
local notation "dec" => p3aiDecode o b x ρ

theorem p3ai_decode_encode (σ : Ray Bool) : dec (enc σ) = σ :=
  p3x_cofinal_bits_inverse o b x ρ σ

theorem p3ai_encode_decode (T : O) : enc (dec T) = T := by
  apply Subtype.ext
  funext A
  exact (p3x_cofinal_classification o b x ρ T.val T.property.1 T.property.2.1 T.property.2.2 A).symm

theorem p3ai_encode_injective : Function.Injective enc := by
  intro σ τ h
  have he := congrArg dec h
  rw [p3ai_decode_encode,p3ai_decode_encode] at he
  exact he

theorem p3ai_decode_injective : Function.Injective dec := by
  intro T U h
  have he := congrArg enc h
  rw [p3ai_encode_decode,p3ai_encode_decode] at he
  exact he

def p3aiOperatorOpen (U : O → Prop) : Prop :=
  ∀ T, U T → ∃ (L : List V) (k : TreeN), ∀ S : O,
    (∀ A, InL A L → δ (R (T.val A)) (R (S.val A)) ≤ ofQ (eps (K := QStar) k)) → U S

theorem p3ai_operator_open_iff (U : O → Prop) :
    p3aiOperatorOpen o b x ρ U ↔ p3ahSignedStrongOpen o b x ρ (fun σ => U (enc σ)) := by
  constructor
  · intro h σ hσ
    obtain ⟨L,k,hL⟩ := h (enc σ) hσ
    exact ⟨L,k,fun τ ht => hL (enc τ) ht⟩
  · intro h T hT
    have ht : U (enc (dec T)) := by rw [p3ai_encode_decode]; exact hT
    obtain ⟨L,k,hL⟩ := h (dec T) ht
    refine ⟨L,k,fun S hS => ?_⟩
    have he : U (enc (dec S)) := hL (dec S) (fun A hA => by
      change δ (R ((enc (dec T)).val A)) (R ((enc (dec S)).val A)) ≤ _
      rw [p3ai_encode_decode,p3ai_encode_decode]
      exact hS A hA)
    rw [p3ai_encode_decode] at he
    exact he

theorem p3ai_operator_prefix_open (U : O → Prop) :
    p3aiOperatorOpen o b x ρ U ↔ (Ray.prefixTopology Bool).IsOpen (fun σ => U (enc σ)) :=
  (p3ai_operator_open_iff o b x ρ U).trans (p3ah_strong_open_iff_prefix o b x ρ _)

def p3aiOperatorTopology : Topology O where
  IsOpen := p3aiOperatorOpen o b x ρ
  isOpen_univ := (p3ai_operator_prefix_open o b x ρ _).2 (Ray.prefixTopology Bool).isOpen_univ
  isOpen_inter := fun U W hU hW => (p3ai_operator_prefix_open o b x ρ _).2
    ((Ray.prefixTopology Bool).isOpen_inter _ _ ((p3ai_operator_prefix_open o b x ρ U).1 hU)
      ((p3ai_operator_prefix_open o b x ρ W).1 hW))
  isOpen_union := fun ι F hF => (p3ai_operator_prefix_open o b x ρ _).2
    ((Ray.prefixTopology Bool).isOpen_union ι (fun i σ => F i (enc σ))
      (fun i => (p3ai_operator_prefix_open o b x ρ _).1 (hF i)))

theorem p3ai_encode_open_preimage (U : O → Prop) (hU : (p3aiOperatorTopology o b x ρ).IsOpen U) :
    (Ray.prefixTopology Bool).IsOpen (fun σ => U (enc σ)) :=
  (p3ai_operator_prefix_open o b x ρ U).1 hU

theorem p3ai_decode_open_preimage (U : Ray Bool → Prop) (hU : (Ray.prefixTopology Bool).IsOpen U) :
    (p3aiOperatorTopology o b x ρ).IsOpen (fun T => U (dec T)) := by
  apply (p3ai_operator_prefix_open o b x ρ _).2
  have he : (fun σ => U (dec (enc σ))) = U := funext (fun σ => congrArg U (p3ai_decode_encode o b x ρ σ))
  rw [he]
  exact hU

def p3aiOptimalChart : Topology.Chart (Ray.prefixTopology Bool) (p3aiOperatorTopology o b x ρ) where
  U := fun _ => True
  «V» := fun _ => True
  U_open := (Ray.prefixTopology Bool).isOpen_univ
  V_open := (p3aiOperatorTopology o b x ρ).isOpen_univ
  f := enc
  g := dec
  maps_f := fun _ _ => True.intro
  maps_g := fun _ _ => True.intro
  gf := fun σ _ => p3ai_decode_encode o b x ρ σ
  fg := fun T _ => p3ai_encode_decode o b x ρ T
  f_cont := fun W hW => (Ray.prefixTopology Bool).isOpen_inter _ _
    (Ray.prefixTopology Bool).isOpen_univ (p3ai_encode_open_preimage o b x ρ W hW)
  g_cont := fun W hW => (p3aiOperatorTopology o b x ρ).isOpen_inter _ _
    (p3aiOperatorTopology o b x ρ).isOpen_univ (p3ai_decode_open_preimage o b x ρ W hW)

theorem p3ai_operator_connected_subsingleton {S : O → Prop}
    (hS : (p3aiOperatorTopology o b x ρ).Connected S) {T U : O} (hT : S T) (hU : S U) : T = U :=
  Ray.chart_connected_subsingleton (p3aiOptimalChart o b x ρ) (fun _ _ => True.intro) hS hT hU

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3aiOptimalOperator
#print axioms LocalStar.Rootless.p3aiEncode
#print axioms LocalStar.Rootless.p3aiDecode
#print axioms LocalStar.Rootless.p3ai_decode_encode
#print axioms LocalStar.Rootless.p3ai_encode_decode
#print axioms LocalStar.Rootless.p3ai_encode_injective
#print axioms LocalStar.Rootless.p3ai_decode_injective
#print axioms LocalStar.Rootless.p3aiOperatorOpen
#print axioms LocalStar.Rootless.p3ai_operator_open_iff
#print axioms LocalStar.Rootless.p3ai_operator_prefix_open
#print axioms LocalStar.Rootless.p3aiOperatorTopology
#print axioms LocalStar.Rootless.p3ai_encode_open_preimage
#print axioms LocalStar.Rootless.p3ai_decode_open_preimage
#print axioms LocalStar.Rootless.p3aiOptimalChart
#print axioms LocalStar.Rootless.p3ai_operator_connected_subsingleton
