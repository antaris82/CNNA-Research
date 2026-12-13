import Phase3_0054.GlobalProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "R" => p3hPairRealize o b x ρ
local notation "D" => omegaHaarCompletion_difference o

def p3bdNamedStreams (A : OmegaHaarNamedEnergyCauchy o) : P3gStreams :=
  ⟨fun n => p3gCoefficientNames o b (x::ρ) A (p3gTwice n),
    fun n => p3gCoefficientNames o b (x::ρ) A (TreeN.succ (p3gTwice n))⟩

theorem p3bd_named_stream_coeff (A : OmegaHaarNamedEnergyCauchy o) (i : TreeN) :
    p3gStreamCoeff (p3bdNamedStreams o b x ρ A) i = E (U i) (omegaHaarNamedEnergy_class o A) := by
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3g_stream_even]
    exact p3g_coefficient_names_class o b (x::ρ) A _
  · rw [p3g_stream_odd]
    exact p3g_coefficient_names_class o b (x::ρ) A _

def p3bdNamedBlock (A : OmegaHaarNamedEnergyCauchy o) : P3gBlockData :=
  ⟨p3bdNamedStreams o b x ρ A,p3bdNamedModulus o b x ρ A,by
    intro k n m hn hm
    rw [show p3gStreamCoeff (p3bdNamedStreams o b x ρ A) = (fun i => E (U i) (omegaHaarNamedEnergy_class o A)) from funext (p3bd_named_stream_coeff o b x ρ A)]
    exact p3bd_named_square_tail o b x ρ A k (p3gTwice n) (p3gTwice m)
      (TreeN.le_trans hn (p3g_le_twice n)) (p3g_twice_mono n m hm)⟩

def p3bdNamedComponent (A : OmegaHaarNamedEnergyCauchy o) : V :=
  p3hPairClass o b x ρ (p3bdNamedBlock o b x ρ A)

theorem p3bd_named_component_spec (A : OmegaHaarNamedEnergyCauchy o) :
    p3lComponent o b x ρ (omegaHaarNamedEnergy_class o A) (p3bdNamedComponent o b x ρ A) := by
  intro i
  change E (U i) (p3gBlockLimit o b x ρ (p3bdNamedBlock o b x ρ A)) = _
  rw [p3g_block_limit_coefficient]
  exact p3bd_named_stream_coeff o b x ρ A i

def p3bdComponentMap : H → V :=
  Quotient.lift (p3bdNamedComponent o b x ρ) (by
    intro A B h
    apply p3j_component_unique o b x ρ (omegaHaarNamedEnergy_class o A)
    · exact p3bd_named_component_spec o b x ρ A
    · have he : omegaHaarNamedEnergy_class o A = omegaHaarNamedEnergy_class o B := Quotient.sound h
      rw [he]
      exact p3bd_named_component_spec o b x ρ B)

theorem p3bd_component_map_spec (X : H) : p3lComponent o b x ρ X (p3bdComponentMap o b x ρ X) := by
  induction X using Quotient.ind with
  | _ A => exact p3bd_named_component_spec o b x ρ A

local notation "C" => p3bdComponentMap o b x ρ

theorem p3bd_component_retract (A : V) : C (R A) = A :=
  p3j_component_unique o b x ρ (R A) _ _ (p3bd_component_map_spec o b x ρ _) (p3l_component_realized o b x ρ A)

theorem p3bd_component_add (X Y : H) : C (omegaHaarCompletion_add o X Y) = p3hPairAdd o b x ρ (C X) (C Y) :=
  p3j_component_unique o b x ρ _ _ _ (p3bd_component_map_spec o b x ρ _)
    (p3l_component_add o b x ρ X Y (C X) (C Y) (p3bd_component_map_spec o b x ρ X) (p3bd_component_map_spec o b x ρ Y))

theorem p3bd_component_scale (a : TreeR QStar) (X : H) : C (omegaHaarCompletion_scale o a X) = p3hPairScale o b x ρ a (C X) :=
  p3j_component_unique o b x ρ _ _ _ (p3bd_component_map_spec o b x ρ _)
    (p3l_component_scale o b x ρ a X (C X) (p3bd_component_map_spec o b x ρ X))

def p3bdProjector (X : H) : H := R (C X)

local notation "P" => p3bdProjector o b x ρ

theorem p3bd_projector_idem (X : H) : P (P X) = P X := by
  unfold p3bdProjector
  rw [p3bd_component_retract]

theorem p3bd_projector_selfAdjoint : R165SelfAdjoint o P := by
  intro X Y
  change E (R (C X)) Y = E X (R (C Y))
  rw [omegaHaarCompletion_pair_comm o (R (C X)) Y,
    p3l_component_pair_left o b x ρ Y (C Y) (C X) (p3bd_component_map_spec o b x ρ Y),
    omegaHaarCompletion_pair_comm o (R (C Y)) (R (C X))]
  exact (p3l_component_pair_left o b x ρ X (C X) (C Y) (p3bd_component_map_spec o b x ρ X)).symm

theorem p3bd_projector_energy (X : H) : E X X = E (P X) (P X) + E (D X (P X)) (D X (P X)) :=
  p3j_component_pythagoras o b x ρ X (C X) (p3bd_component_map_spec o b x ρ X)

theorem p3bd_projector_residual (X : H) (A : V) : E (D X (P X)) (R A) = 𝟘 :=
  p3j_component_residual o b x ρ X (C X) (p3bd_component_map_spec o b x ρ X) A

theorem p3bd_projector_add (X Y : H) : P (omegaHaarCompletion_add o X Y) = omegaHaarCompletion_add o (P X) (P Y) := by
  unfold p3bdProjector
  rw [p3bd_component_add,p3h_pair_realize_add]

theorem p3bd_projector_scale (a : TreeR QStar) (X : H) : P (omegaHaarCompletion_scale o a X) = omegaHaarCompletion_scale o a (P X) := by
  unfold p3bdProjector
  rw [p3bd_component_scale,p3h_pair_realize_scale]

def p3bdGlobalJ (X : H) : H := R (p3hPairJ o b x ρ (C X))

local notation "J" => p3bdGlobalJ o b x ρ

theorem p3bd_global_J_relation (X : H) : p3lJExt o b x ρ X (J X) :=
  ⟨C X,p3bd_component_map_spec o b x ρ X,rfl⟩

theorem p3bd_global_J_square (X : H) : J (J X) = omegaHaarCompletion_neg o (P X) := by
  change R (p3hPairJ o b x ρ (C (R (p3hPairJ o b x ρ (C X))))) = omegaHaarCompletion_neg o (R (C X))
  rw [p3bd_component_retract,p3h_pair_J_square,p3h_pair_realize_neg]

theorem p3bd_global_J_skew (X Y : H) : E (J X) Y = -E X (J Y) :=
  p3l_JExt_skew o b x ρ X Y (J X) (J Y) (p3bd_global_J_relation o b x ρ X) (p3bd_global_J_relation o b x ρ Y)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bdNamedStreams
#print axioms LocalStar.Rootless.p3bd_named_stream_coeff
#print axioms LocalStar.Rootless.p3bdNamedBlock
#print axioms LocalStar.Rootless.p3bdNamedComponent
#print axioms LocalStar.Rootless.p3bd_named_component_spec
#print axioms LocalStar.Rootless.p3bdComponentMap
#print axioms LocalStar.Rootless.p3bd_component_map_spec
#print axioms LocalStar.Rootless.p3bd_component_retract
#print axioms LocalStar.Rootless.p3bd_component_add
#print axioms LocalStar.Rootless.p3bd_component_scale
#print axioms LocalStar.Rootless.p3bdProjector
#print axioms LocalStar.Rootless.p3bd_projector_idem
#print axioms LocalStar.Rootless.p3bd_projector_selfAdjoint
#print axioms LocalStar.Rootless.p3bd_projector_energy
#print axioms LocalStar.Rootless.p3bd_projector_residual
#print axioms LocalStar.Rootless.p3bd_projector_add
#print axioms LocalStar.Rootless.p3bd_projector_scale
#print axioms LocalStar.Rootless.p3bdGlobalJ
#print axioms LocalStar.Rootless.p3bd_global_J_relation
#print axioms LocalStar.Rootless.p3bd_global_J_square
#print axioms LocalStar.Rootless.p3bd_global_J_skew
