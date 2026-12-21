import Phase3_0252.CRbb48f6c0WeightedPair
import Phase3_0252.CRbb48f6c0EndpointTransport

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.WeightedPair CNNA.EndpointTransport

namespace CNNA.DirectionWalk

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "μ" => r173RotationMul
local notation "ι" => r173RotationInv
local notation "ρ" => r173RotationNorm
local notation "e" => r173RotationOne
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (b : TreeN)
local notation "a" => cl104A b
local notation "q" => cl104Beta b

def direction : Bool → C
    | false => (𝟙,a)
    | true => (a,𝟙)

theorem shape_direction (d : Bool) : shape b d = μ (creal q) (direction b d) := by
    change _ = μ (q,𝟘) _
    rw [real_left]
    cases d <;> simp only [direction,shape,Bool.false_eq_true,ite_true,ite_false,mul_one,mul_comm q a]

theorem length_sq (d : Bool) : ρ (direction b d) = 𝟙+a*a := by
    cases d
    · exact congrArg (fun x => x+a*a) (mul_one _)
    · exact (congrArg (fun y => a*a+y) (mul_one _)).trans (add_comm _ _)

theorem positive (d : Bool) : 𝟘 < ρ (direction b d) := by
    rw [length_sq]
    exact r177Positive_add _ _ zero_lt_one (native_outlet_survival_interval b).1

def rotor (t : F) (d f : Bool) : C :=
    μ (creal t) (μ (direction b f) (ι (direction b d)))

theorem acts (t : F) (ht : (𝟙+a*a)*t = 𝟙) (d f : Bool) :
    μ (rotor b t d f) (direction b d) = direction b f := by
    unfold rotor
    rw [r173Rotation_mul_assoc,r173Rotation_mul_assoc,r173Rotation_mul_comm (ι _),
        norm_factor,length_sq,r173Rotation_mul_comm (direction b f),← r173Rotation_mul_assoc]
    have eq : μ (creal t) (𝟙+a*a,𝟘) = e := by
        change μ (creal t) (creal (𝟙+a*a)) = _
        rw [← creal_mul,mul_comm,ht]
        rfl
    rw [eq,left_unit]

theorem is_turn (t : F) (ht : (𝟙+a*a)*t = 𝟙) (d f : Bool) :
    r173RotationUnit (rotor b t d f) := by
    have h := congrArg r173RotationNorm (acts b t ht d f)
    rw [r173Rotation_norm_mul,length_sq,length_sq,mul_comm] at h
    have hp := positive b d
    rw [length_sq] at hp
    exact TreeR.mul_left_cancel_of_apart (Or.inr hp) (h.trans (mul_one _).symm)

theorem increment (t : F) :
    rotor b t false true = (t*(a+a),t*(q*q)) := by
    have hn : q*q = 𝟙 + -(a*a) := by
        rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    unfold rotor creal
    rw [real_left]
    simp only [direction,r173RotationMul,r173RotationInv,mul_one,one_mul,mul_neg,neg_neg,hn]

theorem reverse_turn (t : F) (ht : (𝟙+a*a)*t = 𝟙) (d f : Bool) :
    rotor b t f d = ι (rotor b t d f) := by
    apply cancel_at _ (positive b f)
    rw [acts b t ht f d,← acts b t ht d f,← r173Rotation_mul_assoc,
        r173Rotation_mul_comm (ι _),r173Rotation_mul_inv _ (is_turn b t ht d f),left_unit]

theorem endpoint_transport :
    ∃ t : F, (𝟙+a*a)*t = 𝟙 ∧
      (∀ d f, r173RotationUnit (rotor b t d f) ∧
        ∀ x : C, μ x (direction b d) = direction b f ↔ x = rotor b t d f) ∧
      ∀ d : TreeN → Bool, ∀ n : TreeN,
        walk (fun j => rotor b t (d j) (d (s j))) n = rotor b t (d o) (d n) ∧
        (d n = d o → walk (fun j => rotor b t (d j) (d (s j))) n = e) := by
    have hp := positive b false
    rw [length_sq] at hp
    obtain ⟨t,ht⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    refine ⟨t,ht,fun d f => ⟨is_turn b t ht d f,fun x =>
        ⟨fun h => cancel_at _ (positive b d) _ _ (h.trans (acts b t ht d f).symm),
        fun h => h.symm ▸ acts b t ht d f⟩⟩,?_⟩
    intro d n
    let δ := fun j => rotor b t (d j) (d (s j))
    let v := fun j => direction b (d j)
    have h : ∀ i, μ (δ i) (v i) = v (s i) := fun i => acts b t ht _ _
    exact ⟨cancel_at _ (positive b (d o)) _ _ ((endpoints δ v h n).trans (acts b t ht _ _).symm),
        fun hd => (closed_iff δ v h (positive b (d o)) n).mp (congrArg (direction b) hd)⟩

end CNNA.DirectionWalk
