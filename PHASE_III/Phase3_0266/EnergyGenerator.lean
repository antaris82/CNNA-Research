import Phase3_0266.EnergyQuarter
import Phase3_0266.EnergyExchange
import Phase3_0246.CR66c3a130DynamicsCore

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.Rootless.PaperG.Dynamics LocalStar.Rootless.ResponseDynamics LocalStar.CNNA27
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.RadiativeEnergy
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Gph" => ClockGeometry.graphEnergy
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "a" => L o
local notation "k" => cl104U p c.g.first c.k
local notation "m" => L (s (s (s o)))
local notation "G" => DonorReload.next p c b
local notation "H" => DonorReload.previous p c b
local notation "arm" => ReserveHamilton.arm c
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem norm_even (x : V p) : E p (S p (-𝟙) x) = E p x := by
    rw [omegaHaarCompletion_energy_scale,neg_mul_neg,one_mul,one_mul]

theorem norm_centered (x v : V p) : centered p (E p) x v := by
    unfold centered
    rw [quadratic_add,quadratic_add,norm_even,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    let X := PE.var o
    let Y := PE.var (s o)
    let C := PE.var (s (s o))
    exact fast_sound (lookup [E p x,E p v,B p x v]) (show fastCheck
        ((X+Y+(C+C))+(X+Y+(-C+ -C))) ((X+X)+(Y+Y)) = true from by decide +kernel)

def generatorGraph (J : R165Endo p) (x : V p) : F := hamiltonian p J x (J x)

theorem graph_as_norm (J : R165Endo p) (x : V p) : generatorGraph p J x = E p (J x) :=
    (energy_graph p J x).1

theorem skew_centered (J : R165Endo p) (hj : OmegaHaarSkewOperator p J) (x v : V p) :
    centered p (generatorGraph p J) x v := by
    unfold centered
    simp only [graph_as_norm,omegaHaarSkewOperator_add p J hj,omegaHaarSkewOperator_scale p J hj]
    exact norm_centered p (J x) (J v)

theorem skew_even (J : R165Endo p) (hj : OmegaHaarSkewOperator p J) (x : V p) :
    generatorGraph p J (S p (-𝟙) x) = generatorGraph p J x := by
    rw [graph_as_norm,graph_as_norm,omegaHaarSkewOperator_scale p J hj,norm_even]

theorem skew_weights (J : R165Endo p) (hj : OmegaHaarSkewOperator p J)
    (h : ∀ x, generatorGraph p J (G x) = generatorGraph p J x) :
    E p (J a) = E p (J k) ∧ E p (J a) = E p (J m) := by
    have h₀ := equal_plane_weights p c b (generatorGraph p J) (skew_centered p J hj) h
    have h₁ := equal_donor_weight p c b (generatorGraph p J) h
    simp only [graph_as_norm] at h₀ h₁
    exact ⟨h₀,h₁⟩

theorem skew_cross (J : R165Endo p) (hj : OmegaHaarSkewOperator p J)
    (h : ∀ x, generatorGraph p J (G x) = generatorGraph p J x) :
    B p (J a) (J k) = 𝟘 := by
    have he := equal_diagonals p c b (generatorGraph p J) (skew_centered p J hj) h (skew_even p J hj)
    simp only [graph_as_norm,omegaHaarSkewOperator_add p J hj,omegaHaarSkewOperator_scale p J hj] at he
    rw [quadratic_add,quadratic_add,norm_even,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul] at he
    have hh := CRing.add_left_cancel he
    have heq : (B p (J a) (J k)+ B p (J a) (J k)) = -(B p (J a) (J k)+ B p (J a) (J k)) := by
        rw [neg_add]
        exact hh
    have hzero : (B p (J a) (J k)+B p (J a) (J k))+(B p (J a) (J k)+B p (J a) (J k)) = 𝟘 := by
        exact (congrArg (fun z => (B p (J a) (J k)+B p (J a) (J k))+z) heq).trans (add_neg_cancel _)
    have hn : (𝟙+𝟙 : F) ≠ 𝟘 := by
        have h : (𝟘 : QStar) < 𝟙+𝟙 := by decide +kernel
        have h' := ofQ_lt_ofQ h
        rw [ofQ_zero,ofQ_add,ofQ_one] at h'
        intro he
        rw [he] at h'
        exact TreeR.lt_irrefl _ h'
    have dbl (t : F) : t+t = (𝟙+𝟙)*t := by rw [right_distrib,one_mul]
    have hz (t : F) (ht : t+t = 𝟘) : t = 𝟘 := by
        rw [dbl,← mul_zero (𝟙+𝟙 : F)] at ht
        exact TreeR.mul_left_cancel_of_ne hn ht
    exact hz _ (hz _ hzero)

theorem common_graph_extension_impossible (J : R165Endo p)
    (h : ∀ x, generatorGraph p J (G x) = generatorGraph p J x)
    (ha : generatorGraph p J a = Gph p arm a)
    (hm : generatorGraph p J m = Gph p arm m) : False := by
    have he := equal_donor_weight p c b (generatorGraph p J) h
    rw [ha,hm,(graph_weights p c).1,(graph_weights p c).2] at he
    exact TreeR.zero_ne_one he.symm

theorem conserved_both_ways (Q : V p → F) :
    (∀ x, Q (G x) = Q x) ↔ (∀ x, Q (H x) = Q x) := by
    constructor
    · intro h x
      have hh := h (H x)
      rw [(inverse p c b x).2] at hh
      exact hh.symm
    · intro h x
      have hh := h (G x)
      rw [(inverse p c b x).1] at hh
      exact hh.symm

end CNNA.RadiativeEnergy
