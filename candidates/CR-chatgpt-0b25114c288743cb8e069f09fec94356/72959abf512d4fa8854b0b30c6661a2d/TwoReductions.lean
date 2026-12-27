import StableAddress
import IndependentCuts

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

open ListOps CNNA.UniformFoil

local notation "N" => r85D_energyNorm p
local notation "Edge" => OmegaOrientedEdge o
local notation "C" => r164EdgeProjection p
local notation "δ" => (eps : TreeN → QStar)
local notation "diff" => omegaHaarCompletion_difference p

theorem restore (x y : H) : A x (diff y x) = y := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        add_comm (B w y),← add_assoc,add_neg_cancel,zero_add]

theorem flip_energy (x y : H) : E (diff y x) = E (diff x y) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        neg_add,neg_add,neg_neg,neg_neg,add_comm (-(B x y)) (B x x),
        add_comm (-(B y x)) (B y y),add_comm]

theorem finite_core (x : H) (t : F) (ht : 𝟘 < t) :
    ∃ l : List Edge, ∀ m : List Edge, NodupL m → covers l m → E (diff (C m x) x) < t := by
    obtain ⟨k,hk⟩ := small_product 𝟙 t (TreeR.le_of_lt TreeR.zero_lt_one) ht
    rw [one_mul] at hk
    obtain ⟨l,hl⟩ := common_core p x k
    refine ⟨l,?_⟩
    intro m hm hc
    let y := diff x (C m x)
    have h := hl m hm hc
    have e := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p y) h
    have hq : (𝟘 : F) ≤ ofQ (δ k) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg _)
    have f := TreeR.mul_le_mul_of_nonneg_left hq h
    rw [mul_comm (ofQ (δ k)) (N y),← ofQ_mul,← eps_add] at f
    have r := ofQ_le_ofQ (eps_le_eps (K := QStar) ((TreeN.le_iff_exists_add k (k+k)).2 ⟨k,rfl⟩))
    rw [flip_energy,← r85D_energyNorm_square]
    exact TreeR.lt_of_le_of_lt (TreeR.le_trans (TreeR.le_trans e f) r) hk

theorem independent (k : TreeN) :
    ∃ l : List Edge, (∃ t, ∀ j, TreeN.PathLE t j → covers l (omegaEdgeExhaustion j)) ∧
        ∀ a b : List Edge, NodupL a → covers l a → NodupL b → covers l b →
        ∀ n j : TreeN, detected p (W (C a (birth p k)) (four+n)) (W (C b (birth p k)) (four+n)) j ↔ j = n := by
    obtain ⟨l,hl⟩ := finite_core p (birth p k) level level_positive
    refine ⟨l,possible l,?_⟩
    intro a b ha ra hb rb n j
    have e := uniform p k n j _ _ (hl _ ha ra) (hl _ hb rb)
    rw [restore,restore] at e
    exact e

end CNNA.JointTransport
