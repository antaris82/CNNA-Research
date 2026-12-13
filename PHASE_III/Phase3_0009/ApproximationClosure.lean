import Phase3_0002.Independence
import Phase3_0006.ChainHilbert
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G548HaarCompletionDiagonal
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Phase3_0009.PairMasks
import Phase3_0008.PairSpaceLaws
import Phase3_0008.PairedAlgebra
import Phase3_0007.ChainCoordinates
import Phase3_0007.SquareSeries
import Phase3_0007.PairedSeries
import Phase3_0006.NamedSeries
import Phase3_0003.LimitGeometry
import ConsolidatedR73.HilbertBridges

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "P" => (fun n => p3gFiniteProjection o b (x::ρ) (p3gPrefix (p3gTwice n)))
local notation "E" => omegaHaarCompletion_pair o
local notation "e" => p3fUnitIncrement o b (x::ρ)

def p3iPrefixModulus (X : R174Vector o) (μ : TreeN → TreeN) : Prop :=
  ∀ k n, TreeN.PathLE (μ k) n → r73HaarSqDist o X (P n X) ≤ TreeR.ofQ (eps (K := QStar) k)

theorem p3i_block_prefix_modulus (D : P3gBlockData) : p3iPrefixModulus o b x ρ (p3gBlockLimit o b x ρ D) D.modulus := by
  intro k n hn
  dsimp only; rw [p3h_block_projection_partial]
  apply p3c_limit_sqdist_bound o _ _ (p3g_block_limit_converges o b x ρ D) n n
  intro m hm
  unfold p3gBlockPartial
  rw [p3g_partial_sqdist o b x ρ _ _ _ (p3g_twice_mono n m hm)]
  exact D.tail k n m hn hm

theorem p3i_projection_square_tail (X : R174Vector o) (μ : TreeN → TreeN) (hμ : p3iPrefixModulus o b x ρ X μ) :
    ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE n m →
      p3gSquareSum (fun i => E (e i) X) (p3gTwice m) + -p3gSquareSum (fun i => E (e i) X) (p3gTwice n) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  intro k n m hn hm
  let c := fun i => E (e i) X
  have hb : p3gSquareSum c (p3gTwice m) ≤ E X X := p3g_bessel o b x ρ _ (p3g_prefix_nodup _) X
  have he := p3g_finite_projection_pythagoras o b x ρ (p3gPrefix (p3gTwice n)) (p3g_prefix_nodup _) X
  have hsq : E (P n X) (P n X) = p3gSquareSum c (p3gTwice n) := p3f_unit_sum_pair o b x ρ _ (p3g_prefix_nodup _) c c
  change E X X = E (P n X) (P n X) + E (omegaHaarCompletion_difference o X (P n X)) (omegaHaarCompletion_difference o X (P n X)) at he
  rw [hsq,omegaHaarCompletion_pair_self o (omegaHaarCompletion_difference o X (P n X))] at he
  have hp : E X X = p3gSquareSum c (p3gTwice n) + r73HaarSqDist o X (P n X) := he
  have hh := TreeR.add_le_add_right (-p3gSquareSum c (p3gTwice n)) hb
  rw [hp,add_right_comm,add_neg_cancel,zero_add] at hh
  exact TreeR.le_trans hh (hμ k n hn)

theorem p3i_realized_of_prefix_modulus (X : R174Vector o) (μ : TreeN → TreeN) (hμ : p3iPrefixModulus o b x ρ X μ) : p3hRealized o b x ρ X := by
  obtain ⟨names,hnames⟩ := p3g_coefficient_names_exist o b (x::ρ) X
  let S : P3gStreams := ⟨fun n => names (p3gTwice n),fun n => names (TreeN.succ (p3gTwice n))⟩
  have hc : p3gStreamCoeff S = fun i => E (e i) X := by
    funext i
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3g_stream_even]; exact hnames _
    · rw [p3g_stream_odd]; exact hnames _
  let D : P3gBlockData := ⟨S,μ,by
    intro k n m hn hm
    rw [hc]
    exact p3i_projection_square_tail o b x ρ X μ hμ k n m hn hm⟩
  refine ⟨D,?_⟩
  apply omegaHaarCompletion_limit_unique o _ _ _ (p3g_block_limit_converges o b x ρ D)
  have he : p3gBlockPartial o b (x::ρ) D = fun n => P n X := by
    funext n
    unfold p3gBlockPartial p3gPartial p3gFiniteProjection
    change p3bFiniteLinearSum o _ (p3fUnitIncrement o b (x::ρ)) (p3gStreamCoeff S) = _
    rw [hc]
  rw [he]
  apply (r73_haarConverges_iff_sqDist o _ X).2
  intro k
  exact ⟨μ k,hμ k⟩

theorem p3i_realized_iff_prefix_modulus (X : R174Vector o) : p3hRealized o b x ρ X ↔ ∃ μ, p3iPrefixModulus o b x ρ X μ := by
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨D.modulus,p3i_block_prefix_modulus o b x ρ D⟩
  · rintro ⟨μ,hμ⟩
    exact p3i_realized_of_prefix_modulus o b x ρ X μ hμ

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3iPrefixModulus
#print axioms LocalStar.Rootless.p3i_block_prefix_modulus
#print axioms LocalStar.Rootless.p3i_projection_square_tail
#print axioms LocalStar.Rootless.p3i_realized_of_prefix_modulus
#print axioms LocalStar.Rootless.p3i_realized_iff_prefix_modulus
