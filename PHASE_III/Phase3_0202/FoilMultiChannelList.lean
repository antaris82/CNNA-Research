import Phase3_0202.FoilMultiChannelChart
import Phase3_0002.Independence
import Foundation.RealListSums

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open SComplex

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "M" => ffMCArm

private theorem ff_mc_sum_singleton_support {ι : Type} [DecidableEq ι]
    (L : List ι) (hL : NodupL L) (f : ι → F) (j : ι) (hj : InL j L)
    (hz : ∀ i, InL i L → i ≠ j → f i = 𝟘) : sumRL L f = f j := by
    have hs : NodupL [j] := ⟨fun h => h.elim,True.intro⟩
    have hsub : ∀ i, InL i [j] → InL i L := by
        intro i hi
        change i = j ∨ False at hi
        rcases hi with he | he
        · rw [he]; exact hj
        · exact he.elim
    have he := sumRL_sub_carrier (f := f) hs hL hsub
        (fun i hi hn => hz i hi (fun e => hn (Or.inl e)))
    rw [sumRL_single] at he
    exact he.symm

theorem ff_mc_single_support_sum_sq {ι : Type} [DecidableEq ι]
    (L : List ι) (hL : NodupL L) (f : ι → F) (j : ι) (hj : InL j L)
    (hz : ∀ i, InL i L → i ≠ j → f i = 𝟘) :
    sumRL L f * sumRL L f = sumRL L (fun i => f i*f i) := by
    have hs := ff_mc_sum_singleton_support L hL f j hj hz
    have he := ff_mc_sum_singleton_support L hL (fun i => f i*f i) j hj
        (fun i hi hn => by rw [hz i hi hn,mul_zero])
    rw [hs,he]

theorem ff_mc_sum_energy_excludes_single {ι : Type} [DecidableEq ι]
    (L : List ι) (hL : NodupL L) (f g : ι → F)
    (hs : sumRL L g = sumRL L f)
    (he : sumRL L (fun i => g i*g i) = sumRL L (fun i => f i*f i))
    (hd : sumRL L f * sumRL L f ≠ sumRL L (fun i => f i*f i)) :
    ¬ ∃ j, InL j L ∧ ∀ i, InL i L → i ≠ j → g i = 𝟘 := by
    intro hx
    obtain ⟨j,hj,hz⟩ := hx
    have hc := ff_mc_single_support_sum_sq L hL g j hj hz
    rw [hs,he] at hc
    exact hd hc

def ffMCArmList (p v : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → F) : H p :=
    p3bFiniteLinearSum p L (M p v k) f

theorem ff_mc_arm_list_coefficient (p v : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → F) (j : Child (r248Arity k)) (hj : InL j L) :
    B p (M p v k j) (ffMCArmList p v k L f) = f j := by
    unfold ffMCArmList
    rw [p3b_orthogonal_coefficient p L hL (M p v k) f
        (fun i j _ _ h => ff_buffer_arms_orthogonal p v k i j h o o) j hj]
    change f j * B p (ffBufferMode p v k (ffBufferWord k j o))
        (ffBufferMode p v k (ffBufferWord k j o)) = _
    rw [(ff_buffer_arm_gram p v k j).1 o,mul_one]

theorem ff_mc_arm_list_energy (p v : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → F) :
    omegaHaarCompletion_energy p (ffMCArmList p v k L f) = sumRL L (fun i => f i*f i) := by
    rw [← omegaHaarCompletion_pair_self]
    change B p (ffMCArmList p v k L f) (p3bFiniteLinearSum p L (M p v k) f) = _
    rw [p3b_finite_linear_sum_pair]
    apply sumRL_congr
    intro i hi
    rw [omegaHaarCompletion_pair_comm p (ffMCArmList p v k L f) (M p v k i),
        ff_mc_arm_list_coefficient p v k L hL f i hi]

theorem ff_mc_arm_list_read (p v : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → F) (j : Child (r248Arity k)) (hj : InL j L) :
    P p (ffBufferRead v k j) (ffMCArmList p v k L f) = S p (f j) (M p v k j) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_scale_right]
    change B p (P p (ffBufferRead v k j) z) (p3bFiniteLinearSum p L (M p v k) f) = _
    rw [p3b_finite_linear_sum_pair]
    have hproj : ∀ i, i ≠ j → P p (ffBufferRead v k j) (M p v k i) = omegaHaarCompletion_zero p := by
        intro i hi
        exact ff_buffer_read_cross p v k j i (fun he => hi (Child.ext he.symm)) o
    have hsum := ff_mc_sum_singleton_support L hL
        (fun i => f i * B p (P p (ffBufferRead v k j) z) (M p v k i)) j hj
        (fun i _ hi => by rw [omegaHaarCompletion_reminimize_selfAdjoint,hproj i hi,
            omegaHaarCompletion_pair_zero_right,mul_zero])
    rw [hsum,omegaHaarCompletion_reminimize_selfAdjoint]
    change f j * B p z (P p (ffBufferRead v k j) (ffBufferMode p v k (ffBufferWord k j o))) = _
    rw [ff_buffer_read_same]
    rfl

def ffMCCycleEdges {ι : Type} (first : ι) : ι → List ι → List (ι × ι)
    | cur, [] => [(cur,first)]
    | cur, next :: rest => (cur,next) :: ffMCCycleEdges first next rest

theorem ff_mc_cycle_edges_balance {ι : Type} (f : ι → F) (first cur : ι) (rest : List ι) :
    sumRL (ffMCCycleEdges first cur rest) (fun e => f e.1 + -f e.2) = f cur + -f first := by
    induction rest generalizing cur with
    | nil => exact sumRL_single (cur,first) _
    | cons next rest ih =>
        change (f cur + -f next)+sumRL (ffMCCycleEdges first next rest) (fun e => f e.1 + -f e.2) = _
        rw [ih,add_assoc,← add_assoc (-f next),neg_add_cancel,zero_add]

theorem ff_mc_closed_cycle_balance {ι : Type} (f : ι → F) (first : ι) (rest : List ι) :
    sumRL (ffMCCycleEdges first first rest) (fun e => f e.1 + -f e.2) = 𝟘 := by
    rw [ff_mc_cycle_edges_balance,add_neg_cancel]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mc_single_support_sum_sq
#print axioms LocalStar.Rootless.ff_mc_sum_energy_excludes_single
#print axioms LocalStar.Rootless.ff_mc_arm_list_coefficient
#print axioms LocalStar.Rootless.ff_mc_arm_list_energy
#print axioms LocalStar.Rootless.ff_mc_arm_list_read
#print axioms LocalStar.Rootless.ff_mc_cycle_edges_balance
#print axioms LocalStar.Rootless.ff_mc_closed_cycle_balance
