import Phase3_0223.CL221ParentReturn
import Phase3_0223.CL221RefinementChain
import Phase3_0223.CL221SimplexAngle

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ResonantPhaseRead
open StarCompression StarPeriod SimplexAngle

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "m" => StarSampling.seven
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => (fun p => omegaHaarCompletion_reminimize p (r249Base p k))
local notation "W" => (fun p => turn p k m)
local notation "V" => (fun p i => ffMCSibV p k i)
local notation "J" => Child (r248Arity k)
local notation "h₂" => ofQ r242HalfQ
local notation "h₄" => ofQ r242QuarterQ
local notation "abs" => SComplex.absR

def phaseA (p : N) (i : J) : H p := W p (V p i)
def phaseB (p : N) (i : J) : H p := W p (phaseA p i)

def nextSample (p : N) (i : J) (x : H p) : F :=
    B p (V p i) (P p (W p x))

def cap : F := ofQ (r242HalfQ + r242QuarterQ)

theorem same_data (p : N) (i : J) :
    P p (phaseA p i) = P p (phaseB p i) ∧
    B p (phaseA p i) (phaseA p i) = 𝟙 ∧ B p (phaseB p i) (phaseB p i) = 𝟙 := by
    refine ⟨(same_read p i).symm, turned_unit p i, ?_⟩
    unfold phaseB
    rw [turn_pair, phaseA, turned_unit]

theorem next_values (p : N) (i : J) :
    nextSample p i (phaseA p i) = -h₂ ∧ nextSample p i (phaseB p i) = 𝟙 := by
    constructor
    · change B p (V p i) (P p (W p (W p (V p i)))) = -h₂
      dsimp only
      rw [same_read, projection, omegaHaarCompletion_pair_scale_right, unit, mul_one]
    · change B p (V p i) (P p (triple p k m (V p i))) = 𝟙
      dsimp only
      rw [third, fixed, unit]

private theorem cap_nonneg : (𝟘 : F) ≤ cap := by
    unfold cap
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (by decide +kernel)

private theorem separation : (𝟙 : F) + -(-h₂) = cap + cap := by
    unfold cap
    rw [neg_neg, ← ofQ_one, ← ofQ_add, ← ofQ_add]
    rw [add_add_add_comm r242HalfQ r242QuarterQ r242HalfQ r242QuarterQ,
        r242_half_twice, r242_quarter_twice]

private theorem right_mid : (𝟙 : F) + -h₄ = cap := by
    unfold cap
    rw [← ofQ_neg, ← ofQ_one, ← ofQ_add]
    apply congrArg (fun q : QStar => (ofQ q : F))
    have h : r242HalfQ + r242QuarterQ + r242QuarterQ = 𝟙 := by
        rw [add_assoc, r242_quarter_twice, r242_half_twice]
    calc
        (𝟙 : QStar) + -r242QuarterQ = (r242HalfQ + r242QuarterQ + r242QuarterQ) + -r242QuarterQ :=
            congrArg (fun z => z + -r242QuarterQ) h.symm
        _ = r242HalfQ + r242QuarterQ := by rw [add_assoc, add_neg_cancel, add_zero]


private theorem left_mid : (h₄ : F) + -(-h₂) = cap := by
    unfold cap
    rw [neg_neg, ← ofQ_add, add_comm r242QuarterQ r242HalfQ]

private theorem double_cancel_le {x y : F} (h : x+x ≤ y+y) : x ≤ y := by
    apply TreeR.le_of_not_lt
    intro hy
    have hg := TreeR.add_lt_add_right y hy
    have hh := TreeR.add_lt_add_right x hy
    rw [add_comm y x] at hh
    exact TreeR.not_lt_of_le h (TreeR.lt_trans hg hh)

def fits (p : N) (i : J) (e : F) (L : H p → F → F) : Prop :=
    abs (nextSample p i (phaseA p i) + -L (P p (phaseA p i)) (B p (phaseA p i) (phaseA p i))) ≤ e ∧
    abs (nextSample p i (phaseB p i) + -L (P p (phaseB p i)) (B p (phaseB p i) (phaseB p i))) ≤ e

theorem sharp_two_phase (p : N) (i : J) (e : F) :
    (∃ L, fits p i e L) ↔ cap ≤ e := by
    obtain ⟨hp, ha, hb⟩ := same_data p i
    obtain ⟨va, vb⟩ := next_values p i
    constructor
    · rintro ⟨L, h⟩
      rcases h with ⟨hA, hB⟩
      rw [va, ha] at hA
      rw [vb, hb, ← hp] at hB
      let g := L (P p (phaseA p i)) 𝟙
      have ht := SComplex.absR_sub_triangle (𝟙 : F) g (-h₂)
      have hn := TreeR.add_le_add cap_nonneg cap_nonneg
      rw [zero_add] at hn
      rw [separation, SComplex.absR_of_nonneg hn, SComplex.absR_sub_comm g (-h₂)] at ht
      exact double_cancel_le (TreeR.le_trans ht (TreeR.add_le_add hB hA))
    · intro he
      refine ⟨fun _ _ => h₄, ?_⟩
      unfold fits
      dsimp only
      rw [va, vb, SComplex.absR_sub_comm (-h₂) h₄, left_mid, right_mid, SComplex.absR_of_nonneg cap_nonneg]
      exact ⟨he, he⟩

theorem binary_three_not_identity (p : N) (i : Child (r248Arity o)) :
    triple p o k (JoinedStar.y p i) ≠ JoinedStar.y p i := by
    intro he
    change JoinedStar.triple (JoinedStar.W0 p) (JoinedStar.y p i) = JoinedStar.y p i at he
    rw [JoinedStar.y_first] at he
    have h := congrArg (B p (JoinedStar.y p i)) he
    rw [omegaHaarCompletion_pair_neg_right, JoinedStar.y_unit] at h
    have ht := congrArg (fun z : F => z + 𝟙) h
    rw [neg_add_cancel] at ht
    have hh := r166Half_double (𝟙 : F)
    rw [← ht, mul_zero] at hh
    exact zero_ne_one hh

end LocalStar.Rootless.ResonantPhaseRead
