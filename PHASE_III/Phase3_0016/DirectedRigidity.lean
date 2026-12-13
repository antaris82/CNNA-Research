import Phase3_0015.PrefixSelection
import Phase3_0015.DirectedNormalization
import Phase3_0013.OrderedPair
import Phase3_0014.BandwidthSelection
import Phase3_0010.DiagonalObstruction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "ev" => p3gTwice
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ

def p3pDirectedCompatible (T : V → V) : Prop :=
  ∀ n, R (T (u (ev n))) = r181ResponseEval o
    (p3oNormalizedDirectedExpr o b x ρ (ev n) (TreeN.succ (ev n))) (R (u (ev n)))

theorem p3p_J_directed : p3pDirectedCompatible o b x ρ J := by
  intro n
  exact (p3o_directed_even_J o b x ρ n).symm

theorem p3p_directed_forward (T : V → V) (hd : p3pDirectedCompatible o b x ρ T) (n : TreeN) :
    T (u (ev n)) = u (TreeN.succ (ev n)) := by
  apply p3h_pair_realize_injective o b x ρ
  calc
    _ = _ := hd n
    _ = R (J (u (ev n))) := p3o_directed_even_J o b x ρ n
    _ = _ := congrArg R (p3i_pair_unit_J_odd o b x ρ n)

theorem p3p_directed_reverse (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hc : p3oEvenCutCompatible o b x ρ T) (hd : p3pDirectedCompatible o b x ρ T) (n : TreeN) :
    T (u (TreeN.succ (ev n))) = A₋ (u (ev n)) := by
  have he := p3n_single_column o b x ρ (T (u (TreeN.succ (ev n)))) (ev n)
    (fun j hj => p3o_odd_cut_column o b x ρ T hs hc n j hj)
  rw [p3n_skew_coeff o b x ρ T hs (TreeN.succ (ev n)) (ev n),p3p_directed_forward o b x ρ T hd,
    p3k_unit_coefficient_self] at he
  calc
    _ = Aₛ (-𝟙) (u (ev n)) := he
    _ = Aₛ 𝟙 (A₋ (u (ev n))) := (p3m_scale_neg_vector o b x ρ 𝟙 _).symm
    _ = _ := p3h_pair_scale_one o b x ρ _

theorem p3p_skew_unit_ext (T S : V → V) (ht : ∀ A B, E (T A) B = -E A (T B))
    (hs : ∀ A B, E (S A) B = -E A (S B)) (h : ∀ i, T (u i) = S (u i)) (A : V) : T A = S A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T A) i = c (S A) i
  have hT : c (T A) i = -E (T (u i)) A := by
    rw [p3m_coeff_pair,ht,neg_neg]
  have hS : c (S A) i = -E (S (u i)) A := by
    rw [p3m_coeff_pair,hs,neg_neg]
  rw [hT,hS,h]

theorem p3p_directed_unique (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hc : p3oEvenCutCompatible o b x ρ T) (hd : p3pDirectedCompatible o b x ρ T) (A : V) : T A = J A := by
  apply p3p_skew_unit_ext o b x ρ T J hs (p3h_pair_J_skew o b x ρ) _ A
  intro i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3p_directed_forward o b x ρ T hd,p3i_pair_unit_J_odd]
  · rw [p3p_directed_reverse o b x ρ T hs hc hd,p3m_unit_J_reverse]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pDirectedCompatible
#print axioms LocalStar.Rootless.p3p_J_directed
#print axioms LocalStar.Rootless.p3p_directed_forward
#print axioms LocalStar.Rootless.p3p_directed_reverse
#print axioms LocalStar.Rootless.p3p_skew_unit_ext
#print axioms LocalStar.Rootless.p3p_directed_unique
