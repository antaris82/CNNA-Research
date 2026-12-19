import Phase3_0020.DirectedContraction
import Phase3_0021.BirthSchedule
import Phase3_0058.PairShift

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.FirstBirth
open Energy FTree Ground

variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "T" => p3bhPairShift o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun k => TreeN.succ (p3gTwice k))
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "B" => omegaHaarCompletion_pair o
local notation "F" => r181ResponseEval o (p3uBirthExpr o b x ρ (p3gTwice TreeN.one))

theorem first_birth_read : B (e TreeN.one) (F (e TreeN.zero)) = 𝟙 := by
    have h := p3u_birth_completed_read o b x ρ TreeN.zero
    change F (e TreeN.zero) = e TreeN.one at h
    rw [h,← p3i_pair_unit_realize o b x ρ TreeN.one]
    exact p3i_pair_unit_energy o b x ρ TreeN.one

theorem shift_next_unit (i j : TreeN) (h : c (T (u i)) j = 𝟙) :
    T (u i) = u j := by
    have hn (A : V) : E (T A) (T A) ≤ E A A := by
        have he : E (T A) (T A) = E A A := p3bh_shift_pair o b x ρ A A
        rw [he]
        exact TreeR.le_refl _
    have ht : p3pTransfer o b x ρ T i j = 𝟙 := by
        unfold p3pTransfer
        rw [h,one_mul]
    rw [p3t_saturated_unit_column o b x ρ T hn i j ht,h,p3h_pair_scale_one]

theorem shift_next_even (n : TreeN) :
    T (u (ev n)) = u (ev (TreeN.succ n)) := by
    apply shift_next_unit
    rw [p3bh_shift_even,p3k_unit_coefficient_self]

theorem shift_next_odd (n : TreeN) :
    T (u (od n)) = u (od (TreeN.succ n)) := by
    apply shift_next_unit
    rw [p3bh_shift_odd,p3k_unit_coefficient_self]

theorem shift_stationary_read (S : V → V) (hs : ∀ X Y, E (T X) (S (T Y)) = E X (S Y))
    (n : TreeN) : c (S (u (ev n))) (od n) = c (S (u TreeN.zero)) TreeN.one := by
    induction n with
    | nil => rfl
    | cons a n ih =>
        cases a
        change c (S (u (ev (TreeN.succ n)))) (od (TreeN.succ n)) = _
        rw [← ih,p3m_coeff_pair,p3m_coeff_pair,← shift_next_even,← shift_next_odd,hs]

theorem first_birth_rigidity (S : V → V)
    (hsk : ∀ X Y, E (S X) Y = -E X (S Y))
    (hco : ∀ X, E (S X) (S X) ≤ E X X)
    (hs : ∀ X Y, E (T X) (S (T Y)) = E X (S Y))
    (hf : c (S (u TreeN.zero)) TreeN.one = B (e TreeN.one) (F (e TreeN.zero)))
    (A : V) : S A = J A := by
    apply p3t_directed_contraction_unique o b x ρ S hsk hco _ A
    intro n
    exact (shift_stationary_read o b x ρ S hs n).trans (hf.trans (first_birth_read o b x ρ))

theorem first_birth_commuting (S : V → V)
    (hsk : ∀ X Y, E (S X) Y = -E X (S Y))
    (hco : ∀ X, E (S X) (S X) ≤ E X X)
    (hs : ∀ X, S (T X) = T (S X))
    (hf : c (S (u TreeN.zero)) TreeN.one = B (e TreeN.one) (F (e TreeN.zero)))
    (A : V) : S A = J A := by
    apply first_birth_rigidity o b x ρ S hsk hco _ hf A
    intro X Y
    rw [hs]
    exact p3bh_shift_pair o b x ρ X (S Y)

end LocalStar.Rootless.FirstBirth
