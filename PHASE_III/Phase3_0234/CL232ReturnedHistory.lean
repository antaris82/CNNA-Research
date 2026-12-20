import Phase3_0234.CL232Frontier
import Phase3_0225.CL223MeanResponse

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ReturnedHistory
open Frontier MaskLimit OtherRoot SignMask

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "J" => OmegaOrientedEdge TreeN.zero
local notation "U" => r163EdgeUnit
local notation "G" => omegaHaarCompletion_neg
local notation "B" => omegaHaarCompletion_pair
local notation "D" => r73HaarSqDist
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "L" => TreeN.PathLE
local notation "pin" => omegaHaarNamedEnergyCompletion_pinned
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "epsR" k => ofQ (eps (K := QStar) k)

variable (p : N) (a : TreeN → N) (b m : TreeN → TreeN) (X : TreeN → H p)

def Runs := ∀ n, X (s n) = pulse p a b m n (X n)

theorem budget (hx : Runs p a b m X) (j : TreeN) : E p (X j) = E p (X o) := by
  induction j with
  | nil => rfl
  | cons c j h =>
    cases c
    change E p (X (s j)) = _
    rw [hx j,← omegaHaarCompletion_pair_self, pulse, move_pair, omegaHaarCompletion_pair_self,h]

theorem limit_budget (hx : Runs p a b m X) (y : H p) (hy : OmegaHaarCompletionConverges p X y) :
    E p y = E p (X o) := by
  have hc : TreeR.ConvergesTo (fun n => E p (X n)) (E p y) := by
    induction y using Quotient.ind with
    | _ Y =>
      exact omegaPinnedRealStrong_supData_energy_converges
        (fun n => pin p (X n)) (omegaHaarNamedEnergyLimit p Y) hy
        (fun n => E p (X n)) (fun n => omegaHaarCompletion_energy_exact p (X n))
        (omegaPrimitiveTruncation_supData p _ (omegaHaarNamedEnergyLimit_truncation p Y))
  apply TreeR.limit_unique hc
  intro k
  refine ⟨o,?_⟩
  intro n _
  dsimp only
  rw [budget p a b m X hx n]
  have h := TreeR.add_le_add (TreeR.le_refl (E p (X o)))
    (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps (K := QStar) k))
  rw [add_zero] at h
  exact ⟨h,h⟩

theorem recurrent_fixed (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (hx : Runs p a b m X) (y : H p) (hy : OmegaHaarCompletionConverges p X y)
    (u : N) (hu : ∀ k, ∃ n, L k n ∧ a n = u) :
    y = SignMask.flip p (row u) y := by
  apply r77C_eq_of_sqDist_small
  intro k
  obtain ⟨j,hj⟩ := Frontier.one p a b m hb hm y (s (s k))
  obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hy (s (s (s (s k))))
  obtain ⟨n,hn,he⟩ := hu (TreeN.maxN j i)
  have hn' := TreeN.le_of_maxN_le_right hn
  have ha := hj n (TreeN.le_of_maxN_le_left hn)
  unfold Signs Frontier.trace at ha
  rw [← he]
  apply close p _ _ (pulse p a b m n y) k
  · apply close p _ _ (X (s n))
    · exact hi _ (TreeN.le_trans hn' (TreeN.le_succ n))
    · rw [hx n,pulse,SignMask.iso p _ (move_pair p (a n) (b n) (m n))]
      exact hi n hn'
  · rw [sq_symm]
    exact ha

theorem lost_row (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (hx : Runs p a b m X) (y : H p) (hy : OmegaHaarCompletionConverges p X y)
    (u : N) (hu : ∀ k, ∃ n, L k n ∧ a n = u) (c : TreeN) :
    r164EdgeCoord p y (u,c) = 𝟘 := by
  have he := congrArg (fun z => r164EdgeCoord p z (u,c)) (recurrent_fixed p a b m X hb hm hx y hy u hu)
  rw [coord,sign,ite_eq_left (show row u (u,c).1 = true from decide_eq_true rfl)] at he
  let d := r164EdgeCoord p y (u,c)
  have hd : d + d = 𝟘 := by
    conv => lhs; rhs; rw [show d = -d from he]
    exact add_neg_cancel d
  change d = _
  rw [← one_mul d,← MeanResponse.half_sum,right_distrib,← left_distrib,hd,mul_zero]

theorem zero_limit (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (ha : Returns a)
    (hx : Runs p a b m X) (y : H p) (hy : OmegaHaarCompletionConverges p X y) : y = Z p := by
  apply r164EdgeCoord_ext p
  rintro ⟨u,c⟩
  rw [lost_row p a b m X hb hm hx y hy u (ha u)]
  exact (omegaHaarCompletion_pair_zero_left p _).symm

theorem iff_zero (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (ha : Returns a)
    (hx : Runs p a b m X) (y : H p) :
    OmegaHaarCompletionConverges p X y ↔ X o = Z p ∧ y = Z p := by
  constructor
  · intro hy
    have hz := zero_limit p a b m X hb hm ha hx y hy
    refine ⟨(omegaHaarCompletion_pair_definite p _).mp ?_,hz⟩
    rw [omegaHaarCompletion_pair_self,← limit_budget p a b m X hx y hy,hz,
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]
  · rintro ⟨hz,rfl⟩
    apply (r73_haarConverges_iff_sqDist _ _ _).mpr
    intro k
    refine ⟨o,fun n _ => ?_⟩
    have hh : X n = Z p := by
      apply (omegaHaarCompletion_pair_definite p _).mp
      rw [omegaHaarCompletion_pair_self,budget p a b m X hx n,hz,
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]
    rw [hh]
    unfold r73HaarSqDist
    rw [(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,← omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_zero_left]
    exact TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps k)

theorem example_iff (r : N) (hm : ∀ n, L n (m n))
    (hx : Runs p (fun n => (Revisit.schedule r n).root) (fun n => n) m X) (y : H p) :
    OmegaHaarCompletionConverges p X y ↔ X o = Z p ∧ y = Z p := by
  apply iff_zero p _ _ m X (fun j => ⟨j,fun _ h => h⟩) hm _ hx
  intro u k
  obtain ⟨n,hn,he⟩ := Revisit.hits r u k
  exact ⟨n,TreeN.le_of_lt hn,he⟩

end LocalStar.Rootless.ReturnedHistory
