import Phase3_0223.CL221StarPeriod
import Phase3_0223.CL221JoinedStar

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ParentReturn
open StarCompression StarPeriod StarSampling SComplex FTree

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "A" => r249Base
local notation "J" k => Child (r248Arity k)

theorem root_synthesis (p : N) (k : TreeN) (a : TreeN → QStar)
    (ha : FinSum.sumC (r248Arity k) (fun i => a i.idx) = 𝟘) :
    r249Block p k [] a =
      visible p k (fun i => ofQ (𝟙 + -inv (r249P k)) * ofQ (a i.idx)) := by
  let f := fun i : J k => ofQ (𝟙 + -inv (r249P k)) * ofQ (a i.idx)
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply r249_zero_of_block_orth p k
  · rw [omegaHaarCompletion_reminimize_difference,r249C_block_fixed,visible_fixed]
  intro w b hb
  change B p (D p (r249Block p k [] a) (visible p k f)) (r249Block p k w b) = 𝟘
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm p (visible p k f)]
  unfold visible
  rw [p3b_finite_linear_sum_pair]
  cases w with
  | nil =>
    have hh : (fun i : J k => f i * B p (r249Block p k [] b) (ffMCSibV p k i)) =
        (fun i : J k => ofQ (𝟙 + -inv (r249P k)) * ofQ (a i.idx * b i.idx)) := by
      funext i
      unfold f
      change _ * B p (r249Block p k [] b) (r249Eval p k [] i) = _
      rw [r249_eval_pair p k [] i b hb,mul_assoc,ofQ_mul]
    rw [r249_block_pair_same p k [] a b ha hb,hh,sumRL_mul_left,
      sumRL_ofQ (fun i : J k => a i.idx * b i.idx),ofQ_mul,
      sumL_eq_sumList,FinSum.sumC_eq_fold,add_neg_cancel]
  | cons i w =>
    have hn : ([] : R248Word k) ≠ i::w := by intro h; cases h
    rw [r249_block_pair_distinct p k [] (i::w) a b ha hb hn]
    have hz : sumRL (Child.enum (r248Arity k))
        (fun j => f j * B p (r249Block p k (i::w) b) (ffMCSibV p k j)) = 𝟘 := by
      apply sumRL_eq_zero
      intro j _
      change _ * B p (r249Block p k (i::w) b) (r249Eval p k [] j) = 𝟘
      rw [omegaHaarCompletion_pair_comm,r249_eval_block_off p k [] _ j b hb hn,mul_zero]
    rw [hz,neg_zero,add_zero]

theorem last_letter {α : Type} (i : α) (w : List α) :
    ∃ (j : α) (v : List α), i::w = appL v [j] := by
  induction w generalizing i with
  | nil => exact ⟨i,[],rfl⟩
  | cons j w ih =>
    obtain ⟨a,v,h⟩ := ih j
    exact ⟨a,i::v,congrArg (List.cons i) h⟩

theorem block_return (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (w : R248Word k) (a : TreeN → QStar)
    (ha : FinSum.sumC (r248Arity k) (fun i => a i.idx) = 𝟘) :
    triple p k m (r249Block p k w a) = r249Block p k w a := by
  cases w with
  | nil => rw [root_synthesis p k a ha,triple_visible p k m hkm hq]
  | cons i w =>
    obtain ⟨j,v,h⟩ := last_letter i w
    rw [h]
    have he := JoinedStar.child_fix p k m j _
      (r249_block_below_fixed p k m (TreeN.le_of_lt hkm) [j] v a ha)
    have ht := JoinedStar.turn_fixed p k m _ (r249C_block_fixed p k _ a) he
    unfold triple
    rw [ht,ht,ht]

theorem parent_return (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (x : H p) :
    P p (A p k) (triple p k m x) = P p (A p k) x := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply r249_zero_of_block_orth p k
  · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
      omegaHaarCompletion_reminimize_idem]
  intro w b hb
  change B p (D p _ _) (r249Block p k w b) = 𝟘
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_reminimize_selfAdjoint,
      omegaHaarCompletion_reminimize_selfAdjoint,r249C_block_fixed,
      ← triple_self p k m hkm hq,block_return p k m hkm hq w b hb,add_neg_cancel]

theorem all_returns (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hq : StarSampling.four (gain k m) = 𝟙) (j : TreeN) (x : H p) :
    P p (A p k) (StarStride.orbit p k m ((s TreeN.two)*j) x) = P p (A p k) x := by
  induction j with
  | nil => rfl
  | cons c j ih =>
    cases c
    change P p (A p k) (StarStride.orbit p k m ((s TreeN.two)*(s j)) x) = _
    rw [TreeN.mul_succ]
    change P p (A p k) (triple p k m (StarStride.orbit p k m ((s TreeN.two)*j) x)) = _
    rw [parent_return p k m hkm hq,ih]

theorem closed_is_static (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (n : TreeN)
    (L : H p → H p)
    (h : ∀ x, P p (A p k) (StarStride.orbit p k m (s n) x) = L (P p (A p k) x))
    (x : H p) : L (P p (A p k) x) = P p (A p k) x := by
  obtain ⟨hq,j,hj⟩ := required p k m hkm n ⟨L,h⟩
  rw [← h,hj]
  exact all_returns p k m hkm hq j x

end LocalStar.Rootless.ParentReturn
