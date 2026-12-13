import Phase3_0130.MonotoneDiagonal
import Phase3_0148.ResponseComplementNet
import LocalStar.TreeRBounds

set_option maxHeartbeats 6000000

open CSR CRing TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "J" => omegaHaarCompletion_rebase
local notation "Cut" => OmegaHaarAnchorIndex

def ffCofinalCut (b n : TreeN) : Cut := ⟨.spine (TreeZ.ofN n),b⟩

def ffCofinalData (p : N) (b : TreeN) (x : H p) (n : TreeN) : H p :=
  Q p (ffCofinalCut b n) x

theorem ff_cofinal_cut_decreasing (b m n : TreeN) (h : TreeN.PathLE m n) :
    OmegaHaarAnchorLE (ffCofinalCut b n) (ffCofinalCut b m) :=
  p3egHost_spine_le _ _ _ _ (TreeZ.ofN_le_ofN h) (TreeN.le_refl _)

private theorem ff_cofinal_height (z : TreeZ) : TreeZ.LE z (TreeZ.ofN z.pos) := by
  have h : TreeZ.LE (TreeZ.ofN z.pos + -TreeZ.ofN z.neg) (TreeZ.ofN z.pos) := by
    change TreeZ.NonNeg (TreeZ.ofN z.pos + -(TreeZ.ofN z.pos + -TreeZ.ofN z.neg))
    rw [CRing.neg_add,CRing.neg_neg,← CSR.add_assoc,CRing.add_neg_cancel,CSR.zero_add]
    exact TreeZ.nonNeg_ofN _
  rwa [← TreeZ.mkZ_eq_sub,TreeZ.mkZ_self] at h

theorem ff_cofinal_visible_modulus (p : N) (b : TreeN) (x : H p) (k : TreeN) :
    ∃ m : TreeN, ∀ n : TreeN, TreeN.PathLE m n →
      E p (P p (ffCofinalCut b n) x) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨z,hz⟩ := p3eg_inner_tail p x k
  exact ⟨z.pos,fun n h => hz _ (TreeZ.le_trans (ff_cofinal_height z) (TreeZ.ofN_le_ofN h)) b⟩

private theorem ff_cofinal_residual_zero (p : N) (a : Cut) (x : H p) :
    Q p a x = Z p ↔ P p a x = x := by
  change D p x (P p a x) = Z p ↔ _
  exact (omegaHaarCompletion_difference_zero_iff p x (P p a x)).trans eq_comm

private theorem ff_cofinal_residual_difference (p : N) (a : Cut) (x y : H p) :
    Q p a (D p x y) = D p (Q p a x) (Q p a y) := by
  change D p (D p x y) (P p a (D p x y)) = D p (D p x (P p a x)) (D p y (P p a y))
  rw [omegaHaarCompletion_reminimize_difference]
  apply omegaHaarCompletion_pair_ext p
  intro u
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  exact add_add_add_comm _ _ _ _

theorem ff_cofinal_no_common_blind (p : N) (b : TreeN) (x : H p)
    (h : ∀ n, ffCofinalData p b x n = Z p) : x = Z p := by
  have he : E p x = 𝟘 := by
    apply LocalStar.RBound.eq_zero_of_le_eps (omegaHaarCompletion_energy_nonneg p x)
    intro k
    obtain ⟨m,hm⟩ := ff_cofinal_visible_modulus p b x k
    have hc := hm m (TreeN.le_refl m)
    rw [(ff_cofinal_residual_zero p _ x).mp (h m)] at hc
    exact hc
  exact (omegaHaarCompletion_pair_definite p x).mp ((omegaHaarCompletion_pair_self p x).trans he)

theorem ff_cofinal_data_injective (p : N) (b : TreeN) :
    Function.Injective (ffCofinalData p b) := by
  intro x y he
  apply (omegaHaarCompletion_difference_zero_iff p x y).mp
  apply ff_cofinal_no_common_blind p b
  intro n
  have hn := congrFun he n
  change Q p (ffCofinalCut b n) x = Q p (ffCofinalCut b n) y at hn
  change Q p (ffCofinalCut b n) (D p x y) = Z p
  rw [ff_cofinal_residual_difference,hn]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

def ffCofinalBankMode (p : N) (b m : TreeN) : H p :=
  let u : N := .spine (TreeZ.ofN m)
  let c : Child (r248Arity b) := Child.first (TreeN.zero_lt_succ _)
  J u p (r249Eval u b [] c)

theorem ff_cofinal_bank_unit (p : N) (b m : TreeN) :
    E p (ffCofinalBankMode p b m) = 𝟙 := by
  unfold ffCofinalBankMode
  rw [omegaHaarCompletion_energy_rebase,← omegaHaarCompletion_pair_self]
  exact r249_eval_unit _ _ _ _

theorem ff_cofinal_bank_fixed_here (p : N) (b m : TreeN) :
    P p (ffCofinalCut b m) (ffCofinalBankMode p b m) = ffCofinalBankMode p b m := by
  unfold ffCofinalBankMode
  rw [← omegaHaarCompletion_reminimize_rebase]
  exact congrArg (J _ p) (r249_eval_fixed _ _ _ _)

theorem ff_cofinal_bank_killed_next (p : N) (b m : TreeN) :
    P p (ffCofinalCut b (TreeN.succ m)) (ffCofinalBankMode p b m) = Z p := by
  let u : N := .spine (TreeZ.ofN m)
  let c : Child (r248Arity b) := Child.first (TreeN.zero_lt_succ _)
  let x := r249Eval u b [] c
  have hproj := (p3net_node_core_iff u u b x).mp
    (p3net_root_detail_common u b _ (r249_amp_balanced b c))
  have hz : P u (ffCofinalCut b (TreeN.succ m)) x = Z u := by
    have hcut : ffCofinalCut b (TreeN.succ m) =
        ⟨omegaStep TreeN.zero u c.idx,b⟩ := by
      unfold ffCofinalCut
      change OmegaHaarAnchorIndex.mk (.spine (TreeZ.ofN (TreeN.succ m))) b =
        OmegaHaarAnchorIndex.mk (.spine (TreeZ.ofN m + TreeZ.oneZ)) b
      rw [← TreeN.add_one,TreeZ.ofN_add,TreeZ.ofN_one]
      rfl
    rw [hcut]
    exact hproj.2 c
  change P p (ffCofinalCut b (TreeN.succ m)) (J u p x) = Z p
  rw [← omegaHaarCompletion_reminimize_rebase,hz]
  apply (omegaHaarCompletion_pair_definite p _).mp
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_energy_rebase,
    ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]

theorem ff_cofinal_bank_prefix_blind (p : N) (b m n : TreeN) (h : TreeN.PathLE n m) :
    ffCofinalData p b (ffCofinalBankMode p b m) n = Z p := by
  apply (ff_cofinal_residual_zero p _ _).mpr
  have he := omegaHaarCompletion_reminimize_nested_up p _ _ (ff_cofinal_cut_decreasing b n m h)
    (ffCofinalBankMode p b m)
  rwa [ff_cofinal_bank_fixed_here] at he

theorem ff_cofinal_bank_tail_full (p : N) (b m n : TreeN) (h : TreeN.PathLT m n) :
    ffCofinalData p b (ffCofinalBankMode p b m) n = ffCofinalBankMode p b m := by
  have he := omegaHaarCompletion_reminimize_nested_down p _ _
    (ff_cofinal_cut_decreasing b (TreeN.succ m) n (TreeN.succ_le_of_lt h))
    (ffCofinalBankMode p b m)
  rw [ff_cofinal_bank_killed_next,omegaHaarCompletion_reminimize_zero] at he
  change D p (ffCofinalBankMode p b m) (P p (ffCofinalCut b n) (ffCofinalBankMode p b m)) =
    ffCofinalBankMode p b m
  rw [← he]
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_cofinal_bank_exact_profile (p : N) (b m n : TreeN) :
    (TreeN.PathLE n m ∧ E p (ffCofinalData p b (ffCofinalBankMode p b m) n) = 𝟘) ∨
    (TreeN.PathLT m n ∧ E p (ffCofinalData p b (ffCofinalBankMode p b m) n) = 𝟙) := by
  rcases TreeN.le_or_lt n m with h | h
  · refine Or.inl ⟨h,?_⟩
    rw [ff_cofinal_bank_prefix_blind p b m n h,
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
  · exact Or.inr ⟨h,(congrArg (E p) (ff_cofinal_bank_tail_full p b m n h)).trans
      (ff_cofinal_bank_unit p b m)⟩

theorem ff_cofinal_bank_orthogonal (p : N) (b m n : TreeN) (h : TreeN.PathLT m n) :
    B p (ffCofinalBankMode p b m) (ffCofinalBankMode p b n) = 𝟘 := by
  let x := ffCofinalBankMode p b m
  let y := ffCofinalBankMode p b n
  let a := ffCofinalCut b n
  have hx : P p a x = Z p := by
    have he := omegaHaarCompletion_reminimize_nested_down p _ _
      (ff_cofinal_cut_decreasing b (TreeN.succ m) n (TreeN.succ_le_of_lt h)) x
    rw [ff_cofinal_bank_killed_next,omegaHaarCompletion_reminimize_zero] at he
    exact he.symm
  have hy : P p a y = y := ff_cofinal_bank_fixed_here p b n
  change B p x y = 𝟘
  calc
    B p x y = B p x (P p a y) := congrArg (B p x) hy.symm
    _ = B p (P p a x) y := (omegaHaarCompletion_reminimize_selfAdjoint p a x y).symm
    _ = 𝟘 := by rw [hx,omegaHaarCompletion_pair_zero_left]

theorem ff_cofinal_no_uniform_finite_prefix (p : N) (b m : TreeN) :
    ∃ x y : H p, E p x = 𝟙 ∧ E p y = 𝟙 ∧ B p x y = 𝟘 ∧
      (∀ n, TreeN.PathLE n m → ffCofinalData p b x n = ffCofinalData p b y n) ∧
      E p (ffCofinalData p b x (TreeN.succ m)) = 𝟙 ∧
      E p (ffCofinalData p b y (TreeN.succ m)) = 𝟘 := by
  refine ⟨ffCofinalBankMode p b m,ffCofinalBankMode p b (TreeN.succ m),
    ff_cofinal_bank_unit p b m,ff_cofinal_bank_unit p b _,
    ff_cofinal_bank_orthogonal p b m _ (TreeN.lt_succ_self m),?_,?_,?_⟩
  · intro n hn
    rw [ff_cofinal_bank_prefix_blind p b m n hn,
      ff_cofinal_bank_prefix_blind p b (TreeN.succ m) n (TreeN.le_trans hn (TreeN.le_succ m))]
  · rw [ff_cofinal_bank_tail_full p b m _ (TreeN.lt_succ_self m),ff_cofinal_bank_unit]
  · rw [ff_cofinal_bank_prefix_blind p b _ _ (TreeN.le_refl _),
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffCofinalCut
#print axioms LocalStar.Rootless.ffCofinalData
#print axioms LocalStar.Rootless.ff_cofinal_cut_decreasing
#print axioms LocalStar.Rootless.ff_cofinal_visible_modulus
#print axioms LocalStar.Rootless.ff_cofinal_no_common_blind
#print axioms LocalStar.Rootless.ff_cofinal_data_injective
#print axioms LocalStar.Rootless.ffCofinalBankMode
#print axioms LocalStar.Rootless.ff_cofinal_bank_unit
#print axioms LocalStar.Rootless.ff_cofinal_bank_fixed_here
#print axioms LocalStar.Rootless.ff_cofinal_bank_killed_next
#print axioms LocalStar.Rootless.ff_cofinal_bank_prefix_blind
#print axioms LocalStar.Rootless.ff_cofinal_bank_tail_full
#print axioms LocalStar.Rootless.ff_cofinal_bank_exact_profile
#print axioms LocalStar.Rootless.ff_cofinal_bank_orthogonal
#print axioms LocalStar.Rootless.ff_cofinal_no_uniform_finite_prefix
