import Phase3_0206.GenesisDRPResidualCoupling
import TreeAnalysis.CompletenessStrength
-- CL-13 (claim d782e3f524ef4924abfc572d996f73e7): accepted candidate GenesisDRPRealCountBridge.lean, body verbatim.

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "Q" => QStar
local notation "R" => TreeR QStar
local notation "qR" => (TreeR.ofQ : Q → R)
local notation "cn" => (natCast : TreeN → Q)

def ffDRPRealInputSum : List R → R
  | [] => 𝟘
  | x :: xs => x + ffDRPRealInputSum xs

inductive FFDRPRealApprox : List R → List Q → Q → Prop where
  | nil : FFDRPRealApprox [] [] 𝟘
  | cons {x q e xs qs f} :
      𝟘 ≤ q → TreeR.RClose x (qR q) e → FFDRPRealApprox xs qs f →
      FFDRPRealApprox (x :: xs) (q :: qs) (e + f)

theorem ff_drp_real_approx_nonneg {xs qs e} (h : FFDRPRealApprox xs qs e) :
    ∀ q ∈ qs, 𝟘 ≤ q := by
    induction h with
    | nil =>
        intro q hq
        exact False.elim (List.not_mem_nil hq)
    | cons hq _ _ ih =>
        intro a ha
        rcases List.mem_cons.mp ha with he | ht
        · exact he ▸ hq
        · exact ih _ ht

theorem ff_drp_real_approx_sum {xs qs e} (h : FFDRPRealApprox xs qs e) :
    TreeR.RClose (ffDRPRealInputSum xs) (qR (ffDRPCountInputSum qs)) e := by
    induction h with
    | nil =>
        apply TreeR.rclose_self
        exact TOField.le_refl _
    | @cons x q e xs qs f _ hx _ ih =>
        change TreeR.RClose (x + ffDRPRealInputSum xs) (qR (q + ffDRPCountInputSum qs)) (e + f)
        unfold TreeR.RClose
        rw [TreeR.ofQ_add, TreeR.ofQ_add (p := e)]
        constructor
        · rw [← add_add_add_comm]
          exact TreeR.add_le_add hx.1 ih.1
        · rw [← add_add_add_comm]
          exact TreeR.add_le_add hx.2 ih.2

def ffDRPRealDyadicBudget (k : TreeN) : List R → Q
  | [] => 𝟘
  | _ :: xs => eps k + ffDRPRealDyadicBudget k xs

theorem ff_drp_real_approx_at (xs : List R) (k : TreeN)
    (hx : ∀ x ∈ xs, 𝟘 ≤ x) :
    ∃ qs, FFDRPRealApprox xs qs (ffDRPRealDyadicBudget k xs) := by
    induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons x xs ih =>
        obtain ⟨qs, hqs⟩ := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        obtain ⟨q, hq⟩ := TreeR.exists_rat_close x k
        by_cases hp : (𝟘 : Q) ≤ q
        · exact ⟨q :: qs, .cons hp hq hqs⟩
        · have hz' : (𝟘 : R) ≤ x := hx x List.mem_cons_self
          have he : (𝟘 : R) ≤ qR (eps k) := by
            rw [← TreeR.ofQ_zero]
            exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (eps_pos k))
          have hqn : qR q ≤ qR 𝟘 := TreeR.ofQ_le_ofQ
            (TOField.le_of_not_lt (fun hn => hp (TOField.le_of_lt hn)))
          refine ⟨𝟘 :: qs, .cons (TOField.le_refl _) ⟨?_, ?_⟩ hqs⟩
          · exact TreeR.le_trans hq.1 (TreeR.add_le_add_right _ hqn)
          · rw [TreeR.ofQ_zero]
            have hh := TreeR.add_le_add hz' he
            rwa [zero_add] at hh

theorem ff_drp_real_count_error {xs qs e} (h : FFDRPRealApprox xs qs e)
    (r : Q) (hr : 𝟘 ≤ r) (hr₁ : r < 𝟙) :
    let n := (ffDRPCountTrain r qs).1
    ffDRPRealInputSum xs < qR (cn n) + qR (𝟙 + e) ∧
      qR (cn n) < ffDRPRealInputSum xs + qR (𝟙 + e) := by
    dsimp only
    obtain ⟨hb, h₀, h₁⟩ := ff_drp_count_train_balance qs r hr hr₁ (ff_drp_real_approx_nonneg h)
    let n := (ffDRPCountTrain r qs).1
    let u := (ffDRPCountTrain r qs).2
    change cn n + u = r + ffDRPCountInputSum qs at hb
    have hl : ffDRPCountInputSum qs < cn n + 𝟙 := by
        have hh := TOField.add_le_add_right (ffDRPCountInputSum qs) hr
        rw [zero_add, ← hb] at hh
        exact TOField.lt_of_le_of_lt hh (TOField.add_lt_add_left _ h₁)
    have hu : cn n < ffDRPCountInputSum qs + 𝟙 := by
        have hh := TOField.add_le_add_left (cn n) h₀
        rw [add_zero, hb] at hh
        have hh' := TOField.add_lt_add_right (ffDRPCountInputSum qs) hr₁
        rw [add_comm (𝟙 : Q)] at hh'
        exact TOField.lt_of_le_of_lt hh hh'
    have hc := ff_drp_real_approx_sum h
    constructor
    · rw [TreeR.ofQ_add, ← add_assoc, ← TreeR.ofQ_add]
      exact TreeR.lt_of_le_of_lt hc.1 (TreeR.add_lt_add_right _ (TreeR.ofQ_lt_ofQ hl))
    · rw [TreeR.ofQ_add, add_comm (qR (𝟙 : Q)), ← add_assoc]
      exact TreeR.lt_of_lt_of_le (by rw [← TreeR.ofQ_add]; exact TreeR.ofQ_lt_ofQ hu)
        (TreeR.add_le_add_right _ hc.2)

private theorem drp_real_cancel_le {a b c : R} (h : a + c ≤ b + c) : a ≤ b := by
    have hh := TreeR.add_le_add_right (-c) h
    rwa [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at hh

theorem ff_drp_real_count_safe_bin {xs qs e} (h : FFDRPRealApprox xs qs e)
    (r : Q) (hr : 𝟘 ≤ r) (hr₁ : r < 𝟙) (m : TreeN)
    (hl : qR (cn m) + qR e ≤ qR r + ffDRPRealInputSum xs)
    (hu : (qR r + ffDRPRealInputSum xs) + qR e < qR (cn m + 𝟙)) :
    (ffDRPCountTrain r qs).1 = m := by
    have hc := ff_drp_real_approx_sum h
    have hl' := TreeR.add_le_add_left (qR r) hc.1
    have hu' := TreeR.add_le_add_left (qR r) hc.2
    rw [← add_assoc, ← TreeR.ofQ_add] at hl'
    rw [← add_assoc, ← TreeR.ofQ_add] at hu'
    have hm₀ := TreeR.le_of_ofQ_le (drp_real_cancel_le (TreeR.le_trans hl hl'))
    have hm₁ := TreeR.lt_of_ofQ_lt (TreeR.lt_of_le_of_lt hu' hu)
    obtain ⟨hb, h₀, h₁⟩ := ff_drp_count_train_balance qs r hr hr₁ (ff_drp_real_approx_nonneg h)
    let v := (r + ffDRPCountInputSum qs) + -(cn m)
    have hv₀ : 𝟘 ≤ v := TOField.sub_nonneg_of_le hm₀
    have hv₁ : v < 𝟙 := by
        have hh := TOField.add_lt_add_right (-(cn m)) hm₁
        rw [add_comm (cn m) (𝟙 : Q), add_assoc (𝟙 : Q), add_neg_cancel, add_zero] at hh
        exact hh
    have hv : cn m + v = r + ffDRPCountInputSum qs := by
        dsimp only [v]
        rw [add_comm (r + ffDRPCountInputSum qs), ← add_assoc, add_neg_cancel, zero_add]
    exact (ff_drp_residue_rep_unique _ m _ v h₀ h₁ hv₀ hv₁ (hb.trans hv.symm)).1

theorem ff_drp_real_count_same_bin {xs qs ps e f}
    (hq : FFDRPRealApprox xs qs e) (hp : FFDRPRealApprox xs ps f)
    (r : Q) (hr : 𝟘 ≤ r) (hr₁ : r < 𝟙) (m : TreeN)
    (hlq : qR (cn m) + qR e ≤ qR r + ffDRPRealInputSum xs)
    (huq : (qR r + ffDRPRealInputSum xs) + qR e < qR (cn m + 𝟙))
    (hlp : qR (cn m) + qR f ≤ qR r + ffDRPRealInputSum xs)
    (hup : (qR r + ffDRPRealInputSum xs) + qR f < qR (cn m + 𝟙)) :
    (ffDRPCountTrain r qs).1 = (ffDRPCountTrain r ps).1 :=
    (ff_drp_real_count_safe_bin hq r hr hr₁ m hlq huq).trans
      (ff_drp_real_count_safe_bin hp r hr hr₁ m hlp hup).symm

theorem ff_drp_real_count_boundary (k : TreeN) :
    let q : Q := 𝟙 + -(eps k)
    TreeR.RClose (qR 𝟙) (qR q) (eps k) ∧
      TreeR.RClose (qR 𝟙) (qR 𝟙) (eps k) ∧
      ffDRPUnitCount q = (TreeN.zero, q) ∧ ffDRPUnitCount 𝟙 = (TreeN.one, 𝟘) := by
    dsimp only
    obtain ⟨ha, hb, hs⟩ := ff_drp_residue_threshold_dyadic k
    have he := TOField.le_of_lt (eps_pos (K := Q) k)
    refine ⟨⟨?_, ?_⟩, TreeR.rclose_self _ _ he, ha, hb⟩
    · rw [← TreeR.ofQ_add, hs]
      exact TreeR.le_refl _
    · rw [← TreeR.ofQ_add]
      have hn := TOField.neg_le_neg he
      rw [neg_zero] at hn
      exact TreeR.ofQ_le_ofQ (TOField.add_le_add_left _ (TOField.le_trans hn he))

private theorem drp_real_singleton (q : Q) :
    ffDRPCountTrain 𝟘 [q] = ffDRPUnitCount q := by
    change ((ffDRPUnitCount (𝟘 + q)).1 + TreeN.zero, (ffDRPUnitCount (𝟘 + q)).2) =
      ffDRPUnitCount q
    rw [zero_add, TreeN.add_zero]

theorem ff_drp_real_count_boundary_train (k : TreeN) :
    let q : Q := 𝟙 + -(eps k)
    FFDRPRealApprox [qR 𝟙] [q] (eps k) ∧
      FFDRPRealApprox [qR 𝟙] [𝟙] (eps k) ∧
      (ffDRPCountTrain (𝟘 : Q) [q]).1 = TreeN.zero ∧
      (ffDRPCountTrain (𝟘 : Q) [𝟙]).1 = TreeN.one := by
    dsimp only
    obtain ⟨hl, hh, hq, h1⟩ := ff_drp_real_count_boundary k
    have q0 := TOField.sub_nonneg_of_le (eps_le_one (K := Q) k)
    have one0 := TOField.le_of_lt (TOField.zero_lt_one (K := Q))
    have ha := FFDRPRealApprox.cons q0 hl FFDRPRealApprox.nil
    have hb := FFDRPRealApprox.cons one0 hh FFDRPRealApprox.nil
    rw [add_zero] at ha hb
    rw [drp_real_singleton, drp_real_singleton, hq, h1]
    exact ⟨ha, hb, rfl, rfl⟩

end LocalStar.Rootless
