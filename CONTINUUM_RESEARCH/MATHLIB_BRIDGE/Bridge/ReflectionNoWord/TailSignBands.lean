import Bridge.ReflectionNoWord.FrontierProduct
import Bridge.ReflectionNoWord.InvariantSpan
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Algebra.Group.Nat.Even
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/TailSignBands.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.TailSignBands.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation

noncomputable section

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "A" => OmegaHaarAnchorIndex
local notation "V" => RealCore

def wordFrontier (w : List A) : List A :=
    w.flatMap (fun a => frontierList a.root a.b (frontierDepth (commonHeight w) a))

theorem word_frontier_height (w : List A) (a : A) (ha : a ∈ wordFrontier w) :
        heightInt a.root = commonHeight w := by
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨π, hp, rfl⟩ := List.mem_map.mp h
    exact frontier_at_common_height w t ht π ((mem_wordsOfLen _ _).mp (Finset.mem_toList.mp hp))

def bandIndicator (a t : A) : Bool := by
    classical
    exact decide (t.root = a.root ∧ IndexPort.count a.b ≤ IndexPort.count t.b)

def bandProbe (p : N) (a : A) (n : ℕ) : V p :=
    cl104TailBandProbe p a.root (TreeN.succ a.b) (List.replicate n p3daBinaryChild)

theorem band_probes_orthonormal (p : N) (a : A) : Orthonormal ℝ (bandProbe p a) := by
    refine orthonormal_iff_ite.mpr (fun n m => ?_)
    by_cases h : n = m
    · subst m
      rw [ite_eq_left rfl]
      change realValue (omegaHaarCompletion_pair p _ _) = 1
      rw [show omegaHaarCompletion_pair p (bandProbe p a n) (bandProbe p a n) = CSR.one from
          cl104_tail_band_probe_gram _ _ _ _, real_one]
    · have hw : (List.replicate n p3daBinaryChild) ≠ List.replicate m p3daBinaryChild := by
          intro he
          apply h
          simpa only [List.length_replicate] using congrArg List.length he
      rw [ite_eq_right h]
      change realValue (omegaHaarCompletion_pair p _ _) = 0
      rw [show omegaHaarCompletion_pair p (bandProbe p a n) (bandProbe p a m) = CSR.zero from
          cl104_tail_band_probe_orthogonal _ _ _ _ _ hw, real_zero]

private def lastBandChild (b : TreeN) : Child (r248Arity b) :=
    ⟨TreeN.succ b,TreeN.lt_succ_self _⟩

private theorem index_le_of_count_le {b d : TreeN} (h : IndexPort.count b ≤ IndexPort.count d) :
        TreeN.PathLE b d := by
    rcases TreeN.le_or_lt b d with hbd | hdb
    · exact hbd
    · exact (Nat.not_lt_of_ge h ((IndexPort.count_lt _ _).mp hdb)).elim

private theorem band_probe_fixed_at_threshold (p : N) (a : A) (n : ℕ) :
        actualCut p a (bandProbe p a n) = bandProbe p a n := by
    let j := lastBandChild a.b
    let u : A := ⟨omegaStep o a.root j.idx,o⟩
    have hu : OmegaHaarAnchorLE u a :=
        ⟨TreeN.zero_le _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[j], rfl⟩⟩
    have hp : actualCut p u (bandProbe p a n) = bandProbe p a n := by
        change omegaHaarCompletion_reminimize p u
            (omegaHaarCompletion_rebase u.root p (p3daBinaryMode u.root _)) = _
        rw [← omegaHaarCompletion_reminimize_rebase, p3da_binary_mode_fixed]
        rfl
    calc
        actualCut p a (bandProbe p a n) = actualCut p a (actualCut p u (bandProbe p a n)) :=
            congrArg (actualCut p a) hp.symm
        _ = actualCut p u (bandProbe p a n) := actual_cut_on_nested p _ _ hu _
        _ = bandProbe p a n := hp

theorem band_probe_cut (p : N) (a t : A) (hh : heightInt t.root = heightInt a.root) (n : ℕ) :
        actualCut p t (bandProbe p a n) =
            if bandIndicator a t then bandProbe p a n else 0 := by
    classical
    by_cases hr : t.root = a.root
    · by_cases hb : IndexPort.count a.b ≤ IndexPort.count t.b
      · have hb' : bandIndicator a t = true := by simp [bandIndicator, hr, hb]
        rw [hb', ite_eq_left rfl]
        have hl : OmegaHaarAnchorLE a t :=
            ⟨index_le_of_count_le hb, hr ▸ OmegaSelectedWordReach.origin⟩
        calc
            actualCut p t (bandProbe p a n) = actualCut p t (actualCut p a (bandProbe p a n)) :=
                congrArg (actualCut p t) (band_probe_fixed_at_threshold p a n).symm
            _ = actualCut p a (bandProbe p a n) := actual_cut_on_nested p _ _ hl _
            _ = bandProbe p a n := band_probe_fixed_at_threshold p a n
      · have hb' : bandIndicator a t = false := by simp [bandIndicator, hr, hb]
        rw [hb', ite_eq_right Bool.false_ne_true]
        have hp : TreeN.PathLE (r248Arity t.b) (lastBandChild a.b).idx := by
            apply index_le_of_count_le
            change IndexPort.count t.b + 2 ≤ IndexPort.count a.b + 1
            omega
        have h := (cl104_tail_band_probe_actions p a.root t.b a.b (lastBandChild a.b) hp
            (List.replicate n p3daBinaryChild)).2
        have he : t = ⟨a.root,t.b⟩ := by
            cases t
            cases hr
            rfl
        rw [he]
        exact h
    · have hb : bandIndicator a t = false := by simp [bandIndicator, hr]
      rw [hb, ite_eq_right Bool.false_ne_true]
      have hheight : omegaHeight o t.root = omegaHeight o a.root := by
          apply integer_injective
          rw [height_value_eq, height_value_eq, hh]
      rw [← band_probe_fixed_at_threshold p a n]
      exact actual_cut_off_disjoint p t a (cl104_equal_height_tail_disjoint t a hheight hr) _

theorem band_probe_letter (p : N) (a t : A) (hh : heightInt t.root = heightInt a.root) (n : ℕ) :
        normalSign p t (bandProbe p a n) =
            if bandIndicator a t then -bandProbe p a n else bandProbe p a n := by
    have he := band_probe_cut p a t hh n
    unfold normalSign
    rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, he]
    cases hi : bandIndicator a t with
    | false => simp
    | true => simp only [ite_true]; module

theorem band_probe_product (p : N) (a : A) (l : List A)
        (hh : ∀ t ∈ l, heightInt t.root = heightInt a.root) (n : ℕ) :
        ((l.map (normalSign p)).prod) (bandProbe p a n) =
            (-1 : ℝ) ^ l.countP (bandIndicator a) • bandProbe p a n := by
    induction l with
    | nil => simp
    | cons t l ih =>
        rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
            ih (fun z hz => hh z (List.mem_cons_of_mem _ hz)), map_smul,
            band_probe_letter p a t (hh t List.mem_cons_self), List.countP_cons]
        cases hi : bandIndicator a t with
        | false => simp
        | true =>
            simp only [ite_true, pow_succ, mul_neg, mul_one, smul_neg, neg_smul]

theorem band_count_even_of_fixed_complement (p : N) (a : A) (l : List A)
        (hh : ∀ t ∈ l, heightInt t.root = heightInt a.root)
        (K : Submodule ℝ (V p)) [FiniteDimensional ℝ K]
        (hK : ∀ x ∈ K, ((l.map (normalSign p)).prod) x ∈ K)
        (hf : ∀ x ∈ Kᗮ, ((l.map (normalSign p)).prod) x = x) :
        Even (l.countP (bandIndicator a)) := by
    by_contra hn
    have ho : Odd (l.countP (bandIndicator a)) := by
        rw [Nat.odd_iff]
        rw [Nat.even_iff] at hn
        omega
    let T := (l.map (normalSign p)).prod
    let B := Submodule.span ℝ (Set.range (bandProbe p a))
    have hB : B ≤ LinearMap.ker (T + LinearMap.id) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨n,rfl⟩
        change bandProbe p a n ∈ LinearMap.ker (T + LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
        change ((l.map (normalSign p)).prod) (bandProbe p a n) + bandProbe p a n = 0
        rw [band_probe_product p a l hh n, ho.neg_pow, one_pow, neg_one_smul, neg_add_cancel]
    let : FiniteDimensional ℝ B := finite_space_contains_negative_band K B T hK hf (by
        intro x hx
        have ht := hB hx
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at ht
        exact eq_neg_of_add_eq_zero_left ht)
    let f : ℕ → B := fun n => ⟨bandProbe p a n, Submodule.subset_span (Set.mem_range_self n)⟩
    have ho' : Orthonormal ℝ f := by
        apply orthonormal_iff_ite.mpr
        intro n m
        exact (orthonormal_iff_ite.mp (band_probes_orthonormal p a)) n m
    exact Module.Finite.not_linearIndependent_of_infinite f ho'.linearIndependent

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.word_frontier_height
#print axioms CNNAComparison.C104Rank.band_probes_orthonormal
#print axioms CNNAComparison.C104Rank.band_probe_cut
#print axioms CNNAComparison.C104Rank.band_probe_product
#print axioms CNNAComparison.C104Rank.band_count_even_of_fixed_complement
