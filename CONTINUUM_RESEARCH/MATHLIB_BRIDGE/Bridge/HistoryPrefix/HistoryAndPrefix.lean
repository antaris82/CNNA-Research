import Phase3_0182.GenesisPrimitiveHistoryCapacity
import Phase3_0182.GenesisCofinalComplements
import Phase3_0181.GenesisComplementReconstruction
import Phase3_0154.ExteriorPackets
import Bridge.RealEvaluation
import Rootless_Global.G557HaarCompletionModuleLaws
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
-- CL-47 (claim e7605e57fc8e4f92bde98e7c3f9389d9): accepted candidate HistoryAndPrefix.lean, body verbatim; integrated as comparison module Bridge.HistoryPrefix.HistoryAndPrefix.
-- No import line was renamed; all other lines are unchanged.


open scoped InnerProductSpace

namespace CNNAComparison.CL47

open LocalStar LocalStar.Rootless

noncomputable section

abbrev RealCore (o : OmegaNode TreeN.zero) := OmegaHaarNamedEnergyCompletion o

variable (o : OmegaNode TreeN.zero)

scoped instance instCoreZero : Zero (RealCore o) := ⟨omegaHaarCompletion_zero o⟩
scoped instance instCoreAdd : Add (RealCore o) := ⟨omegaHaarCompletion_add o⟩
scoped instance instCoreNeg : Neg (RealCore o) := ⟨omegaHaarCompletion_neg o⟩

scoped instance instCoreAddCommGroup : AddCommGroup (RealCore o) where
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := omegaHaarCompletion_add_assoc o
    add_comm := omegaHaarCompletion_add_comm o
    zero_add := omegaHaarCompletion_zero_add o
    add_zero := omegaHaarCompletion_add_zero o
    neg_add_cancel a := (omegaHaarCompletion_add_comm o _ _).trans (omegaHaarCompletion_add_neg_cancel o a)

scoped instance instCoreRealSMul : SMul ℝ (RealCore o) := ⟨fun r a => omegaHaarCompletion_scale o (realInput r) a⟩

private theorem input_one : realInput 1 = (CSR.one : TreeRStar) :=
    real_injective ((realInput_spec 1).trans real_one.symm)

private theorem input_zero : realInput 0 = (CSR.zero : TreeRStar) :=
    real_injective ((realInput_spec 0).trans real_zero.symm)

private theorem input_add (r s : ℝ) : realInput (r+s) = realInput r + realInput s := by
    apply real_injective
    rw [real_add,realInput_spec,realInput_spec,realInput_spec]

private theorem input_mul (r s : ℝ) : realInput (r*s) = realInput r * realInput s := by
    apply real_injective
    rw [real_mul,realInput_spec,realInput_spec,realInput_spec]

scoped instance instCoreRealModule : Module ℝ (RealCore o) where
    one_smul a := by
        change omegaHaarCompletion_scale o (realInput 1) a = a
        rw [input_one,omegaHaarCompletion_scale_one]
    zero_smul a := by
        change omegaHaarCompletion_scale o (realInput 0) a = omegaHaarCompletion_zero o
        rw [input_zero,omegaHaarCompletion_scale_zero]
    smul_zero r := omegaHaarCompletion_scale_zeroVector o (realInput r)
    add_smul r s a := by
        change omegaHaarCompletion_scale o (realInput (r+s)) a = _
        rw [input_add,omegaHaarCompletion_scale_add_scalar]
        rfl
    mul_smul r s a := by
        change omegaHaarCompletion_scale o (realInput (r*s)) a = _
        rw [input_mul]
        exact (omegaHaarCompletion_scale_mul o a _ _).symm
    smul_add r a b := omegaHaarCompletion_scale_add o a b (realInput r)

@[instance_reducible]
def realPairCore : InnerProductSpace.Core ℝ (RealCore o) where
    inner a b := realValue (omegaHaarCompletion_pair o a b)
    conj_inner_symm a b := congrArg realValue (omegaHaarCompletion_pair_comm o b a)
    re_inner_nonneg a := by
        have h := (real_le _ _).mp (omegaHaarCompletion_pair_nonneg o a)
        rwa [real_zero] at h
    add_left a b c := by
        change realValue (omegaHaarCompletion_pair o (omegaHaarCompletion_add o a b) c) = _
        rw [omegaHaarCompletion_pair_add_left,real_add]
    smul_left a b r := by
        change realValue (omegaHaarCompletion_pair o (omegaHaarCompletion_scale o (realInput r) a) b) = _
        rw [omegaHaarCompletion_pair_scale_left,real_mul,realInput_spec]
        rfl
    definite a h := (omegaHaarCompletion_pair_definite o a).1 (real_injective (h.trans real_zero.symm))

scoped instance instCoreNorm : NormedAddCommGroup (RealCore o) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (RealCore o) _ _ _ (realPairCore o)

scoped instance instCoreInner : InnerProductSpace ℝ (RealCore o) := InnerProductSpace.ofCore (realPairCore o).toCore

end

open scoped CNNAComparison.CL47
open LocalStar LocalStar.Rootless

noncomputable section

local notation "Node" => OmegaNode TreeN.zero
local notation "Cut" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair

private def cutLinear (p : Node) (q : Cut) : RealCore p →ₗ[ℝ] RealCore p where
    toFun := P p q
    map_add' := omegaHaarCompletion_reminimize_add p q
    map_smul' t x := omegaHaarCompletion_reminimize_scale p q x (realInput t)

private def reflectLinear (p : Node) (q : Cut) : RealCore p →ₗ[ℝ] RealCore p where
    toFun := R p q
    map_add' := ff_reflection_add p q
    map_smul' t x := ff_reflection_scale p q (realInput t) x

private def historyAt (p : Node) (q : Cut) : List Cut → ℕ → RealCore p →ₗ[ℝ] RealCore p
    | _, 0 => cutLinear p q
    | [], _+1 => 0
    | a :: w, n+1 => (historyAt p q w n).comp (reflectLinear p a)

def historyLinear (p : Node) (q : Cut) (w : List Cut) : RealCore p →ₗ[ℝ] (ℕ → RealCore p) :=
    LinearMap.pi (historyAt p q w)

theorem history_eval (p : Node) (q : Cut) (w : List Cut) (x : RealCore p) (n : ℕ) :
    historyLinear p q w x n = (ffPrimitiveHistory p q w x).getD n 0 := by
    induction w generalizing x n with
    | nil => cases n <;> rfl
    | cons a w ih =>
        cases n with
        | zero => rfl
        | succ n => exact ih (R p a x) n

private def probe (p : Node) (v : RealCore p) : RealCore p →ₗ[ℝ] ℝ where
    toFun x := realValue (B p x v)
    map_add' x y := by
        change realValue (B p (omegaHaarCompletion_add p x y) v) = _
        rw [omegaHaarCompletion_pair_add_left,real_add]
    map_smul' t x := by
        change realValue (B p (omegaHaarCompletion_scale p (realInput t) x) v) = t * _
        rw [omegaHaarCompletion_pair_scale_left,real_mul,realInput_spec]

private def probeLinear (p : Node) (vs : List (RealCore p)) : RealCore p →ₗ[ℝ] (Fin vs.length → ℝ) :=
    LinearMap.pi (fun i => probe p vs[i])

private theorem probe_eq (p : Node) (vs : List (RealCore p)) (x y : RealCore p)
    (h : probeLinear p vs x = probeLinear p vs y) :
    ffPrimitiveProbeData p vs x = ffPrimitiveProbeData p vs y := by
    apply List.ext_getElem
    · simp only [ffPrimitiveProbeData,List.length_map]
    · intro n hn hm
      have hi : n < vs.length := by simpa only [ffPrimitiveProbeData,List.length_map] using hn
      have h' := congrFun h (⟨n,hi⟩ : Fin vs.length)
      change realValue (B p x vs[n]) = realValue (B p y vs[n]) at h'
      simpa only [ffPrimitiveProbeData,List.getElem_map] using real_injective h'

private theorem count_length (l : List (RealCore p)) : count (LocalStar.countL l) = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
        change count (LocalStar.countL l) + 1 = l.length + 1
        rw [ih]

theorem history_rank_bound (p : Node) (q : Cut) (marks : List (Cut × Bool))
    (ok : p3psCrossingMarks q marks) (D : Submodule ℝ (RealCore p)) [Module.Finite ℝ D]
    (hd : ∀ x : D, P p q x = 0) :
    Module.finrank ℝ (LinearMap.range ((historyLinear p q (marks.map Prod.fst)).comp D.subtype)) ≤
        count (p3psMarkedCount marks) := by
    obtain ⟨vs,hv,hfac⟩ := ff_primitive_history_scalar_factor p q marks ok
    let f := (probeLinear p vs).comp D.subtype
    let g := (historyLinear p q (marks.map Prod.fst)).comp D.subtype
    have hk : LinearMap.ker f ≤ LinearMap.ker g := by
        intro x hx
        have hfx : f x = f 0 := (LinearMap.mem_ker.mp hx).trans (f.map_zero.symm)
        have hs := hfac (x : RealCore p) ((0 : D) : RealCore p) ((hd x).trans (hd 0).symm)
            (probe_eq p vs _ _ hfx)
        apply LinearMap.mem_ker.mpr
        rw [← g.map_zero]
        funext n
        change historyLinear p q _ (x : RealCore p) n = historyLinear p q _ ((0 : D) : RealCore p) n
        rw [history_eval,history_eval,hs]
    have hdim := Submodule.finrank_mono hk
    have hf := LinearMap.finrank_range_add_finrank_ker f
    have hg := LinearMap.finrank_range_add_finrank_ker g
    have hfv : Module.finrank ℝ (LinearMap.range f) ≤ vs.length := by
        calc
            _ ≤ Module.finrank ℝ (Fin vs.length → ℝ) := Submodule.finrank_le _
            _ = _ := Module.finrank_fin_fun ℝ
    have hb := (count_le ..).mp hv
    rw [count_length] at hb
    change Module.finrank ℝ (LinearMap.range g) ≤ _
    omega

private theorem history_length (p : Node) (q : Cut) (w : List Cut) (x : RealCore p) :
    (ffPrimitiveHistory p q w x).length = w.length + 1 := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
        change (ffPrimitiveHistory p q w (R p a x)).length + 1 = w.length + 1 + 1
        rw [ih]

theorem history_injective_requires_crossings (p : Node) (q : Cut) (marks : List (Cut × Bool))
    (ok : p3psCrossingMarks q marks) (D : Submodule ℝ (RealCore p)) [Module.Finite ℝ D]
    (hd : ∀ x : D, P p q x = 0)
    (hi : Function.Injective (fun x : D => ffPrimitiveHistory p q (marks.map Prod.fst) x)) :
    Module.finrank ℝ D ≤ count (p3psMarkedCount marks) := by
    let g := (historyLinear p q (marks.map Prod.fst)).comp D.subtype
    have hg : Function.Injective g := by
        intro x y he
        apply hi
        apply List.ext_getElem
        · rw [history_length,history_length]
        intro n hn hm
        have hh := congrFun he n
        change historyLinear p q _ (x : RealCore p) n =
            historyLinear p q _ (y : RealCore p) n at hh
        rw [history_eval,history_eval] at hh
        exact (List.getElem_eq_getD (h := hn) (0 : RealCore p)).trans
            (hh.trans (List.getElem_eq_getD (h := hm) (0 : RealCore p)).symm)
    rw [← LinearMap.finrank_range_of_inj hg]
    exact history_rank_bound p q marks ok D hd

theorem mark_count (marks : List (Cut × Bool)) :
    count (p3psMarkedCount marks) = (marks.filter Prod.snd).length := by
    induction marks with
    | nil => rfl
    | cons ab w ih =>
        rcases ab with ⟨a,flag⟩
        have hz : count TreeN.zero = 0 := rfl
        have h1 : count TreeN.one = 1 := rfl
        cases flag with
        | false =>
            simp only [p3psMarkedCount,List.filter_cons,count_add,ih,Bool.false_eq_true,
                ↓reduceIte,hz,Nat.zero_add]
        | true =>
            simp only [p3psMarkedCount,List.filter_cons,count_add,ih,↓reduceIte,
                h1,List.length_cons,Nat.add_comm]

theorem actual_word_history_bound (p : Node) (q : Cut) (w : List Cut) :
    ∃ marks : List (Cut × Bool),
        marks.map Prod.fst = w ∧
        (∀ a, (a,true) ∈ marks ↔ a ∈ w ∧ (R251Cross q a ∨ R251Cross a q)) ∧
        ∀ (D : Submodule ℝ (RealCore p)) [Module.Finite ℝ D],
            (∀ x : D, P p q x = 0) →
            Module.finrank ℝ (LinearMap.range ((historyLinear p q w).comp D.subtype)) ≤
                (marks.filter Prod.snd).length := by
    obtain ⟨marks,hm,ho,ht⟩ := ff_primitive_actual_marks p q w
    refine ⟨marks,hm,?_,?_⟩
    · intro a
      constructor
      · intro h
        rw [← hm]
        exact ⟨List.mem_map.mpr ⟨(a,true),h,rfl⟩,ht a h⟩
      · intro ⟨ha,hc⟩
        rw [← hm] at ha
        obtain ⟨⟨b,flag⟩,hb,he⟩ := List.mem_map.mp ha
        change b = a at he
        subst b
        cases flag with
        | true => exact hb
        | false =>
            obtain ⟨hl,hr⟩ := ho a hb
            exact False.elim (hc.elim hl hr)
    · intro D inst hd
      rw [← hm,← mark_count]
      exact history_rank_bound p q marks ho D hd

def prefixRead (p : Node) (b m : TreeN) (x : RealCore p) :
    {n : TreeN // TreeN.PathLE n m} → RealCore p :=
    fun n => ffCofinalData p b x n.1

theorem core_norm_sq (p : Node) (x : RealCore p) :
    ‖x‖ ^ 2 = realValue (omegaHaarCompletion_energy p x) := by
    rw [← omegaHaarCompletion_pair_self]
    exact (real_inner_self_eq_norm_sq x).symm

theorem prefix_bank_antipodes (p : Node) (b m : TreeN) :
    ∃ x : RealCore p, ‖x‖ = 1 ∧ prefixRead p b m x = prefixRead p b m (-x) := by
    let x := ffCofinalBankMode p b m
    refine ⟨x, ?_, ?_⟩
    · have h := core_norm_sq p x
      rw [ff_cofinal_bank_unit,real_one] at h
      nlinarith only [h,norm_nonneg x]
    · funext n
      have hp := ff_cofinal_bank_prefix_blind p b m n.1 n.2
      have hfix := (ff_reconstruct_residual_zero_iff p _ _).mp hp
      have hn : P p (ffCofinalCut b n.1) (- (x : RealCore p)) = -(x : RealCore p) := by
          change cutLinear p (ffCofinalCut b n.1) (- (x : RealCore p)) = _
          rw [map_neg]
          exact congrArg Neg.neg hfix
      exact hp.trans ((ff_reconstruct_residual_zero_iff p _ _).mpr hn).symm

def PrefixGuarantee (p : Node) (b m : TreeN) (r : ℝ) : Prop :=
    ∃ decode : ({n : TreeN // TreeN.PathLE n m} → RealCore p) → RealCore p,
        ∀ x, ‖x‖ ≤ 1 → ‖x - decode (prefixRead p b m x)‖ ≤ r

theorem prefix_every_decoder_has_unit_error (p : Node) (b m : TreeN)
    (decode : ({n : TreeN // TreeN.PathLE n m} → RealCore p) → RealCore p) :
    ∃ x, ‖x‖ = 1 ∧ 1 ≤ ‖x - decode (prefixRead p b m x)‖ := by
    obtain ⟨x,hx,he⟩ := prefix_bank_antipodes p b m
    by_cases h : 1 ≤ ‖x - decode (prefixRead p b m x)‖
    · exact ⟨x,hx,h⟩
    · have hn : ‖-(x : RealCore p)‖ = 1 := (norm_neg x).trans hx
      refine ⟨-x,hn,?_⟩
      rw [← he]
      let z := decode (prefixRead p b m x)
      have ht := dist_triangle x z (-x)
      simp only [dist_eq_norm] at ht
      rw [norm_sub_rev z (-x),sub_neg_eq_add,← two_smul ℝ x,norm_smul,hx] at ht
      norm_num at ht
      have hx' := lt_of_not_ge h
      change ‖x - z‖ < 1 at hx'
      change 1 ≤ ‖-x - z‖
      linarith only [ht,hx']

theorem prefix_minimax (p : Node) (b m : TreeN) :
    IsLeast {r : ℝ | PrefixGuarantee p b m r} 1 := by
    constructor
    · refine ⟨fun _ => 0, ?_⟩
      intro x hx
      rwa [sub_zero]
    · intro r hr
      obtain ⟨decode,hdecode⟩ := hr
      obtain ⟨x,hx,he⟩ := prefix_every_decoder_has_unit_error p b m decode
      exact he.trans (hdecode x hx.le)

end

end CNNAComparison.CL47

#print axioms CNNAComparison.CL47.history_eval
#print axioms CNNAComparison.CL47.history_rank_bound
#print axioms CNNAComparison.CL47.history_injective_requires_crossings
#print axioms CNNAComparison.CL47.mark_count
#print axioms CNNAComparison.CL47.actual_word_history_bound
#print axioms CNNAComparison.CL47.core_norm_sq
#print axioms CNNAComparison.CL47.prefix_bank_antipodes
#print axioms CNNAComparison.CL47.prefix_every_decoder_has_unit_error
#print axioms CNNAComparison.CL47.prefix_minimax
