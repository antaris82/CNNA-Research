import Bridge.NumberEvaluation
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Archimedean.Basic

namespace CNNAComparison
open CSR CRing
open Filter Topology
noncomputable section

-- Only an external evaluation; the input sequence and modulus are CNNA data.
def samples (c : TOField.CSeq QStar) (n : ℕ) : ℝ := rationalValue (c.seq (path n))

theorem precision_cofinal (ε : ℝ) (hε : 0 < ε) : ∃ k : TreeN, rationalValue (TOField.eps (K := QStar) k) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let f : Frac := ⟨TreeZ.ofN TreeN.one,TreeN.succ (path n),TreeN.zero_lt_succ _⟩
  let q : QStar := TreeQ.ofF f
  have hq : rationalValue q = 1 / (n+1 : ℝ) := by
    change rationalValue (TreeQ.ofF f) = _
    rw [rational_ofF]
    unfold fractionValue f
    rw [integer_ofN]
    have hc : count TreeN.one = 1 := rfl
    have hd : count (TreeN.succ (path n)) = n+1 := by
      change count (path n)+1 = n+1
      rw [count_path]
    change ((count TreeN.one : ℕ) : ℝ) / ((count (TreeN.succ (path n)) : ℕ) : ℝ) = _
    rw [hc,hd]
    push_cast
    rfl
  have hp : (𝟘 : QStar) < q := by
    apply (rational_lt _ _).mpr
    rw [rational_zero,hq]; positivity
  have hqε : rationalValue q < ε := by rw [hq]; exact hn
  exact ⟨TOField.epsIndex q, lt_trans ((rational_lt _ _).mp (TOField.eps_epsIndex_lt hp)) hqε⟩

theorem samples_cauchy (c : TOField.CSeq QStar) : CauchySeq (samples c) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := precision_cofinal ε hε
  refine ⟨count (c.mod k),?_⟩
  intro m hm n hn
  have hm' : TreeN.PathLE (c.mod k) (path m) := (count_le _ _).mpr (by rwa [count_path])
  have hn' : TreeN.PathLE (c.mod k) (path n) := (count_le _ _).mpr (by rwa [count_path])
  have h := (rational_le _ _).mp (c.isMod k (path m) (path n) hm' hn')
  rw [rational_abs,rational_add,rational_neg] at h
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h hk

def sampleLimit (c : TOField.CSeq QStar) : ℝ := Classical.choose (cauchySeq_tendsto_of_complete (samples_cauchy c))

theorem sampleLimit_spec (c : TOField.CSeq QStar) : Tendsto (samples c) atTop (𝓝 (sampleLimit c)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (samples_cauchy c))

theorem sampleLimit_equiv (c d : TOField.CSeq QStar) (h : TOField.SeqEquiv c.seq d.seq) : sampleLimit c = sampleLimit d := by
  have hl := (sampleLimit_spec c).sub (sampleLimit_spec d)
  have hz : Tendsto (fun n => samples c n - samples d n) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := precision_cofinal ε hε
    obtain ⟨N,hN⟩ := h k
    refine ⟨count N,?_⟩
    intro n hn
    have hh := (rational_le _ _).mp (hN (path n) ((count_le _ _).mpr (by rwa [count_path])))
    rw [rational_abs,rational_add,rational_neg] at hh
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt hh hk
  exact sub_eq_zero.mp (tendsto_nhds_unique hl hz)

def realValue : TreeRStar → ℝ := Quot.lift sampleLimit (fun a b h => sampleLimit_equiv a b h)

theorem real_mk (c : TOField.CSeq QStar) : realValue (TreeR.mkR c) = sampleLimit c := rfl

theorem real_add (x y : TreeRStar) : realValue (x+y) = realValue x + realValue y := by
  induction x using TreeR.ind_mkR with
  | h a =>
    induction y using TreeR.ind_mkR with
    | h b =>
      rw [TreeR.add_mk,real_mk,real_mk,real_mk]
      apply tendsto_nhds_unique (sampleLimit_spec (TOField.addSeq a b))
      have he : samples (TOField.addSeq a b) = (fun n => samples a n + samples b n) := funext (fun n => rational_add _ _)
      rw [he]
      exact (sampleLimit_spec a).add (sampleLimit_spec b)

theorem real_neg (x : TreeRStar) : realValue (-x) = -realValue x := by
  induction x using TreeR.ind_mkR with
  | h a =>
    rw [TreeR.neg_mk,real_mk,real_mk]
    apply tendsto_nhds_unique (sampleLimit_spec (TOField.negSeq a))
    have he : samples (TOField.negSeq a) = (fun n => -samples a n) := funext (fun n => rational_neg _)
    rw [he]
    exact (sampleLimit_spec a).neg

theorem real_mul (x y : TreeRStar) : realValue (x*y) = realValue x * realValue y := by
  induction x using TreeR.ind_mkR with
  | h a =>
    induction y using TreeR.ind_mkR with
    | h b =>
      rw [TreeR.mul_mk,real_mk,real_mk,real_mk]
      apply tendsto_nhds_unique (sampleLimit_spec (TOField.mulSeq a b))
      have he : samples (TOField.mulSeq a b) = (fun n => samples a n * samples b n) := funext (fun n => rational_mul _ _)
      rw [he]
      exact (sampleLimit_spec a).mul (sampleLimit_spec b)

theorem real_ofQ (q : QStar) : realValue (TreeR.ofQ q) = rationalValue q := by
  change sampleLimit (TOField.constSeq q) = rationalValue q
  apply tendsto_nhds_unique (sampleLimit_spec (TOField.constSeq q))
  exact tendsto_const_nhds

theorem real_zero : realValue (𝟘 : TreeRStar) = 0 := by
  rw [← TreeR.ofQ_zero,real_ofQ,rational_zero]

theorem real_one : realValue (𝟙 : TreeRStar) = 1 := by
  rw [← TreeR.ofQ_one,real_ofQ,rational_one]

theorem real_injective : Function.Injective realValue := by
  intro x y he
  induction x using TreeR.ind_mkR with
  | h a =>
    induction y using TreeR.ind_mkR with
    | h b =>
      apply TreeR.mkR_sound
      rw [real_mk,real_mk] at he
      have hd := (sampleLimit_spec a).sub (sampleLimit_spec b)
      rw [he,_root_.sub_self] at hd
      intro k
      have hk := (rational_lt _ _).mp (TOField.eps_pos (K := QStar) k)
      rw [rational_zero] at hk
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hd _ hk
      refine ⟨path N,?_⟩
      intro n hn
      have hnn := (count_le _ _).mp hn
      rw [count_path] at hnn
      have hh := hN (count n) hnn
      change dist (samples a (count n) - samples b (count n)) 0 < _ at hh
      rw [Real.dist_eq,sub_zero] at hh
      unfold samples at hh
      rw [path_count] at hh
      apply (rational_le _ _).mpr
      rw [rational_abs,rational_add,rational_neg]
      exact le_of_lt hh

theorem real_nonneg (x : TreeRStar) : TreeR.RNonneg x ↔ 0 ≤ realValue x := by
  induction x using TreeR.ind_mkR with
  | h c =>
    rw [real_mk]
    constructor
    · intro h
      by_contra hn
      have hl : sampleLimit c < 0 := lt_of_not_ge hn
      obtain ⟨k,hk⟩ := precision_cofinal (-sampleLimit c / 2) (by linarith)
      obtain ⟨N,hN⟩ := TreeR.seqNonneg_of_rnonneg h k
      obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp (sampleLimit_spec c) (-sampleLimit c / 2) (by linarith)
      let j := max M (count N)
      have hj := hM j (le_max_left _ _)
      rw [Real.dist_eq,abs_lt] at hj
      have he := (rational_le _ _).mp (hN (path j) ((count_le _ _).mpr (by rw [count_path]; exact le_max_right _ _)))
      rw [rational_neg] at he
      change -rationalValue (TOField.eps k) ≤ samples c j at he
      linarith [hj.2]
    · intro h
      apply TreeR.rnonneg_mk
      intro k
      have hk := (rational_lt _ _).mp (TOField.eps_pos (K := QStar) k)
      rw [rational_zero] at hk
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (sampleLimit_spec c) _ hk
      refine ⟨path N,?_⟩
      intro n hn
      have hh := (count_le _ _).mp hn
      rw [count_path] at hh
      have he := hN (count n) hh
      rw [Real.dist_eq,abs_lt] at he
      unfold samples at he
      rw [path_count] at he
      apply (rational_le _ _).mpr
      rw [rational_neg]
      linarith [he.1]

theorem real_le (x y : TreeRStar) : x ≤ y ↔ realValue x ≤ realValue y := by
  rw [TreeR.le_def,real_nonneg,real_add,real_neg]
  constructor <;> intro h <;> linarith

def integerInput : ℤ → TreeZ
  | .ofNat n => TreeZ.ofN (path n)
  | .negSucc n => -TreeZ.ofN (path (n+1))

theorem integerInput_spec (n : ℤ) : integerValue (integerInput n) = n := by
  cases n with
  | ofNat n => change integerValue (TreeZ.ofN (path n)) = _; rw [integer_ofN,count_path]; rfl
  | negSucc n => change integerValue (-TreeZ.ofN (path (n+1))) = _; rw [integer_neg,integer_ofN,count_path]; push_cast; rfl

theorem positivePath (n : ℕ) (h : 0 < n) : TreeN.PathLT TreeN.zero (path n) := by
  cases n with
  | zero => omega
  | succ n => exact TreeN.zero_lt_succ _

def rationalInput (q : ℚ) : QStar :=
  TreeQ.ofF ⟨integerInput q.num,path q.den,positivePath q.den q.den_pos⟩

theorem rationalInput_spec (q : ℚ) : rationalValue (rationalInput q) = q := by
  unfold rationalInput
  rw [rational_ofF]
  unfold fractionValue
  rw [integerInput_spec,count_path,Rat.cast_def]

theorem rational_near (x ε : ℝ) (h : 0 < ε) : ∃ q : QStar, |rationalValue q - x| < ε := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show x-ε < x+ε by linarith)
  refine ⟨rationalInput q,?_⟩
  rw [rationalInput_spec,abs_lt]
  constructor <;> linarith

theorem positive_precision (k : TreeN) : 0 < rationalValue (TOField.eps (K := QStar) k) := by
  have h := (rational_lt _ _).mp (TOField.eps_pos (K := QStar) k)
  rwa [rational_zero] at h

def approximant (x : ℝ) (k : TreeN) : QStar := Classical.choose (rational_near x _ (positive_precision (TreeN.succ k)))

theorem approximant_error (x : ℝ) (k : TreeN) : |rationalValue (approximant x k) - x| < rationalValue (TOField.eps (K := QStar) (TreeN.succ k)) :=
  Classical.choose_spec (rational_near x _ (positive_precision (TreeN.succ k)))

def realInputName (x : ℝ) : TOField.CSeq QStar where
  seq := approximant x
  mod := id
  isMod := by
    intro k m n hm hn
    have hb := TOField.eps_add_eps_le_of_le (K := QStar) (TreeN.PathLE.succ_le UnitChild.only UnitChild.only hm) (TreeN.PathLE.succ_le UnitChild.only UnitChild.only hn)
    have hb' := (rational_le _ _).mp hb
    rw [rational_add] at hb'
    apply (rational_le _ _).mpr
    rw [rational_abs,rational_add,rational_neg]
    have htri := dist_triangle (rationalValue (approximant x m)) x (rationalValue (approximant x n))
    rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm x] at htri
    exact le_trans htri (le_trans (add_le_add (le_of_lt (approximant_error x m)) (le_of_lt (approximant_error x n))) hb')

def realInput (x : ℝ) : TreeRStar := TreeR.mkR (realInputName x)

theorem realInput_spec (x : ℝ) : realValue (realInput x) = x := by
  apply tendsto_nhds_unique (sampleLimit_spec (realInputName x))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := precision_cofinal ε hε
  refine ⟨count k,?_⟩
  intro n hn
  have hkn := (count_le _ _).mpr (show count k ≤ count (path n) by rwa [count_path])
  have he := (rational_le _ _).mp (TOField.eps_le_eps (K := QStar) (TreeN.le_trans hkn (TreeN.le_succ (path n))))
  rw [Real.dist_eq]
  change |rationalValue (approximant x (path n)) - x| < ε
  exact lt_trans (lt_of_lt_of_le (approximant_error x _) he) hk

def realEquiv : TreeRStar ≃ ℝ where
  toFun := realValue
  invFun := realInput
  left_inv x := real_injective (realInput_spec (realValue x))
  right_inv := realInput_spec

end
end CNNAComparison
#print axioms CNNAComparison.real_injective
#print axioms CNNAComparison.real_add
#print axioms CNNAComparison.real_mul
#print axioms CNNAComparison.real_le
#print axioms CNNAComparison.realInput_spec
#print axioms CNNAComparison.realEquiv
