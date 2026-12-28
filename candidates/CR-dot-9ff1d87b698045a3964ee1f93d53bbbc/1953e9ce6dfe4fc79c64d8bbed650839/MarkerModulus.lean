import PrimitiveRowMark

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MarkerModulus
local notation "N" => OmegaNode TreeN.zero
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "epsQ" => eps (K := QStar)
local notation "q" k => r249P k

def third (n : TreeN) := s (s (s n))
def fifth (n : TreeN) := s (s (third n))
def precision (m : TreeN) : F := ofQ (epsQ m)
def threshold (m : TreeN) : TreeN := archBound (inv (epsQ (fifth (m+m))))

theorem inverse_small (n m : TreeN) (h : TreeN.PathLE (threshold m) n) : inv (q n) ≤ epsQ (fifth (m+m)) := by
    have he := p3f_arity_inverse_small TreeN.one (fifth (m+m)) n h
    rw [TreeN.one_add] at he
    exact he

theorem twice_small (x : Q) (t : TreeN) (h : x ≤ epsQ (s t)) : AdjacentEvenQuarter.twice x ≤ epsQ t := by
    have hh := TOField.add_le_add h h
    rw [eps_succ_add] at hh
    exact hh

theorem sqrt_eps (x : Q) (m : TreeN) (hx : 𝟘 ≤ x) (h : x ≤ epsQ (m+m)) :
    r84C_sqrtR (ofQ x) ≤ precision m := by
    have h0 := TreeR.ofQ_le_ofQ hx
    rw [ofQ_zero] at h0
    have h1 := TreeR.ofQ_le_ofQ (TOField.eps_nonneg (K := QStar) (m+m))
    rw [ofQ_zero] at h1
    have hp := TreeR.ofQ_le_ofQ (TOField.eps_nonneg (K := QStar) m)
    rw [ofQ_zero] at hp
    have hsq : precision m*precision m = ofQ (epsQ (m+m)) := by unfold precision; rw [eps_add,ofQ_mul]
    have he := r84C_sqrtR_unique _ (precision m) h1 hp hsq
    rw [he]
    exact r85D_sqrt_mono _ _ h0 h1 (TreeR.ofQ_le_ofQ h)

theorem error_moduli (n m : TreeN) (h : TreeN.PathLE (threshold m) n) :
    ActualQuarterEdgeWord.rootError n ≤ precision m ∧ ActualQuarterEdgeWord.planeError n ≤ precision m ∧
    ActualQuarterEdgeWord.freshError n ≤ precision m ∧ PrimitiveRowMark.rowError n ≤ precision m := by
    have hsmall := inverse_small n m h
    have hsmall' := inverse_small (s n) m (TreeN.le_trans h (TreeN.le_succ n))
    have qpos : (𝟘 : Q) < q n := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have qpos' : (𝟘 : Q) < q (s n) := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have ipos := TOField.inv_pos qpos
    have ipos' := TOField.inv_pos qpos'
    have hi := TOField.le_of_lt ipos
    have hi' := TOField.le_of_lt ipos'
    have hq1 : 𝟙 ≤ q n := by
      rw [← TOField.natCast_one]
      exact TOField.natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _))
    have he := TOField.inv_le_inv TOField.zero_lt_one hq1
    rw [TOField.inv_one] at he
    have hg : AdjacentEvenQuarter.gain (q n) ≤ inv (q n) := by
      unfold AdjacentEvenQuarter.gain
      rw [TOField.inv_mul_distrib (TOField.ne_of_lt qpos).symm (TOField.ne_of_lt qpos).symm]
      have hh := TOField.mul_le_mul_of_nonneg_left hi he
      rw [mul_one] at hh
      exact hh
    have hg0 : 𝟘 ≤ AdjacentEvenQuarter.gain (q n) := TOField.le_of_lt (TOField.inv_pos (TOField.mul_pos qpos qpos))
    have tt (x : Q) (hx : 𝟘 ≤ x) : 𝟘 ≤ AdjacentEvenQuarter.twice x := by
      have hh := TOField.add_le_add hx hx
      rw [zero_add] at hh
      exact hh
    let t := m+m
    have h1 := twice_small _ (s (third t)) hsmall
    have h2 := twice_small _ (third t) h1
    have h3 := twice_small _ (s (s t)) h2
    have h4 := twice_small _ (s t) h3
    have hp1 := twice_small _ (s (third t)) (TOField.le_trans hg hsmall)
    have hp2 := twice_small _ (third t) hp1
    have hp3 := twice_small _ (s (s t)) hp2
    have hp4 := twice_small _ (s t) hp3
    have hp5 := twice_small _ t hp4
    have hpath : TreeN.PathLE t (s (third t)) := TreeN.le_trans (TreeN.le_succ _) (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))
    have hroot := TOField.le_trans h1 (TOField.eps_le_eps hpath)
    have hf1 := twice_small _ (s (third t)) hsmall'
    have hf2 := twice_small _ (third t) hf1
    have hfresh := TOField.le_trans hf2 (TOField.eps_le_eps (TreeN.le_trans (TreeN.le_succ t) (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))))
    have hrow := TOField.le_trans h3 (TOField.eps_le_eps (TreeN.le_trans (TreeN.le_succ t) (TreeN.le_succ _)))
    exact ⟨sqrt_eps _ m (tt _ hi) hroot,
      sqrt_eps _ m (tt _ (tt _ (tt _ (tt _ (tt _ hg0))))) hp5,
      sqrt_eps _ m (tt _ (tt _ hi')) hfresh,
      sqrt_eps _ m (tt _ (tt _ (tt _ hi))) hrow⟩

end LocalStar.Rootless.MarkerModulus
