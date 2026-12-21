import SeedPlacementGrid
import PrimitiveGainProvenance

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MaskedRateGrid
open ActualRegisterProjection WordRegisterTail PrimitiveTailGrid PrimitiveGainProvenance
open SuccessorDenominatorFloor ProjectedCoefficientGrid SectorProjectedBoundary

def NonzeroScale (m : TreeZ) : Prop := (TreeQ.ofZ m : QStar) ≠ 𝟘

theorem scale_one : NonzeroScale 𝟙 := by
  unfold NonzeroScale
  rw [TreeQ.ofZ_one]
  exact fun h => zero_ne_one h.symm

theorem scale_mul {A B : TreeZ} (ha : NonzeroScale A) (hb : NonzeroScale B) :
    NonzeroScale (A*B) := by
  unfold NonzeroScale
  rw [TreeQ.ofZ_mul]
  exact mul_ne_zero' ha hb

theorem grid_pair_on_list (L : List QStar)
    (h : ∀ q ∈ L, ∃ m : TreeZ, NonzeroScale m ∧ OnGrid (TreeQ.ofZ m) q ∧
      OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q))) :
    ∃ m : TreeZ, NonzeroScale m ∧
      (∀ q ∈ L, OnGrid (TreeQ.ofZ m) q) ∧
      (∀ q ∈ L, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q))) := by
  induction L with
  | nil => exact ⟨𝟙,scale_one,(fun _ hq => nomatch hq),(fun _ hq => nomatch hq)⟩
  | cons a L ih =>
    obtain ⟨m,hm,hA,hI⟩ := h a (List.Mem.head _)
    obtain ⟨n,hn,hL,hT⟩ := ih (fun q hq => h q (List.Mem.tail _ hq))
    refine ⟨m*n,scale_mul hm hn,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · rw [hq]
        exact grid_pad_right hA n
      · exact grid_pad_left (hL q hq) m
    · intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · rw [hq]
        exact grid_pad_right hI n
      · exact grid_pad_left (hT q hq) m

theorem inL_of_mem {I : Type} {i : I} {L : List I} (h : i ∈ L) : InL i L := by
  induction L with
  | nil => exact nomatch h
  | cons j L ih =>
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (ih h)

theorem width_scale (a : OmegaHaarAnchorIndex) : NonzeroScale (TreeZ.ofN (width a)) := by
  unfold NonzeroScale
  rw [← TreeQ.natCast_eq_ofZ]
  exact natCast_succ_ne_zero _

theorem masked_rate_pair {a : OmegaHaarAnchorIndex} {I : Type} {S : TreeN → Prop}
    (d : Description a I) (hG : Gains S d)
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) (q : QStar) (hq : q ∈ gainList d) :
    ∃ m : TreeZ, NonzeroScale m ∧ OnGrid (TreeQ.ofZ m) q ∧
      OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q)) := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hq
  have hl : average (width a) (d.gain i) < 𝟙 :=
    average_gain_lt_one (TreeN.succ a.b) (d.gain i) (d.stable i (inL_of_mem hi))
  rw [he] at hl
  have hn : 𝟙 + -q ≠ 𝟘 := fun hz =>
    TOField.ne_of_lt hl (eq_of_add_neg_eq_zero hz).symm
  rcases masked_average (d.gain i) (hG i) (natCast_succ_ne_zero _) hS with hZeroRate | ⟨m,hm,j,hj⟩
  · rw [he.symm,hZeroRate,neg_zero,add_zero,inv_one]
    exact ⟨𝟙,scale_one,grid_zero _,⟨𝟙,mul_one _⟩⟩
  · let z := TreeZ.ofN m * TreeZ.ofN (width a)
    have hz : NonzeroScale z := by
      apply scale_mul
      · unfold NonzeroScale
        rw [← TreeQ.natCast_eq_ofZ]
        exact hS m hm
      · exact width_scale a
    have hJ : (TreeQ.ofZ (z + -j) : QStar) ≠ 𝟘 := by
      intro hzero
      apply hn
      have hE : (TreeQ.ofZ (z + -j) : QStar) = TreeQ.ofZ z + -TreeQ.ofZ j := by
        rw [TreeQ.ofZ_add,TreeQ.ofZ_neg]
      have hsub := eq_of_add_neg_eq_zero (hE.symm.trans hzero)
      rw [he.symm,hj,← hsub,mul_inv_cancel' hz,add_neg_cancel]
    obtain ⟨hP,hQ⟩ := grid_rate_and_inverse z j hz hJ
    rw [he.symm,hj]
    exact ⟨z*(z + -j),scale_mul hz hJ,grid_pad_right hP _,grid_pad_left hQ _⟩

theorem masked_common_rates {a : OmegaHaarAnchorIndex} {I : Type} {S : TreeN → Prop}
    (d : Description a I) (hG : Gains S d)
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) :
    ∃ m : TreeZ, NonzeroScale m ∧
      (∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) q) ∧
      (∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q))) :=
  grid_pair_on_list (gainList d) (masked_rate_pair d hG hS)

end LocalStar.Rootless.MaskedRateGrid
