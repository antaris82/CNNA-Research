import Phase3_0271.LagCesaro

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)

def comp (x : F) := 𝟙 + -x

structure Turns (d : TreeN → F) : Prop where
  pos : ∀ i, 𝟘 < d i
  lt : ∀ i, d i < 𝟙
  law : ∀ i j, d i+d j=d (i+s j) ∨ d i+d j=d (i+s j)+𝟙

theorem remove_r {x y z : F} (h : x+z ≤ y+z) : x ≤ y := by
  have t := TreeR.add_le_add_right (-z) h
  rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at t

theorem rem_lt {x y z : F} (h : x+z < y+z) : x < y := by
  have t := TreeR.add_lt_add_right (-z) h
  rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at t

theorem gap_pos {x y : F} (h : x < y) : 𝟘 < y + -x := by
  have t := TreeR.add_lt_add_right (-x) h
  rwa [add_neg_cancel] at t

theorem above {x y : F} (h : 𝟘 < y) : x < x+y := by
  have q := TreeR.add_lt_add_right x h
  rwa [zero_add,add_comm y] at q

theorem restore (x y : F) : x + -y + y = x := by rw [add_assoc,neg_add_cancel,add_zero]

theorem descend {x y v : F} {n : TreeN} (h : x ≤ num (s n)*v)
    (hy : y+v ≤ x) : y ≤ num n*v := by
  rw [next_num,right_distrib,one_mul] at h
  exact remove_r (TreeR.le_trans hy h)

variable {d : TreeN → F}

theorem Turns.opposed (h : Turns d) (i j : TreeN) :
    comp (d (i+s j)) + d i = comp (d j) ∨ d (i+s j) + comp (d j) = d i := by
  rcases h.law i j with q|q
  · left
    unfold comp
    rw [← q,add_comm (d i),neg_add,← add_assoc,add_assoc,neg_add_cancel,add_zero]
  · right
    rw [comp,← add_assoc,← q,add_assoc,add_neg_cancel,add_zero]

theorem Turns.back (h : Turns d) {e : F} (j : TreeN) (sm : comp (d j) < e)
    (n i : TreeN) (hn : d i ≤ num n*comp (d j)) : ∃ k, d k < e := by
  induction n generalizing i with
  | nil =>
    rw [show ([] : TreeN)=o from rfl,TreeR.natR_zero,zero_mul] at hn
    exact False.elim (TreeR.not_lt_of_le hn (h.pos i))
  | cons a n ih =>
    cases a
    rcases h.opposed i j with q|q
    · have r := TreeR.add_lt_add_right (d i) (gap_pos (h.lt (i+s j)))
      rw [zero_add,← comp,q] at r
      exact ⟨i,TreeR.lt_trans r sm⟩
    · exact ih (i+s j) (descend hn (by rw [q]; exact TreeR.le_refl _))

theorem Turns.shrink (h : Turns d) {e : F} (he : 𝟘 < e)
    (n i j : TreeN) (hn : d i+comp (d j) ≤ num n*(H*e)) : ∃ k, d k < e := by
  induction n generalizing i j with
  | nil =>
    rw [show ([] : TreeN)=o from rfl,TreeR.natR_zero,zero_mul] at hn
    exact False.elim (TreeR.not_lt_of_le hn (TreeR.lt_trans (h.pos i) (above (gap_pos (h.lt j)))))
  | cons a n ih =>
    cases a
    rcases TreeR.lt_cotrans (d i) (half_smaller he) with p|p
    · rcases TreeR.lt_cotrans (comp (d j)) (half_smaller he) with t|t
      · rcases h.opposed i j with q|q
        · apply ih i (i+s j)
          apply descend hn
          rw [add_assoc]
          apply TreeR.add_le_add_left
          rw [← q]
          exact TreeR.add_le_add_left _ (TreeR.le_of_lt p)
        · apply ih (i+s j) j
          apply descend hn
          rw [add_right_comm,← q]
          exact TreeR.add_le_add_right _ (TreeR.add_le_add_left _ (TreeR.le_of_lt t))
      · obtain ⟨m,hm⟩ := absorb (gap_pos (h.lt j)) (d i)
        exact h.back j t m i (hm m (TreeN.le_refl _))
    · exact ⟨i,p⟩

theorem Turns.small (h : Turns d) {e : F} (he : 𝟘 < e) : ∃ k, d k < e := by
  obtain ⟨m,hm⟩ := absorb (TreeR.mul_pos c109_half_pos he) (d o + comp (d o))
  exact h.shrink he m o o (hm m (TreeN.le_refl _))

theorem Turns.climb (h : Turns d) {x y : F} (hy : y < 𝟙)
    (j : TreeN) (hs : x+d j < y)
    (n i : TreeN) (hi : d i < y) (hn : y + -d i ≤ num n*d j) :
    ∃ k, x < d k ∧ d k < y := by
  induction n generalizing i with
  | nil =>
    rw [show ([] : TreeN)=o from rfl,TreeR.natR_zero,zero_mul] at hn
    exact False.elim (TreeR.not_lt_of_le hn (gap_pos hi))
  | cons a n ih =>
    cases a
    have t := TreeR.add_lt_add_right (-d j) hs
    rw [add_assoc,add_neg_cancel,add_zero] at t
    rcases TreeR.lt_cotrans (d i) t with r|r
    · exact ⟨i,r,hi⟩
    · have q := TreeR.add_lt_add_right (d j) r
      rw [restore] at q
      rcases h.law i j with f|f
      · apply ih (i+s j) (by rwa [← f])
        apply descend hn
        rw [← f,neg_add,← add_assoc,restore]
        exact TreeR.le_refl _
      · rw [f] at q
        have m := TreeR.add_lt_add_right 𝟙 (h.pos (i+s j))
        rw [zero_add] at m
        exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt m) (TreeR.lt_trans q hy))

theorem Turns.dense (h : Turns d) {x y : F} (hx : 𝟘 ≤ x) (hxy : x < y) (hy : y < 𝟙) :
    ∃ k, x < d k ∧ d k < y := by
  obtain ⟨j,hj⟩ := h.small (gap_pos hxy)
  have f := TreeR.add_lt_add_right x hj
  rw [restore,add_comm] at f
  have z := TreeR.add_le_add_right (d j) hx
  rw [zero_add] at z
  obtain ⟨m,hm⟩ := absorb (h.pos j) (y + -d j)
  exact h.climb hy j f m j (TreeR.lt_of_le_of_lt z f) (hm m (TreeN.le_refl _))

end CNNA.PaperELag
