import Phase3_0271.LagDensity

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

structure Arc (d x f : TreeN → F) (a : F) : Prop where
  pos : 𝟘 < a
  lt : a < 𝟙
  bound : Bdd x
  shift : ∀ i j, x i+d j=x (s j+i) ∨ x i+d j=x (s j+i)+𝟙
  sector : ∀ i, (f i=𝟘 ∧ x i+a ≤ 𝟙) ∨ (f i=𝟙 ∧ 𝟙 ≤ x i+a)

def wrap (x : TreeN → F) (v : F) (m i : TreeN) := x i + v + -x (m+i)

variable {d x f : TreeN → F} {a : F}

theorem Arc.lower (h : Arc d x f a) {j : TreeN} (hj : d j < a) (i : TreeN) :
    wrap x (d j) (s j) i ≤ f i := by
  unfold wrap
  rcases h.shift i j with r|r
  · rw [r,add_neg_cancel]
    rcases h.sector i with t|t
    · rw [t.1]; exact TreeR.le_refl _
    · rw [t.1]; exact TreeR.le_of_lt TreeR.zero_lt_one
  · rw [r,add_right_comm,add_neg_cancel,zero_add]
    rcases h.sector i with t|t
    · have b := TreeR.add_le_add_right 𝟙 (h.bound (s j+i)).1
      rw [zero_add,← r] at b
      have c := TreeR.add_lt_add_right (x i) hj
      rw [add_comm,add_comm a] at c
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans t.2 b) c)
    · rw [t.1]; exact TreeR.le_refl _

theorem Arc.upper (h : Arc d x f a) {j : TreeN} (hj : a < d j) (i : TreeN) :
    f i ≤ wrap x (d j) (s j) i := by
  unfold wrap
  rcases h.shift i j with r|r
  · rw [r,add_neg_cancel]
    rcases h.sector i with t|t
    · rw [t.1]; exact TreeR.le_refl _
    · have b := (h.bound (s j+i)).2
      rw [← r] at b
      have c := TreeR.add_lt_add_right (x i) hj
      rw [add_comm,add_comm (d j)] at c
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans b t.2) c)
  · rw [r,add_right_comm,add_neg_cancel,zero_add]
    rcases h.sector i with t|t
    · rw [t.1]; exact TreeR.le_of_lt TreeR.zero_lt_one
    · rw [t.1]; exact TreeR.le_refl _

theorem telescope (b : Bdd x) (v : F) (m n : TreeN) :
    Tiny (total (wrap x v m) n + -(num n*v)) (num m) := by
  have t := (boundary b m n).negate
  rw [neg_add,neg_neg,add_comm] at t
  unfold wrap
  rw [total_add,total_add,total_const,total_neg,add_right_comm (total x n),add_assoc _ (num n*v),add_neg_cancel,add_zero]
  exact t

theorem Arc.bracket (h : Arc d x f a) {i j : TreeN} (hi : d i < a) (hj : a < d j)
    (n : TreeN) :
    num n*d i ≤ total f n + num (s i) ∧ total f n ≤ num n*d j + num (s j) := by
  have l := from_small (telescope h.bound (d i) (s i) n)
  have r := from_small (telescope h.bound (d j) (s j) n)
  exact ⟨TreeR.le_trans l.2 (TreeR.add_le_add_right _ (total_mono (h.lower hi) n)),
    TreeR.le_trans (total_mono (h.upper hj) n) r.1⟩

theorem smaller {x y : F} (hx : 𝟘 < x) (hy : 𝟘 < y) : ∃ t, 𝟘 < t ∧ t < x ∧ t < y := by
  rcases TreeR.lt_cotrans y (half_smaller hx) with r|r
  · exact ⟨H*x,TreeR.mul_pos c109_half_pos hx,half_smaller hx,r⟩
  · exact ⟨H*y,TreeR.mul_pos c109_half_pos hy,TreeR.lt_trans (half_smaller hy) r,half_smaller hy⟩

theorem mdiff {b c a e K : F} (h : a ≤ b+K) (t : b ≤ c+e) :
    a + -c ≤ K+e := by
  have v := TreeR.le_trans h (TreeR.add_le_add_right K t)
  have r := TreeR.add_le_add_right (-c) v
  rwa [add_right_comm c,add_comm c,add_right_comm (K+c),add_assoc K,add_neg_cancel,add_zero] at r

theorem Arc.mean (h : Arc d x f a) (hd : Turns d) : Mean f a := by
  intro e he
  obtain ⟨t,ht,hte,hta⟩ := smaller he h.pos
  obtain ⟨v,hv,hve,hva⟩ := smaller he (gap_pos h.lt)
  have tl := gap_pos hta
  have tr := TreeR.add_lt_add_right (-t) ht
  rw [zero_add,add_neg_cancel] at tr
  have tr' := TreeR.add_lt_add_right a tr
  rw [zero_add,add_comm] at tr'
  obtain ⟨i,hi,hia⟩ := hd.dense (TreeR.le_of_lt tl) tr' h.lt
  have vr := TreeR.add_lt_add_right a hva
  rw [restore,add_comm] at vr
  obtain ⟨j,haj,hj⟩ := hd.dense (TreeR.le_of_lt h.pos) (above hv) vr
  have u1 := TreeR.add_lt_add_right t hi
  rw [restore] at u1
  have u2 := TreeR.add_lt_add_right (d i) hte
  rw [add_comm,add_comm e] at u2
  have u3 := TreeR.add_lt_add_right a hve
  rw [add_comm,add_comm e] at u3
  let m := TreeN.maxN (s i) (s j)
  refine ⟨num m,fun n => ?_⟩
  have y := h.bracket hia haj n
  have lo : num (s i) ≤ num m := ofQ_le_ofQ (TOField.natCast_le (TreeN.le_maxN_left _ _))
  have up : num (s j) ≤ num m := ofQ_le_ofQ (TOField.natCast_le (TreeN.le_maxN_right _ _))
  have b := TreeR.mul_le_mul_of_nonneg_left (num_nonneg n)
    (TreeR.le_of_lt (TreeR.lt_trans u1 u2))
  have c := TreeR.mul_le_mul_of_nonneg_left (num_nonneg n)
    (TreeR.le_of_lt (TreeR.lt_trans hj u3))
  rw [left_distrib] at b c
  have left := mdiff b (TreeR.le_trans y.1 (TreeR.add_le_add_left _ lo))
  have right := mdiff (TreeR.le_trans y.2 (TreeR.add_le_add_left _ up)) c
  have r := flip left
  rw [add_comm (num n*e),neg_add (num n*a),neg_neg,add_comm (-(num n*a))] at r
  exact ⟨r,right⟩

end CNNA.PaperELag
