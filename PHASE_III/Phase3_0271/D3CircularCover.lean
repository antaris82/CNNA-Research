import Phase3_0271.D3CoverMeanBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperECarry CNNA.PaperEWaiting.BandAlgebra CNNA.PaperELag CNNA.PaperELagCoding CNNA.PaperEWaiting
open CNNA.PaperEWaiting.RealLattice CNNA.PaperEWaiting.ClosedIntervalMean
open CNNA.PaperEWaiting.CoverMeanBound CNNA.PaperEWaiting.FiniteUnionBounds
open CNNA.PaperEPrototype.ReturnStep LocalStar.SComplex

namespace CNNA.PaperEWaiting.CircularCover
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def CircularNear (x y E : F) : Prop := Near x y E ∨ y+𝟙≤x+E ∨ x+𝟙≤y+E

theorem circular_symm {x y E : F} (h : CircularNear x y E) : CircularNear y x E := by
  rcases h with a|a|a
  · exact Or.inl (near_symm a)
  · exact Or.inr (Or.inr a)
  · exact Or.inr (Or.inl a)

theorem shifted_near (x y t E : F) (hE : 𝟘≤E) (ht : 𝟘≤t∧t≤𝟙)
    (hd : x+t=y ∨ x+t=y+𝟙) (hc : t≤E ∨ 𝟙+ -t≤E) :
    CircularNear x y E := by
  rcases hd with h|h <;> rcases hc with z|z
  · left
    constructor
    · have a:=TreeR.add_le_add_left x ht.1
      rw [add_zero,h] at a
      exact TreeR.le_trans a (near_self y E hE).1
    · rw [← h]
      exact TreeR.add_le_add_left _ z
  · right;right
    rw [← h,add_assoc]
    have a:=TreeR.add_le_add_right t z
    rw [add_assoc,neg_add_cancel,add_zero,add_comm E t] at a
    exact TreeR.add_le_add_left _ a
  · right;left
    rw [← h]; exact TreeR.add_le_add_left _ z
  · left
    have a:=TreeR.add_le_add_right y z
    have heq : 𝟙+ -t+y=x := by
      have q:=congrArg (fun u:F=>u+ -t) h
      rw [add_assoc,add_neg_cancel,add_zero] at q
      rw [add_comm y 𝟙,add_right_comm 𝟙 y (-t)] at q
      exact q.symm
    rw [heq,add_comm E y] at a
    have b:=TreeR.add_le_add_left x ht.2
    rw [h] at b
    have c:=TreeR.add_le_add_right (-𝟙:F) b
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at c
    exact ⟨a,TreeR.le_trans c (near_self x E hE).1⟩

theorem d_shift_near (k t : TreeN) (E : F) (hE : 𝟘≤E)
    (h : D t≤E ∨ 𝟙+ -D t≤E) : CircularNear (D k) (D (k+t)) E := by
  apply shifted_near _ _ _ _ hE (d_range t) ?_ h
  have a:=d_add k t
  cases z:carry k t
  · rw [z,bit_zero,add_zero] at a
    exact Or.inl a
  · rw [z,bit_one] at a
    exact Or.inr a

theorem clip_le_of_le {a y : F} (hy : 𝟘≤y) (h : a≤y) : clipUnit a≤y :=
  TreeR.le_trans (min_right _ _) (max_le hy h)

theorem le_clip_of_le {a y : F} (hy : y≤𝟙) (h : y≤a) : y≤clipUnit a :=
  le_min hy (TreeR.le_trans h (max_right _ _))

theorem clip_near {a b E : F} (hE : 𝟘≤E) (h : Near a b E) : Near (clipUnit a) (clipUnit b) E :=
  near_min (near_self _ _ hE) (near_max (near_self _ _ hE) h)

def centered (x E : F) : Interval :=
  ⟨clipUnit (x+ -E),clipUnit (x+E),clip_unit_range _,clip_unit_range _⟩
def wrapLow (x E : F) : Interval :=
  ⟨𝟘,clipUnit (x+E+ -𝟙),⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩,clip_unit_range _⟩
def wrapHigh (x E : F) : Interval :=
  ⟨clipUnit (x+𝟙+ -E),𝟙,clip_unit_range _,⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩⟩

def around (x E : F) : List Interval := [centered x E,wrapLow x E,wrapHigh x E]

theorem around_contains {x y E : F} (hy : 𝟘≤y∧y≤𝟙) (h : CircularNear x y E) :
    anyClosure (around x E) y := by
  rcases h with a|a|a
  · left
    change clipUnit (x+ -E)≤y ∧ y≤clipUnit (x+E)
    have z:=TreeR.add_le_add_right (-E) a.1
    rw [add_assoc,add_neg_cancel,add_zero] at z
    exact ⟨clip_le_of_le hy.1 z,le_clip_of_le hy.2 a.2⟩
  · right;left
    change 𝟘≤y ∧ y≤clipUnit (x+E+ -𝟙)
    have z:=TreeR.add_le_add_right (-𝟙:F) a
    rw [add_assoc,add_neg_cancel,add_zero] at z
    exact ⟨hy.1,le_clip_of_le hy.2 z⟩
  · right;right;left
    change clipUnit (x+𝟙+ -E)≤y ∧ y≤𝟙
    have z:=TreeR.add_le_add_right (-E) a
    rw [add_assoc y,add_neg_cancel,add_zero] at z
    exact ⟨clip_le_of_le hy.1 z,hy.2⟩

theorem length_le_of_gap (I : Interval) (E : F) (hE : 𝟘≤E)
    (h : I.upper≤I.lower+E) : I.length≤E := by
  unfold Interval.length
  apply max_le _ hE
  have z:=TreeR.add_le_add_right (-I.lower) h
  rwa [add_right_comm,add_neg_cancel,zero_add] at z

theorem centered_length (x E : F) (hE : 𝟘≤E) : (centered x E).length≤E+E := by
  have h2:=TreeR.add_le_add hE hE
  rw [zero_add] at h2
  have a : Near (x+ -E) (x+E) (E+E) := by
    constructor
    · have v:=TreeR.neg_le_neg hE
      rw [neg_zero] at v
      have h0:=TreeR.add_le_add_left x (TreeR.le_trans v hE)
      exact TreeR.le_trans h0 (near_self (x+E) (E+E) h2).1
    · rw [add_assoc,← add_assoc (-E),neg_add_cancel,zero_add]
      exact TreeR.le_refl _
  exact length_le_of_gap _ _ h2 (clip_near h2 a).2

theorem low_length (x E : F) (hx : x≤𝟙) (hE : 𝟘≤E) : (wrapLow x E).length≤E := by
  apply length_le_of_gap _ _ hE
  change clipUnit (x+E+ -𝟙)≤𝟘+E
  rw [zero_add]
  apply clip_le_of_le hE
  have t:=TreeR.add_le_add_right E hx
  have z:=TreeR.add_le_add_right (-𝟙:F) t
  rwa [add_right_comm 𝟙,add_neg_cancel,zero_add] at z

theorem high_length (x E : F) (hx : 𝟘≤x) (hE : 𝟘≤E) : (wrapHigh x E).length≤E := by
  apply length_le_of_gap _ _ hE
  change (𝟙:F)≤clipUnit (x+𝟙+ -E)+E
  have he : 𝟙+ -E≤(𝟙:F) := by
    have t:=TreeR.neg_le_neg hE
    rw [neg_zero] at t
    have z:=TreeR.add_le_add_left 𝟙 t
    rwa [add_zero] at z
  have h : 𝟙+ -E≤x+𝟙+ -E := by
    have z:=TreeR.add_le_add_right (𝟙+ -E) hx
    rw [zero_add,← add_assoc] at z
    exact z
  have v:=le_clip_of_le he h
  have t:=TreeR.add_le_add_right E v
  rwa [add_assoc,neg_add_cancel,add_zero] at t

theorem around_length (x E : F) (hx : 𝟘≤x∧x≤𝟙) (hE : 𝟘≤E) :
    lengthSum (around x E)≤(E+E)+(E+E) := by
  change (centered x E).length+((wrapLow x E).length+((wrapHigh x E).length+𝟘))≤_
  rw [add_zero]
  exact TreeR.add_le_add (centered_length x E hE) (TreeR.add_le_add (low_length x E hx.2 hE) (high_length x E hx.1 hE))

theorem bounded_branch (j : TreeN) (P : TreeN→Prop) (E : F) (hE : 𝟘≤E)
    (h : ∀ n m, P n→P m→CircularNear (phaseAt j n) (phaseAt j m) E) :
    ¬¬∃ l : List Interval, lengthSum l≤(E+E)+(E+E) ∧ ∀ n, P n→anyClosure l (phaseAt j n) := by
  apply nn_map (nn_excluded_middle (∃ n, P n))
  intro z
  rcases z with ⟨n,hn⟩|z
  · exact ⟨around (phaseAt j n) E,around_length _ E (d_range _) hE,fun m hm=>around_contains (d_range _) (h n m hn hm)⟩
  · refine ⟨[],?_,fun n hn=>False.elim (z ⟨n,hn⟩)⟩
    have h2:=TreeR.add_le_add hE hE
    rw [zero_add] at h2
    have w:=TreeR.add_le_add h2 h2
    rwa [zero_add] at w

end CNNA.PaperEWaiting.CircularCover
