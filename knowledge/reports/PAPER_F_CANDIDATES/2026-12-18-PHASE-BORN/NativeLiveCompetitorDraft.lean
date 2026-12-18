import NativeReturnWitnessDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102 PolyId
open CNNA.PaperFCutCompetition CNNA.PaperFCollectiveCompetition
open CNNA.PaperFResidualAccess CNNA.PaperFReturnWitness
namespace CNNA.PaperFLiveCompetitor

local notation "Q" => QStar
local notation "Ch" k => Child (r248Arity k)
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "E" => omegaHaarCompletion_energy

theorem finite_sign (b : TreeN) (f : Child b → Q) :
    (∃ i, f i < 𝟘) ∨ ∀ i, 𝟘 ≤ f i := by
  induction b with
  | nil => exact Or.inr (fun i => (Child.zero_empty i).elim)
  | cons c b ih =>
    rcases ih (fun i => f (Child.incl c i)) with ⟨i,hi⟩|hh
    · exact Or.inl ⟨Child.incl c i,hi⟩
    · by_cases he : 𝟘 ≤ f (Child.last c b)
      · right
        intro i
        match Child.decomp c i with
        | Child.Decomp.old y e => rw [e]; exact hh y
        | Child.Decomp.new e => rw [e]; exact he
      · exact Or.inl ⟨Child.last c b,he⟩

theorem another (k : TreeN) (j : Ch k) : ∃ i : Ch k, i ≠ j := by
  let x : Ch k := Child.first (TreeN.zero_lt_succ _)
  let y : Ch k := Child.shift UnitChild.only (Child.first (TreeN.zero_lt_succ _))
  have hy : y ≠ x := fun e => TreeN.succ_ne_zero _ (congrArg Child.idx e)
  by_cases h : x = j
  · exact ⟨y,fun e => hy (e.trans h.symm)⟩
  · exact ⟨x,h⟩

theorem fixed_witness (k : TreeN) (j : Ch k) (A : Coeff) (hA : balanced k A) :
    ∃ i : Ch k, i ≠ j ∧ A j.idx * remove k j A i.idx ≤ 𝟘 := by
  let f := fun i : Ch k => A j.idx * remove k j A i.idx
  rcases finite_sign _ f with ⟨i,hi⟩|hh
  · refine ⟨i,?_,TOField.le_of_lt hi⟩
    intro he
    subst i
    unfold f at hi
    rw [remove_zero,mul_zero] at hi
    exact TOField.lt_irrefl _ hi
  · have hs : FinSum.sumC (r248Arity k) f = 𝟘 := by
      have hb := remove_balanced k j _ hA
      unfold balanced at hb
      unfold f
      rw [FinSum.sumC_mul_left,hb,mul_zero]
    obtain ⟨i,hi⟩ := another k j
    have hz := LocalStar.sumC_eq_zero_nonneg _ f hh hs i
    exact ⟨i,hi,hz.symm ▸ TOField.le_refl (f i)⟩

theorem square_floor (x y r : Q) (hr : 𝟘 < r) (h : x*y ≤ 𝟘) :
    (r*x)*(r*x) ≤ (y + -(r*x))*(y + -(r*x)) := by
  have hn := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hr) h
  rw [mul_zero] at hn
  have hp := TOField.sub_nonneg_of_le hn
  rw [zero_add] at hp
  have h2 := TOField.add_le_add (LocalStar.mul_self_nonneg y) (TOField.add_le_add hp hp)
  rw [add_zero,zero_add] at h2
  have gap : (y + -(r*x))*(y + -(r*x)) =
      (r*x)*(r*x) + (y*y + (-(r*(x*y)) + -(r*(x*y)))) := by
    let a := PE.var o
    let b := PE.var TreeN.one
    let c := PE.var TreeN.two
    exact polyCheck_sound (lookup [x,y,r]) (show polyCheck ((b + -(c*a))*(b + -(c*a)))
      ((c*a)*(c*a)+(b*b+(-(c*(a*b)) + -(c*(a*b))))) = true from by decide +kernel)
  rw [gap]
  exact TOField.le_add_of_nonneg_right h2

def floorAmplitude (k : TreeN) (j : Ch k) (A : Coeff) (n : TreeN) : Q :=
  (inv (r249M k) * decay k n) * A j.idx

theorem bound (k : TreeN) (j i : Ch k) (hi : i ≠ j) (A : Coeff) (n : TreeN)
    (hw : A j.idx * remove k j A i.idx ≤ 𝟘) :
    floorAmplitude k j A n * floorAmplitude k j A n ≤
      damp k j A n i.idx * damp k j A n i.idx := by
  have hr : (𝟘 : Q) < inv (r249M k) * decay k n :=
    TOField.mul_pos (TOField.inv_pos (natCast_pos (TreeN.zero_lt_succ _))) (decay_interval k n).1
  have he : damp k j A n i.idx = remove k j A i.idx + -(floorAmplitude k j A n) := by
    have h := residual_read k j i hi (damp k j A n)
    rw [damp_residual,damp_selected] at h
    rw [h,floorAmplitude,mul_assoc,add_assoc,add_neg_cancel,add_zero]
  rw [he]
  exact square_floor _ _ _ hr hw

theorem never_dark (k : TreeN) (j i : Ch k) (hi : i ≠ j) (A : Coeff) (n : TreeN)
    (hw : A j.idx * remove k j A i.idx ≤ 𝟘) (hj : A j.idx ≠ 𝟘) :
    damp k j A n i.idx ≠ 𝟘 := by
  have hn : floorAmplitude k j A n ≠ 𝟘 :=
    TField.mul_ne_zero' (LocalStar.ne_zero_of_pos (TOField.mul_pos
      (TOField.inv_pos (natCast_pos (TreeN.zero_lt_succ _))) (decay_interval k n).1)) hj
  intro he
  have hh := bound k j i hi A n hw
  rw [he,mul_zero] at hh
  exact LocalStar.mul_self_pos hn hh

theorem persistent_competitor (p : N) (k : TreeN) (j : Ch k) (A : Coeff)
    (hA : balanced k A) (hj : A j.idx ≠ 𝟘) :
    ∃ i : Ch k, i ≠ j ∧ ∀ (w : List (Step k)), onlyAt k j A w →
      ∀ n : TreeN, 𝟘 < E p (radiation p k i (finish k A w) (s n)) := by
  obtain ⟨i,hi,hw⟩ := fixed_witness k j A hA
  refine ⟨i,hi,?_⟩
  intro w h n
  obtain ⟨m,he,_⟩ := compress k j A w h
  rw [he,outlet_loss,← ofQ_zero]
  exact ofQ_lt_ofQ (lost_positive k i _ (never_dark k j i hi A m hw hj) n)

theorem split_visit (k : TreeN) (j i : Ch k) (hi : i ≠ j) (A : Coeff)
    (w : List (Step k)) (h : onlyAt k j A w) (hv : visits k i w) :
    ∃ u : List (Step k), onlyAt k j A u ∧ finish k A u i.idx = 𝟘 := by
  induction w generalizing A with
  | nil => exact False.elim hv
  | cons c w ih =>
    obtain ⟨r,n⟩ := c
    rw [onlyAt] at h
    rw [visits] at hv
    rcases hv with he|hu
    · subst r
      exact ⟨[],True.intro,(loss_zero_iff k i A n).mp (h.1 hi)⟩
    · obtain ⟨u,hq,hr⟩ := ih _ h.2 hu
      exact ⟨(r,n)::u,⟨h.1,hq⟩,hr⟩

theorem excluded_direction (k : TreeN) (j : Ch k) (A : Coeff)
    (hA : balanced k A) (hj : A j.idx ≠ 𝟘) :
    ∃ i : Ch k, i ≠ j ∧ ∀ w : List (Step k), onlyAt k j A w → ¬ visits k i w := by
  obtain ⟨i,hi,hw⟩ := fixed_witness k j A hA
  refine ⟨i,hi,?_⟩
  intro w h hv
  obtain ⟨u,hq,hr⟩ := split_visit k j i hi A w h hv
  obtain ⟨n,he,_⟩ := compress k j A u hq
  rw [he] at hr
  exact never_dark k j i hi A n hw hj hr

theorem full_sweep_obstruction (k : TreeN) (j : Ch k) (A : Coeff)
    (hA : balanced k A) (hj : A j.idx ≠ 𝟘)
    (w : List (Step k)) (hv : ∀ i : Ch k, i ≠ j → visits k i w) :
    ¬ onlyAt k j A w := by
  obtain ⟨i,hi,h⟩ := excluded_direction k j A hA hj
  exact fun hw => h w hw (hv i hi)

end CNNA.PaperFLiveCompetitor
