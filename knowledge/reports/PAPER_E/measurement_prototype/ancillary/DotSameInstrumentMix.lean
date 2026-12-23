import DimResponse

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation
open CNNA.PaperEPrototype CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperETracking
namespace CNNA.DotSameInstrumentMix

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "J" => c109Half
local notation "Sum" => SComplex.sumRL
local notation "μ" => CNNA.PaperELag.average
local notation "U" => r173RotationOne

def Dim (K : F) (q : C) : Prop :=
  𝟘 < capacity q ∧ capacity q ≤ 𝟙 ∧ K*P*capacity q ≤ J

theorem finite_limit {I : Type} (l : List I) (f : I → TreeN → F) (a : I → F)
    (h : ∀ i, InL i l → ConvergesTo (f i) (a i)) :
    ConvergesTo (fun n => Sum l (fun i => f i n)) (Sum l a) := by
  induction l with
  | nil => exact omegaRealConverges_constant 𝟘
  | cons i l ih =>
    exact TreeR.converges_add (h i (.inl rfl)) (ih (fun j hj => h j (.inr hj)))

theorem positive_entry {I : Type} (l : List I) (w : I → F)
    (h : 𝟘 < Sum l w) : ∃ i, InL i l ∧ 𝟘 < w i := by
  induction l with
  | nil => exact False.elim (TreeR.lt_irrefl _ h)
  | cons i l ih =>
    change 𝟘 < w i + Sum l w at h
    rcases TreeR.lt_cotrans (w i) h with hi|hr
    · exact ⟨i,.inl rfl,hi⟩
    · have h' := TreeR.add_lt_add_right (-w i) hr
      rw [add_neg_cancel,add_right_comm,add_neg_cancel,zero_add] at h'
      obtain ⟨j,hj,hpos⟩ := ih h'
      exact ⟨j,.inr hj,hpos⟩

theorem sum_positive {I : Type} (l : List I) (f : I → F)
    (h : ∀ i, InL i l → 𝟘 ≤ f i) (j : I) (hj : InL j l) (hp : 𝟘 < f j) :
    𝟘 < Sum l f := by
  induction l with
  | nil => exact False.elim hj
  | cons i l ih =>
    cases hj with
    | inl he =>
      subst j
      have hh := TreeR.add_le_add_left (f i) (SComplex.sumRL_nonneg l (fun a ha => h a (.inr ha)))
      rw [add_zero] at hh
      exact TreeR.lt_of_lt_of_le hp hh
    | inr hj =>
      have hh := TreeR.add_le_add_right (Sum l f) (h i (.inl rfl))
      rw [zero_add] at hh
      exact TreeR.lt_of_lt_of_le (ih (fun a ha => h a (.inr ha)) hj) hh

def mixtureCapacity {I : Type} (l : List I) (w : I → F) (q : I → C) :=
    Sum l (fun i => w i*capacity (q i))

theorem mixture_positive {I : Type} (l : List I) (w : I → F) (q : I → C)
    (h : ∀ i, InL i l → 𝟘 ≤ w i ∧ 𝟘 < capacity (q i)) (hw : Sum l w = 𝟙) :
    𝟘 < mixtureCapacity l w q := by
  obtain ⟨j,hj,hpos⟩ := positive_entry l w (by rw [hw];exact TreeR.zero_lt_one)
  exact sum_positive l _ (fun i hi => CNNA.DotActiveDetector.prod_nonneg (h i hi).1
      (TreeR.le_of_lt (h i hi).2)) j hj (TreeR.mul_pos hpos (h j hj).2)

theorem mixture_mass {I : Type} {p : N} {c : Site} {T R : H p → H p}
    (hh : Native p c U U T R) (g : FFLateralSite) {K : F} (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (l : List I) (w : I → F) (q : I → C)
    (h : ∀ i, InL i l → Dim K (q i)) (arm : Bool) :
    ConvergesTo (fun n => Sum l (fun i => w i*μ (perBlock p g K (q i) arm) n))
      (J*mixtureCapacity l w q) := by
  have hh' := finite_limit l (fun i n => w i*μ (perBlock p g K (q i) arm) n)
    (fun i => w i*(J*capacity (q i))) (fun i hi =>
      TreeR.converges_mul (omegaRealConverges_constant (w i))
        ((dim_response g hh hk hg (h i hi).1 (h i hi).2.1 (h i hi).2.2).2.1 arm))
  unfold mixtureCapacity
  rw [← SComplex.sumRL_mul_left]
  have eq : Sum l (fun i => J*(w i*capacity (q i))) =
      Sum l (fun i => w i*(J*capacity (q i))) := SComplex.sumRL_congr l (fun i _ =>
        mul_left_comm J (w i) _)
  rw [eq]
  exact hh'

theorem no_threshold_cell {p : N} {c : Site} {T R W : H p → H p}
    (hh : Native p c U U T R) (g : FFLateralSite) {K : F} (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    {q : C} (h : Dim K q) {i : Bool} {a n : TreeN} {z : TreeZ}
    (cap : Captures p c q n W z i a) (t r : TreeN) :
    ¬ ∃ x ∈ (snapshot p c g W K q n z t r).used i, 𝟙 < lamp p g x+J*J := by
  rintro ⟨x,hx,hlt⟩
  have hb := (dim_response g hh hk hg h.1 h.2.1 h.2.2).2.2 cap t r x hx
  exact TreeR.not_lt_of_le hb hlt

def bit (x : Bool) : F := if x then 𝟙 else 𝟘

theorem mixture_no_events {I : Type} {p : N} {c : Site} {T R W : H p → H p}
    (hh : Native p c U U T R) (g : FFLateralSite) {K : F} (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (l : List I) (w : I → F) (q : I → C)
    (h : ∀ j, InL j l → Dim K (q j)) (arm : Bool) (a n t r : TreeN) (z : TreeZ)
    (cap : ∀ j, InL j l → Captures p c (q j) n W z arm a)
    (hit : I → Bool)
    (witness : ∀ j, InL j l → hit j = true →
      ∃ x ∈ (snapshot p c g W K (q j) n z t r).used arm, 𝟙 < lamp p g x+J*J) :
    Sum l (fun j => w j*bit (hit j)) = 𝟘 := by
  apply SComplex.sumRL_eq_zero
  intro j hj
  cases hhit : hit j with
  | false => change w j*𝟘 = 𝟘; rw [mul_zero]
  | true => exact False.elim (no_threshold_cell hh g hk hg (h j hj) (cap j hj) t r (witness j hj hhit))

theorem positive_mixture_response {I : Type} {p : N} {c : Site} {T R : H p → H p}
    (hh : Native p c U U T R) (g : FFLateralSite) {K : F} (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (l : List I) (w : I → F) (q : I → C)
    (h : ∀ j, InL j l → 𝟘 ≤ w j ∧ Dim K (q j)) (hw : Sum l w = 𝟙) :
    𝟘 < J*mixtureCapacity l w q ∧
    ∀ arm, ConvergesTo (fun n => Sum l (fun i => w i*μ (perBlock p g K (q i) arm) n))
      (J*mixtureCapacity l w q) := by
  refine ⟨TreeR.mul_pos c109_half_pos (mixture_positive l w q (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩) hw),
    fun arm => mixture_mass hh g hk hg l w q (fun j hj => (h j hj).2) arm⟩

theorem mixture_hidden_capture {I : Type} {p : N} {c : Site} {T R : H p → H p}
    (hh : Native p c U U T R) (g : FFLateralSite) {K : F} (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (l : List I) (w : I → F) (q : I → C) (h : ∀ j, InL j l → Dim K (q j))
    (W : I → H p → H p) (a t r : I → TreeN) (z : I → TreeZ) (n : TreeN) (arm : Bool)
    (cap : ∀ j, InL j l → Captures p c (q j) n (W j) (z j) arm (a j))
    (hit : I → Bool)
    (witness : ∀ j, InL j l → hit j = true →
      ∃ x ∈ (snapshot p c g (W j) K (q j) n (z j) (t j) (r j)).used arm,
      𝟙 < lamp p g x+J*J) :
    Sum l (fun j => w j*bit (hit j)) = 𝟘 := by
  apply SComplex.sumRL_eq_zero
  intro j hj
  cases hhit : hit j with
  | false => change w j*𝟘 = 𝟘; rw [mul_zero]
  | true => exact False.elim (no_threshold_cell hh g hk hg (h j hj) (cap j hj) (t j) (r j) (witness j hj hhit))

theorem mixture_two_counts {I : Type} {p : N} {c : Site} {T R W : H p → H p}
    (hh : Native p c U U T R) (g : FFLateralSite) {K : F} (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (l : List I) (w : I → F) (q : I → C)
    (h : ∀ j, InL j l → 𝟘 ≤ w j ∧ Dim K (q j)) (hw : Sum l w = 𝟙)
    (a t r : Bool → TreeN) (n : TreeN) (z : TreeZ)
    (cap : ∀ arm j, InL j l → Captures p c (q j) n W z arm (a arm))
    (hit : Bool → I → Bool)
    (witness : ∀ arm j, InL j l → hit arm j = true →
      ∃ x ∈ (snapshot p c g W K (q j) n z (t arm) (r arm)).used arm,
      𝟙 < lamp p g x+J*J) :
    (Sum l (fun j => w j*bit (hit false j))+Sum l (fun j => w j*bit (hit true j))) ≠ mixtureCapacity l w q := by
  have hh' (arm : Bool) := mixture_no_events hh g hk hg l w q (fun j hj => (h j hj).2)
    arm (a arm) n (t arm) (r arm) z (cap arm) (hit arm) (witness arm)
  rw [hh' false,hh' true,zero_add]
  intro e
  have hpos := mixture_positive l w q (fun j hj => ⟨(h j hj).1,(h j hj).2.1⟩) hw
  rw [← e] at hpos
  exact TreeR.lt_irrefl _ hpos

end CNNA.DotSameInstrumentMix
