import Phase3_0165.GenesisFlagArityTail

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "J" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "C" => omegaHaarCompletion_commutator
local notation "F" => TreeR.ofQ
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ

def ffShiftedResponse (o : N) (A : H o → H o) (t : TreeR QStar) (x : H o) : H o :=
  J o (A x) (S o t x)

private theorem ffShiftCancelCert : polyCheck
    ((PE.var z+PE.var (s z))+ -(PE.var (s (s z))+PE.var (s z)))
    (PE.var z + -(PE.var (s (s z)))) = true := by decide +kernel

theorem ff_spectral_shift_cancel (o : N) (A K : H o → H o) (t : TreeR QStar) (x : H o) :
    D o (ffShiftedResponse o K t x) (ffShiftedResponse o A t x) = D o (K x) (A x) := by
  apply omegaHaarCompletion_pair_ext o
  intro w
  unfold ffShiftedResponse
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (ρ := lookup [B o w (K x), B o w (S o t x), B o w (A x)]) ffShiftCancelCert

theorem ff_spectral_regional_resolvent_identity (o : N) (p : OmegaHaarAnchorIndex)
    (A K U V : H o → H o) (t : TreeR QStar)
    (hU : ∀ x, U (ffShiftedResponse o A t x) = x)
    (hV : ∀ x, ffShiftedResponse o K t (V x) = x)
    (hd : ∀ x y, U (D o x y) = D o (U x) (U y)) (x : H o) :
    D o (P o p (U (P o p x))) (P o p (V (P o p x))) =
      P o p (U (D o (K (V (P o p x))) (A (V (P o p x))))) := by
  rw [← omegaHaarCompletion_reminimize_difference]
  rw [← ff_spectral_shift_cancel o A K t (V (P o p x)),hd,hV,hU]

def ffCrossEnergyOperator (o : N) (a d : OmegaHaarAnchorIndex) (x : H o) : H o :=
  omegaHaarCompletion_neg o (C o a d (C o a d x))

theorem ff_spectral_cross_paired (o : N) (a d : OmegaHaarAnchorIndex) (x y : H o) :
    B o x (ffCrossEnergyOperator o a d y) = B o (C o a d x) (C o a d y) := by
  unfold ffCrossEnergyOperator
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_commutator_skew o a d x (C o a d y)]

def ffAngleEnergyQ (l : QStar) : QStar := (𝟙 + -l)*l

theorem ff_spectral_cross_mode (o : N) (a d : OmegaHaarAnchorIndex) (l : QStar) (x : H o)
    (h : OmegaHaarAngleMode o a d (F l) x) :
    ffCrossEnergyOperator o a d x = S o (F (ffAngleEnergyQ l)) x := by
  unfold ffCrossEnergyOperator ffAngleEnergyQ
  rw [omegaHaarAngleMode_commutator_square o a d (F l) x h]
  apply omegaHaarCompletion_pair_ext o
  intro w
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,neg_mul,neg_neg,TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one]

def ffSpectralFilterQ (t g : QStar) : QStar := t * inv (g+t)

theorem ff_spectral_rational_shifted_mode (o : N) (a d : OmegaHaarAnchorIndex)
    (l t : QStar) (x : H o)
    (hn : ffAngleEnergyQ l+t ≠ 𝟘)
    (h : ∀ r : QStar, OmegaHaarAngleMode o a d (F l) (S o (F r) x)) :
    ffShiftedResponse o (ffCrossEnergyOperator o a d) (F t)
      (S o (F (ffSpectralFilterQ t (ffAngleEnergyQ l))) x) = S o (F t) x := by
  unfold ffShiftedResponse
  rw [ff_spectral_cross_mode o a d l _ (h _),omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_scale_mul,← omegaHaarCompletion_scale_add_scalar,
    ← right_distrib,← TreeR.ofQ_add,← TreeR.ofQ_mul]
  have hs : (ffAngleEnergyQ l+t)*ffSpectralFilterQ t (ffAngleEnergyQ l) = t := by
    unfold ffSpectralFilterQ
    rw [mul_left_comm,mul_inv_cancel' hn,mul_one]
  rw [hs]

theorem ff_spectral_angle_mode_scale (o : N) (a d : OmegaHaarAnchorIndex)
    (g r : TreeR QStar) (x : H o) (h : OmegaHaarAngleMode o a d g x) :
    OmegaHaarAngleMode o a d g (S o r x) := by
  constructor
  · rw [omegaHaarCompletion_reminimize_scale,h.1]
  · have hh := h.2
    unfold omegaHaarAngle at hh ⊢
    rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,hh,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm r g]

theorem ff_spectral_actual_haar_read (o : N) (b d : TreeN) (hb : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (t : QStar)
    (hn : ffAngleEnergyQ (r249Lambda b d TreeN.one)+t ≠ 𝟘) :
    let a := r249Base o b
    let e := r249Deep o b d [c]
    let x := r249Eta o b [c]
    let l := r249Lambda b d TreeN.one
    let y := S o (F (ffSpectralFilterQ t (ffAngleEnergyQ l))) x
    ffShiftedResponse o (ffCrossEnergyOperator o a e) (F t) y = S o (F t) x ∧
      B o x (P o a y) = F (ffSpectralFilterQ t (ffAngleEnergyQ l)) := by
  dsimp only
  have hm := r249_eta_angleMode o b d hb [c]
  have hu := p3cy_adjacent_angle_unit o b c
  rw [← omegaHaarCompletion_pair_self] at hu
  constructor
  · exact ff_spectral_rational_shifted_mode o _ _ _ _ _ hn (fun r => ff_spectral_angle_mode_scale o _ _ _ _ _ hm)
  · rw [omegaHaarCompletion_reminimize_scale,r249_eta_fixed,omegaHaarCompletion_pair_scale_right,hu,mul_one]

private def ffQTwo : QStar := 𝟙+𝟙

theorem ff_spectral_filter_bounds (t g : QStar) (ht : 𝟘 < t) (hg : 𝟘 ≤ g) :
    let k := ffSpectralFilterQ t g
    𝟘 ≤ k ∧ k ≤ 𝟙 ∧
      (g ≤ t → 𝟙 ≤ ffQTwo*k) ∧ (t ≤ g → ffQTwo*k ≤ 𝟙) := by
  dsimp only
  have hp := TOField.lt_of_le_of_lt hg (by
    have hh := TOField.add_lt_add_left g ht
    rw [add_zero] at hh
    exact hh)
  have he := LocalStar.ne_zero_of_pos hp
  have hi := TOField.le_of_lt (TOField.inv_pos hp)
  have hunit := mul_inv_cancel' he
  refine ⟨TOField.mul_nonneg (TOField.le_of_lt ht) hi,?_,?_,?_⟩
  · have hh := TOField.add_le_add_right t hg
    rw [zero_add] at hh
    unfold ffSpectralFilterQ
    rw [← hunit]
    exact TOField.mul_le_mul_of_nonneg_right hi hh
  · intro h
    have hh := TOField.add_le_add_right t h
    have hm := TOField.mul_le_mul_of_nonneg_right hi hh
    rw [hunit] at hm
    unfold ffQTwo ffSpectralFilterQ
    rw [← mul_assoc,right_distrib,one_mul]
    exact hm
  · intro h
    have hh := TOField.add_le_add_right t h
    have hm := TOField.mul_le_mul_of_nonneg_right hi hh
    rw [hunit] at hm
    unfold ffQTwo ffSpectralFilterQ
    rw [← mul_assoc,right_distrib,one_mul]
    exact hm

def ffBandSum (f : QStar × QStar → QStar) : List (QStar × QStar) → QStar
  | [] => 𝟘
  | a::r => f a + ffBandSum f r

private theorem ffBandMono (l : List (QStar × QStar)) (f g : QStar × QStar → QStar) :
    (∀ a, a ∈ l → f a ≤ g a) → ffBandSum f l ≤ ffBandSum g l := by
  induction l with
  | nil => exact fun _ => TOField.le_refl _
  | cons a r ih =>
    intro h
    exact TOField.le_trans (TOField.add_le_add_right (ffBandSum f r) (h a (List.mem_cons_self)))
      (TOField.add_le_add_left (g a) (ih (fun w hw => h w (List.mem_cons_of_mem _ hw))))

private theorem ffBandScale (l : List (QStar × QStar)) (f : QStar × QStar → QStar) (k : QStar) :
    ffBandSum (fun a => k*f a) l = k*ffBandSum f l := by
  induction l with
  | nil => exact (mul_zero _).symm
  | cons a r ih =>
    change k*f a + ffBandSum (fun a => k*f a) r = k*(f a+ffBandSum f r)
    rw [ih,left_distrib]

private theorem ffBandZero (l : List (QStar × QStar)) : ffBandSum (fun _ => 𝟘) l = 𝟘 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 𝟘 + ffBandSum (fun _ => 𝟘) l = 𝟘
    rw [ih,zero_add]

theorem ff_spectral_finite_band (t : QStar) (ht : 𝟘 < t) (lo hi : List (QStar × QStar))
    (hl : ∀ a ∈ lo, 𝟘 ≤ a.1 ∧ 𝟘 ≤ a.2 ∧ a.2 ≤ t)
    (hh : ∀ a ∈ hi, 𝟘 ≤ a.1 ∧ t ≤ a.2)
    (hu : ffBandSum Prod.fst lo + ffBandSum Prod.fst hi = 𝟙) :
    let w := ffBandSum Prod.fst lo
    let r := ffBandSum (fun a => a.1 * ffSpectralFilterQ t a.2) lo +
      ffBandSum (fun a => a.1 * ffSpectralFilterQ t a.2) hi
    w ≤ ffQTwo*r ∧ ffQTwo*r ≤ w+𝟙 := by
  dsimp only
  let f : QStar × QStar → QStar := fun a => a.1 * ffSpectralFilterQ t a.2
  let g : QStar × QStar → QStar := fun a => ffQTwo*f a
  have hc : (𝟘 : QStar) ≤ ffQTwo := by
    have hh := TOField.add_le_add_right (𝟙 : QStar) (TOField.le_of_lt TOField.zero_lt_one)
    rw [zero_add] at hh
    exact TOField.le_trans (TOField.le_of_lt TOField.zero_lt_one) hh
  have hgl : ffBandSum Prod.fst lo ≤ ffBandSum g lo := by
    apply ffBandMono
    intro a ha
    obtain ⟨ha0,hg0,hgt⟩ := hl a ha
    have hm := TOField.mul_le_mul_of_nonneg_left ha0 ((ff_spectral_filter_bounds t a.2 ht hg0).2.2.1 hgt)
    rw [mul_one,mul_left_comm a.1 ffQTwo] at hm
    exact hm
  have hgu : ffBandSum g lo ≤ ffQTwo*ffBandSum Prod.fst lo := by
    rw [← ffBandScale]
    apply ffBandMono
    intro a ha
    unfold g f
    rw [← mul_assoc]
    have hm := TOField.mul_le_mul_of_nonneg_left
      (TOField.mul_nonneg hc (hl a ha).1)
      (ff_spectral_filter_bounds t a.2 ht (hl a ha).2.1).2.1
    rw [mul_one] at hm
    exact hm
  have hhi : ffBandSum g hi ≤ ffBandSum Prod.fst hi := by
    apply ffBandMono
    intro a ha
    have hh0 := hh a ha
    have hz := TOField.le_trans (TOField.le_of_lt ht) hh0.2
    have hm := TOField.mul_le_mul_of_nonneg_left hh0.1
      ((ff_spectral_filter_bounds t a.2 ht hz).2.2.2 hh0.2)
    rw [mul_one] at hm
    unfold g f
    rw [mul_left_comm]
    exact hm
  have hhi0 : 𝟘 ≤ ffBandSum g hi := by
    rw [← ffBandZero hi]
    apply ffBandMono
    intro a ha
    have hh0 := hh a ha
    have hz := TOField.le_trans (TOField.le_of_lt ht) hh0.2
    exact TOField.mul_nonneg hc
      (TOField.mul_nonneg hh0.1 (ff_spectral_filter_bounds t a.2 ht hz).1)
  change ffBandSum Prod.fst lo ≤ ffQTwo*(ffBandSum f lo+ffBandSum f hi) ∧
    ffQTwo*(ffBandSum f lo+ffBandSum f hi) ≤ ffBandSum Prod.fst lo+𝟙
  rw [left_distrib,← ffBandScale,← ffBandScale]
  constructor
  · have h := TOField.add_le_add_left (ffBandSum g lo) hhi0
    rw [add_zero] at h
    exact TOField.le_trans hgl h
  · have h := TOField.le_trans (TOField.add_le_add_right (ffBandSum g hi) hgu)
      (TOField.add_le_add_left (ffQTwo*ffBandSum Prod.fst lo) hhi)
    unfold ffQTwo at h
    rw [right_distrib,one_mul,add_assoc,hu] at h
    exact h

def ffStaticWitnessBoundary (t m : QStar) : QStar := 𝟙 + -inv (ffQTwo+t*m)

theorem ff_spectral_static_independent (m n : QStar) :
    ffStaticWitnessBoundary 𝟘 m = ffStaticWitnessBoundary 𝟘 n := by
  unfold ffStaticWitnessBoundary
  simp only [zero_mul,add_zero]

private theorem ffSpecAddCancel (a x y : QStar) (h : a+x=a+y) : x=y := by
  have hh := congrArg (fun r : QStar => -a+r) h
  change -a+(a+x) = -a+(a+y) at hh
  simp only [← add_assoc,neg_add_cancel,zero_add] at hh
  exact hh

theorem ff_spectral_static_not_shifted (t m n : QStar) (ht : 𝟘 < t)
    (hm : 𝟘 ≤ m) (hn : 𝟘 ≤ n) (hne : m ≠ n) :
    ffStaticWitnessBoundary t m ≠ ffStaticWitnessBoundary t n := by
  intro h
  have hp : (𝟘 : QStar) < ffQTwo := by
    have hh := TOField.lt_add_of_pos_right (x := (𝟙 : QStar)) TOField.zero_lt_one
    exact TOField.lt_trans TOField.zero_lt_one hh
  have ha (a : QStar) (ha : 𝟘 ≤ a) : ffQTwo+t*a ≠ 𝟘 := by
    apply LocalStar.ne_zero_of_pos
    have hh := TOField.add_le_add_left ffQTwo (TOField.mul_nonneg (TOField.le_of_lt ht) ha)
    rw [add_zero] at hh
    exact TOField.lt_of_lt_of_le hp hh
  unfold ffStaticWitnessBoundary at h
  have he := congrArg (fun r : QStar => -r) (ffSpecAddCancel _ _ _ h)
  change -(-inv (ffQTwo+t*m)) = -(-inv (ffQTwo+t*n)) at he
  rw [neg_neg,neg_neg] at he
  have hf := congrArg (fun r : QStar => inv r) he
  change inv (inv (ffQTwo+t*m)) = inv (inv (ffQTwo+t*n)) at hf
  rw [inv_inv' (ha m hm),inv_inv' (ha n hn)] at hf
  have heq := congrArg (fun r : QStar => inv t*r) (ffSpecAddCancel _ _ _ hf)
  change inv t*(t*m) = inv t*(t*n) at heq
  simp only [← mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos ht),one_mul] at heq
  exact hne heq

theorem ff_spectral_actual_positive_haar (o : N) (b d : TreeN) (hb : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (t : QStar) (ht : 𝟘 < t) :
    let a := r249Base o b
    let e := r249Deep o b d [c]
    let x := r249Eta o b [c]
    let g := ffAngleEnergyQ (r249Lambda b d TreeN.one)
    let y := S o (F (ffSpectralFilterQ t g)) x
    ffShiftedResponse o (ffCrossEnergyOperator o a e) (F t) y = S o (F t) x ∧
      B o x (P o a y) = F (ffSpectralFilterQ t g) := by
  apply ff_spectral_actual_haar_read o b d hb c t
  apply LocalStar.ne_zero_of_pos
  let l := r249Lambda b d TreeN.one
  have hl := r249C_lambda_lt_one b d hb TreeN.one
  have hs := TOField.add_lt_add_left (-l) hl
  change -l+l < -l+𝟙 at hs
  rw [neg_add_cancel,add_comm] at hs
  have hn : 𝟘 ≤ ffAngleEnergyQ l :=
    TOField.mul_nonneg (TOField.le_of_lt hs) (r249C_lambda_nonneg b d hb TreeN.one)
  have he := TOField.add_lt_add_left (ffAngleEnergyQ l) ht
  rw [add_zero] at he
  exact TOField.lt_of_le_of_lt hn he

theorem ff_spectral_binary_flag_read (o : N) (c : Child (r248Arity z)) (t : QStar) (ht : 𝟘 < t) :
    let v := omegaStep z o c.idx
    let x := r249Eta o z [c]
    let g := ffAngleEnergyQ (r249Lambda z (s z) TreeN.one)
    let y := S o (F (ffSpectralFilterQ t g)) x
    ffShiftedResponse o (fun w => omegaHaarCompletion_neg o
        (ffFlagComm o o v z (s z) (ffFlagComm o o v z (s z) w))) (F t) y = S o (F t) x ∧
      B o x (P o ⟨o,z⟩ y) = F (ffSpectralFilterQ t g) := by
  dsimp only
  let v := omegaStep z o c.idx
  have he : OmegaHaarAnchorLE ⟨v,z⟩ ⟨o,z⟩ := p3gp_anchor_le o z c.idx c.lt
  have hc : (fun w => omegaHaarCompletion_neg o
      (ffFlagComm o o v z (s z) (ffFlagComm o o v z (s z) w))) =
      ffCrossEnergyOperator o (r249Base o z) (r249Deep o z (s z) [c]) := by
    funext w
    unfold ffCrossEnergyOperator
    rw [ff_flag_base_cross o o v he,ff_flag_base_cross o o v he]
    rfl
  change ffShiftedResponse o (fun w => omegaHaarCompletion_neg o
      (ffFlagComm o o v z (s z) (ffFlagComm o o v z (s z) w))) (F t) _ = _ ∧ _
  rw [hc]
  exact ff_spectral_actual_positive_haar o z (s z) (TreeN.le_of_lt (TreeN.lt_succ_self z)) c t ht

theorem ff_spectral_static_witness_interior (t m : QStar) (h : ffQTwo+t*m ≠ 𝟘) :
    let y := inv (ffQTwo+t*m)
    (ffQTwo+t*m)*y = 𝟙 ∧ 𝟙 + -y = ffStaticWitnessBoundary t m :=
  ⟨mul_inv_cancel' h,rfl⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_spectral_shift_cancel
#print axioms LocalStar.Rootless.ff_spectral_regional_resolvent_identity
#print axioms LocalStar.Rootless.ff_spectral_cross_paired
#print axioms LocalStar.Rootless.ff_spectral_cross_mode
#print axioms LocalStar.Rootless.ff_spectral_rational_shifted_mode
#print axioms LocalStar.Rootless.ff_spectral_angle_mode_scale
#print axioms LocalStar.Rootless.ff_spectral_actual_haar_read

#print axioms LocalStar.Rootless.ff_spectral_filter_bounds
#print axioms LocalStar.Rootless.ff_spectral_finite_band

#print axioms LocalStar.Rootless.ff_spectral_static_independent
#print axioms LocalStar.Rootless.ff_spectral_static_not_shifted
#print axioms LocalStar.Rootless.ff_spectral_actual_positive_haar

#print axioms LocalStar.Rootless.ff_spectral_binary_flag_read
#print axioms LocalStar.Rootless.ff_spectral_static_witness_interior
