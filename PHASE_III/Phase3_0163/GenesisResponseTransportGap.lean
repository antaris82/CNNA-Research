import Phase3_0145.ChannelStep

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "J" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => (fun z : TreeZ => p3selTransport (-TreeZ.oneZ) (O z))
local notation "W" => R248Word TreeN.zero
local notation "c" => p3daBinaryChild
local notation "e" => p3daBinaryMode
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar

private theorem gap_spine_injective (a b : TreeN) (w : W)
    (h : p3ppSpine a w = p3ppSpine b w) : a = b := by
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => rfl
      | cons x b =>
        cases x
        exact (p3cs_spine_ne b w h).elim
    | cons x a ih =>
      cases x
      cases b with
      | nil => exact (p3cs_spine_ne a w h.symm).elim
      | cons y b =>
        cases y
        change p3ppSpine (s a) w = p3ppSpine (s b) w at h
        rw [p3cs_spine_succ,p3cs_spine_succ] at h
        exact congrArg s (ih b (List.cons.inj h).2)

def ffGapMode (z : TreeZ) (n : TreeN) : H (O z) :=
    e (O z) (p3ppSpine n [])

local notation "E" => ffGapMode

theorem ff_gap_mode_step (z : TreeZ) (n : TreeN) :
    U z (E z n) = E z (s n) := by
    unfold ffGapMode
    apply p3cs_mode_transport
    obtain ⟨t,ht⟩ := p3cs_spine_root (O z) n [] z rfl
    change omegaTranslate TreeN.zero (-(-TreeZ.oneZ))
      (omegaSelectedWordNode TreeN.zero (O z) (p3ppSpine n [])) =
      omegaSelectedWordNode TreeN.zero (O z) (p3ppSpine (s n) [])
    rw [neg_neg,p3cs_spine_succ,omegaSelectedWordNode_cons,ht]
    rfl

theorem ff_gap_mode_unit (z : TreeZ) (n : TreeN) : B (O z) (E z n) (E z n) = 𝟙 :=
    p3da_binary_mode_unit _ _

theorem ff_gap_mode_orth (z : TreeZ) {j k : TreeN} (h : j ≠ k) : B (O z) (E z j) (E z k) = 𝟘 := by
    apply p3da_binary_mode_orth
    intro he
    exact h (gap_spine_injective _ _ [] he)

def ffGapBox (z : TreeZ) (j : TreeN) : TreeN → H (O z)
    | [] => Z (O z)
    | _::n => J (O z) (ffGapBox z j n) (E z (j+n))

local notation "X" => ffGapBox
local notation "count" => (fun n : TreeN => TreeR.ofQ (natCast n : QStar))

private theorem ff_gap_box_cut (z : TreeZ) (j n k : TreeN) (h : TreeN.PathLT k j ∨ TreeN.PathLE (j+n) k) :
    B (O z) (E z k) (X z j n) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right _ _
    | cons cN n ih =>
      cases cN
      have ht : TreeN.PathLT (j+n) (j+s n) := TreeN.add_lt_add_left j (TreeN.lt_succ_self n)
      have h' : TreeN.PathLT k j ∨ TreeN.PathLE (j+n) k :=
        h.elim Or.inl (fun hk => Or.inr (TreeN.le_trans (TreeN.le_of_lt ht) hk))
      have hn : k ≠ j+n := h.elim
        (fun hk => TreeN.ne_of_lt (TreeN.lt_of_lt_of_le hk (TreeN.le_add j n)))
        (fun hk => Ne.symm (TreeN.ne_of_lt (TreeN.lt_of_lt_of_le ht hk)))
      change B (O z) (E z k) (J (O z) (X z j n) (E z (j+n))) = 𝟘
      rw [omegaHaarCompletion_pair_add_right,ih h',ff_gap_mode_orth z hn,add_zero]

private theorem ff_gap_box_box_off (z : TreeZ) (j n k m : TreeN) (h : TreeN.PathLE (j+n) k) :
    B (O z) (X z j n) (X z k m) = 𝟘 := by
    induction m with
    | nil => exact omegaHaarCompletion_pair_zero_right _ _
    | cons cN m ih =>
      cases cN
      change B (O z) (X z j n) (J (O z) (X z k m) (E z (k+m))) = 𝟘
      have hh := ff_gap_box_cut z j n (k+m) (Or.inr (TreeN.le_trans h (TreeN.le_add k m)))
      rw [omegaHaarCompletion_pair_add_right,ih,omegaHaarCompletion_pair_comm _ (X z j n) (E z (k+m)),hh,add_zero]

theorem ff_gap_box_energy (z : TreeZ) (j n : TreeN) :
    B (O z) (X z j n) (X z j n) = count n := by
    induction n with
    | nil =>
      change B (O z) (Z (O z)) (Z (O z)) = TreeR.ofQ (𝟘 : QStar)
      rw [omegaHaarCompletion_pair_zero_right,TreeR.ofQ_zero]
    | cons cN n ih =>
      cases cN
      have hz := ff_gap_box_cut z j n (j+n) (Or.inr (TreeN.le_refl _))
      have hz' : B (O z) (X z j n) (E z (j+n)) = 𝟘 :=
        (omegaHaarCompletion_pair_comm (O z) _ _).trans hz
      change B (O z) (J (O z) (X z j n) (E z (j+n))) (J (O z) (X z j n) (E z (j+n))) = count (s n)
      simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        ih,hz,hz',ff_gap_mode_unit,add_zero,zero_add]
      change count n + 𝟙 = count (s n)
      change count n + 𝟙 = TreeR.ofQ ((𝟙 : QStar) + natCast n)
      rw [TreeR.ofQ_add,TreeR.ofQ_one,add_comm]

private theorem gap_unit_shift_zero (z : TreeZ) : U z (Z (O z)) = Z (O z) := by
    calc
      _ = U z (omegaHaarCompletion_scale (O z) 𝟘 (E z TreeN.zero)) :=
        congrArg (U z) (omegaHaarCompletion_scale_zero (O z) (E z TreeN.zero)).symm
      _ = _ := by
        change p3selTransport (-TreeZ.oneZ) (O z) (omegaHaarCompletion_scale (O z) 𝟘 (E z TreeN.zero)) = _
        rw [p3sel_transport_scale,omegaHaarCompletion_scale_zero]

theorem ff_gap_box_step (z : TreeZ) (j n : TreeN) : U z (X z j n) = X z (s j) n := by
    induction n with
    | nil => exact gap_unit_shift_zero z
    | cons cN n ih =>
      cases cN
      change p3selTransport (-TreeZ.oneZ) (O z) (J (O z) (X z j n) (E z (j+n))) = J (O z) (X z (s j) n) (E z (s j+n))
      have he := ff_gap_mode_step z (j+n)
      change p3selTransport (-TreeZ.oneZ) (O z) (E z (j+n)) = E z (s j+n) at he
      change p3selTransport (-TreeZ.oneZ) (O z) (X z j n) = X z (s j) n at ih
      rw [p3sel_transport_add,ih,he]


private theorem gap_four_terms (a b x d : R) :
    (a+b) + -(x+d) = ((a + -x) + b) + -d := by
    rw [neg_add,← add_assoc,add_right_comm a b (-x)]

private theorem ff_gap_box_telescope (z : TreeZ) (v : H (O z)) (j n : TreeN) :
    B (O z) v (X z (s j) n) + -B (O z) v (X z j n) =
      B (O z) v (E z (j+n)) + -B (O z) v (E z j) := by
    induction n with
    | nil =>
      rw [show j + ([] : TreeN) = j from TreeN.add_zero j]
      change B (O z) v (Z (O z)) + -B (O z) v (Z (O z)) =
        B (O z) v (E z j) + -B (O z) v (E z j)
      rw [omegaHaarCompletion_pair_zero_right,add_neg_cancel,add_neg_cancel]
    | cons cN n ih =>
      cases cN
      change B (O z) v (J (O z) (X z (s j) n) (E z (s j+n))) +
        -B (O z) v (J (O z) (X z j n) (E z (j+n))) = _
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,gap_four_terms,ih]
      let a := B (O z) v (E z (j+n))
      let b := B (O z) v (E z (s j+n))
      have hc : ((a + -B (O z) v (E z j)) + b) + -a = b + -B (O z) v (E z j) := by
        calc
          _ = ((a + b) + -a) + -B (O z) v (E z j) := by
              simp only [add_assoc,add_comm,add_left_comm]
          _ = _ := by rw [add_right_comm a b (-a),add_neg_cancel,zero_add]
      rw [hc]
      dsimp only [b]
      have h : s j+n = j+s n := (TreeN.add_succ j n).symm
      exact congrArg (fun t : TreeN => B (O z) v (E z t) + -B (O z) v (E z j)) h

theorem ff_gap_box_defect (z : TreeZ) (j n : TreeN) :
    D (O z) (U z (X z j n)) (X z j n) = D (O z) (E z (j+n)) (E z j) := by
    apply omegaHaarCompletion_pair_ext (O z)
    intro w
    rw [ff_gap_box_step,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
    exact ff_gap_box_telescope z w j n

private theorem gap_difference_pair_energy (z : TreeZ) (x y : H (O z))
    (h : B (O z) x y = 𝟘) :
    B (O z) (D (O z) x y) (D (O z) x y) = B (O z) x x + B (O z) y y := by
    have h' := (omegaHaarCompletion_pair_comm (O z) y x).trans h
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      h,h',neg_zero,add_zero,zero_add,neg_neg]

def ffGapSignedBox (z : TreeZ) (n : TreeN) : H (O z) :=
    D (O z) (X z TreeN.zero n) (X z (s n) n)

def ffGapDefect (z : TreeZ) (x : H (O z)) : H (O z) :=
    D (O z) (U z x) x

theorem ff_gap_signed_box_energy (z : TreeZ) (n : TreeN) :
    B (O z) (ffGapSignedBox z n) (ffGapSignedBox z n) = count n + count n := by
    unfold ffGapSignedBox
    rw [gap_difference_pair_energy z _ _ (ff_gap_box_box_off z TreeN.zero n (s n) n (TreeN.le_of_lt (TreeN.lt_succ_self n))),
      ff_gap_box_energy,ff_gap_box_energy]

private theorem gap_fixed_box_pair (z : TreeZ) (w : H (O z)) (hw : U z w = w)
    (j n : TreeN) : B (O z) w (X z j n) = B (O z) w (X z TreeN.zero n) := by
    induction j with
    | nil => rfl
    | cons cN j ih =>
      cases cN
      have h := p3sel_transport_pair (-TreeZ.oneZ) (O z) w (X z j n)
      change B (O z) (U z w) (U z (X z j n)) = B (O z) w (X z j n) at h
      rw [hw,ff_gap_box_step] at h
      exact h.trans ih

theorem ff_gap_signed_box_orth_fixed (z : TreeZ) (w : H (O z)) (hw : U z w = w) (n : TreeN) :
    B (O z) w (ffGapSignedBox z n) = 𝟘 := by
    rw [ffGapSignedBox,omegaHaarCompletion_pair_difference_right,
      gap_fixed_box_pair z w hw (s n) n,add_neg_cancel]

private theorem gap_defect_difference (z : TreeZ) (x y : H (O z)) :
    ffGapDefect z (D (O z) x y) = D (O z) (ffGapDefect z x) (ffGapDefect z y) := by
    have ht := p3cs_transport_diff (-TreeZ.oneZ) (O z) x y
    change U z (D (O z) x y) = D (O z) (U z x) (U z y) at ht
    unfold ffGapDefect
    rw [ht]
    apply omegaHaarCompletion_pair_ext (O z)
    intro w
    simp only [omegaHaarCompletion_pair_difference_right, neg_add, neg_neg, add_assoc,
      add_comm,add_left_comm]

theorem ff_gap_signed_box_defect_boundary (z : TreeZ) (n : TreeN) :
    ffGapDefect z (ffGapSignedBox z n) =
      D (O z) (D (O z) (E z n) (E z TreeN.zero)) (D (O z) (E z (s n+n)) (E z (s n))) := by
    have h₀ : ffGapDefect z (X z TreeN.zero n) = D (O z) (E z n) (E z TreeN.zero) := by
      exact ff_gap_box_defect z TreeN.zero n
    have h₁ : ffGapDefect z (X z (s n) n) =
      D (O z) (E z (s n+n)) (E z (s n)) := ff_gap_box_defect z (s n) n
    rw [ffGapSignedBox,gap_defect_difference,h₀,h₁]

theorem ff_gap_signed_box_defect_energy (z : TreeZ) (n : TreeN) (hn : TreeN.PathLT TreeN.zero n) :
    B (O z) (ffGapDefect z (ffGapSignedBox z n)) (ffGapDefect z (ffGapSignedBox z n)) =
      (𝟙 + 𝟙 : R) + (𝟙 + 𝟙) := by
    let x := D (O z) (E z n) (E z TreeN.zero)
    let y := D (O z) (E z (s n+n)) (E z (s n))
    have hxy : B (O z) x y = 𝟘 := by
      dsimp only [x,y]
      simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        ff_gap_mode_orth z (TreeN.ne_of_lt (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self n) (TreeN.le_add (s n) n))),ff_gap_mode_orth z (TreeN.ne_of_lt (TreeN.lt_succ_self n)),
        ff_gap_mode_orth z (TreeN.ne_of_lt (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ n) (TreeN.le_add (s n) n))),ff_gap_mode_orth z (TreeN.ne_of_lt (TreeN.zero_lt_succ n)),
        neg_zero,add_zero]
    have hx : B (O z) x x = 𝟙 + 𝟙 := by
      exact (gap_difference_pair_energy z _ _ (ff_gap_mode_orth z (Ne.symm (TreeN.ne_of_lt hn)))).trans
        (by rw [ff_gap_mode_unit,ff_gap_mode_unit])
    have hy : B (O z) y y = 𝟙 + 𝟙 := by
      exact (gap_difference_pair_energy z _ _ (ff_gap_mode_orth z (Ne.symm (TreeN.ne_of_lt (TreeN.lt_add_of_pos (m := s n) hn))))).trans
        (by rw [ff_gap_mode_unit,ff_gap_mode_unit])
    have h := ff_gap_signed_box_defect_boundary z n
    change ffGapDefect z (ffGapSignedBox z n) = D (O z) x y at h
    rw [h,gap_difference_pair_energy z x y hxy,hx,hy]

private theorem gap_q_mul_strict {a b d : QStar} (hd : 𝟘 < d) (h : a < b) : d*a < d*b := by
    apply lt_of_le_of_ne (mul_le_mul_of_nonneg_left (le_of_lt hd) (le_of_lt h))
    intro he
    exact (ne_of_lt h) (TField.mul_left_cancel' (ne_zero_of_pos hd) he)

theorem ff_gap_transport_no_positive_rational_bound (z : TreeZ) (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ x : H (O z), (∀ w, U z w = w → B (O z) w x = 𝟘) ∧
       B (O z) (ffGapDefect z x) (ffGapDefect z x) < TreeR.ofQ δ * B (O z) x x := by
    let four : QStar := (𝟙 + 𝟙) + (𝟙 + 𝟙)
    let k := archBound (four*inv δ)
    have h : four*inv δ < (natCast (s k) : QStar) :=
      lt_of_le_of_lt (le_archBound (four*inv δ)) (natCast_lt (TreeN.lt_succ_self _))
    have hm := gap_q_mul_strict hδ h
    rw [mul_left_comm δ four, mul_inv_cancel' (ne_zero_of_pos hδ),mul_one] at hm
    refine ⟨ffGapSignedBox z (s k),fun w hw => ff_gap_signed_box_orth_fixed z w hw _,?_⟩
    have hmul := lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left (le_of_lt hδ)
      (le_add_of_nonneg_right (natCast_nonneg (K := QStar) (s k))))
    have he := TreeR.ofQ_lt_ofQ hmul
    change TreeR.ofQ ((𝟙 + 𝟙) + (𝟙 + 𝟙) : QStar) <
      TreeR.ofQ (δ*(natCast (s k)+natCast (s k))) at he
    simp only [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_one] at he
    rw [ff_gap_signed_box_defect_energy z _ (TreeN.zero_lt_succ k),ff_gap_signed_box_energy]
    exact he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_gap_mode_step
#print axioms LocalStar.Rootless.ff_gap_mode_unit
#print axioms LocalStar.Rootless.ff_gap_mode_orth
#print axioms LocalStar.Rootless.ff_gap_box_energy
#print axioms LocalStar.Rootless.ff_gap_box_step
#print axioms LocalStar.Rootless.ff_gap_box_defect

#print axioms LocalStar.Rootless.ff_gap_signed_box_energy
#print axioms LocalStar.Rootless.ff_gap_signed_box_orth_fixed
#print axioms LocalStar.Rootless.ff_gap_signed_box_defect_boundary
#print axioms LocalStar.Rootless.ff_gap_signed_box_defect_energy

#print axioms LocalStar.Rootless.ff_gap_transport_no_positive_rational_bound
