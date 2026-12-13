import Phase3_0162.GenesisStoredPhaseDisturbance

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "J" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => ffAutoDual
local notation "T" => ffAutoDualRepeat
local notation "M" => ffAutoDualMark
local notation "m" => ffDualMark
local notation "I" => (fun n => ffAutAge true n)
local notation "s" => TreeN.succ
local notation "n0" => TreeN.zero

set_option maxHeartbeats 85000
set_option maxRecDepth 8000

def ffStoredSignedSeed (z : TreeZ) (sign : Bool) : H (O z) :=
    if sign then D (O z) (M z false n0) (M z true n0)
    else J (O z) (M z false n0) (M z true n0)

def ffStoredUndo (z : TreeZ) : TreeN → H (O z) → H (O z)
    | [], x => x
    | _::n, x => ffStoredUndo z n (ffAutoDualBack z x)

theorem ff_stored_undo_adj (z : TreeZ) (n : TreeN) (x y : H (O z)) :
    B (O z) x (T z n y) = B (O z) (ffStoredUndo z n x) y := by
    induction n generalizing x with
    | nil => rfl
    | cons h n ih =>
      change B (O z) x (A z (T z n y)) =
        B (O z) (ffStoredUndo z n (ffAutoDualBack z x)) y
      rw [← ff_aut_dual_back_adj]
      exact ih (ffAutoDualBack z x)

theorem ff_stored_repeat_pair (z : TreeZ) (n : TreeN) (x y : H (O z)) :
    B (O z) (T z n x) (T z n y) = B (O z) x y := by
    induction n with
    | nil => rfl
    | cons h n ih =>
      change B (O z) (A z (T z n x)) (A z (T z n y)) = _
      rw [ff_aut_dual_pair,ih]

theorem ff_stored_undo_repeat (z : TreeZ) (n : TreeN) (x : H (O z)) :
    ffStoredUndo z n (T z n x) = x := by
    apply omegaHaarCompletion_pair_ext (O z)
    intro y
    rw [omegaHaarCompletion_pair_comm (O z) y _,← ff_stored_undo_adj,ff_stored_repeat_pair,
      omegaHaarCompletion_pair_comm]

private theorem stored_step_neg (z : TreeZ) (x : H (O z)) :
    A z (G (O z) x) = G (O z) (A z x) := by
    apply omegaHaarCompletion_pair_ext (O z)
    intro w
    rw [← ff_aut_dual_back_adj,omegaHaarCompletion_pair_neg_right,
      ff_aut_dual_back_adj,omegaHaarCompletion_pair_neg_right]

def ffStoredAgeSign : TreeN → Bool
    | [] => false
    | _::n => !(ffStoredAgeSign n)

theorem ff_stored_repeat_mark (z : TreeZ) (n : TreeN) (b : Bool) :
    T z n (M z b n0) = ffSigned (O z) (ffStoredAgeSign n) (M z b n) := by
    induction n with
    | nil => rfl
    | cons c n ih =>
      cases c
      change A z (T z n (M z b n0)) =
        ffSigned (O z) (!(ffStoredAgeSign n)) (M z b (s n))
      rw [ih]
      cases h : ffStoredAgeSign n
      · exact ff_aut_dual_mark_negative_shift z b n
      · change A z (G (O z) (M z b n)) = M z b (s n)
        rw [stored_step_neg,ff_aut_dual_mark_negative_shift]
        apply omegaHaarCompletion_pair_ext (O z)
        intro q
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

private theorem stored_wrong_lane (z : TreeZ) (n k : TreeN) (a b : Bool) (hab : a ≠ b) :
    B (O z) (m z a k) (T z n (M z b n0)) = 𝟘 := by
    rw [ff_stored_repeat_mark z n b]
    have h := ff_dual_mark_cross z a b hab k (I n)
    have h' : B (O z) (m z a k) (M z b n) = 𝟘 := h
    cases t : ffStoredAgeSign n
    · exact h'
    · change B (O z) (m z a k) (G (O z) (M z b n)) = 𝟘
      rw [omegaHaarCompletion_pair_neg_right,h',neg_zero]

private theorem stored_before_front (z : TreeZ) (n k : TreeN) (a b : Bool)
    (hk : TreeN.PathLT k (I n)) :
    B (O z) (m z a k) (T z n (M z b n0)) = 𝟘 := by
    by_cases h : a = b
    · subst b
      rw [ff_stored_repeat_mark]
      have h' : B (O z) (m z a k) (M z a n) = 𝟘 := by
        unfold ffAutoDualMark
        rw [ff_dual_mark_gram,IntrinsicLaneRead.delta,ite_eq_right]
        intro e
        rw [e] at hk
        exact TreeN.lt_irrefl _ hk
      cases t : ffStoredAgeSign n
      · exact h'
      · change B (O z) (m z a k) (G (O z) (M z a n)) = 𝟘
        rw [omegaHaarCompletion_pair_neg_right,h',neg_zero]
    · exact stored_wrong_lane z n k a b h

private theorem stored_congr₂ {X C : Type} (f : X → X → C)
    {a b c d : X} (h : a = b) (h' : c = d) : f a c = f b d := by
    cases h
    cases h'
    rfl

private theorem stored_read_plus (z : TreeZ) (n : TreeN) (w : H (O z)) :
    B (O z) w (T z n (ffStoredSignedSeed z false)) =
      B (O z) w (T z n (M z false n0)) + B (O z) w (T z n (M z true n0)) := by
    rw [ffStoredSignedSeed,ite_eq_right (by decide : false ≠ true)]
    let u := ffStoredUndo z n w
    let l := M z false n0
    let r := M z true n0
    calc
      _ = B (O z) u (J (O z) l r) := ff_stored_undo_adj z n w _
      _ = B (O z) u l + B (O z) u r := omegaHaarCompletion_pair_add_right (O z) u l r
      _ = _ := stored_congr₂ (fun a b : TreeR QStar => a + b)
        (ff_stored_undo_adj z n w l).symm (ff_stored_undo_adj z n w r).symm

private theorem stored_read_minus (z : TreeZ) (n : TreeN) (w : H (O z)) :
    B (O z) w (T z n (ffStoredSignedSeed z true)) =
      B (O z) w (T z n (M z false n0)) + -B (O z) w (T z n (M z true n0)) := by
    rw [ffStoredSignedSeed,ite_eq_left rfl]
    let u := ffStoredUndo z n w
    let l := M z false n0
    let r := M z true n0
    calc
      _ = B (O z) u (D (O z) l r) := ff_stored_undo_adj z n w _
      _ = B (O z) u l + -B (O z) u r := omegaHaarCompletion_pair_difference_right (O z) u l r
      _ = _ := stored_congr₂ (fun a b : TreeR QStar => a + -b)
        (ff_stored_undo_adj z n w l).symm (ff_stored_undo_adj z n w r).symm

theorem ff_stored_transport_two_modes (z : TreeZ) (n : TreeN) :
    let l := ffSigned (O z) (ffStoredAgeSign n) (M z false n)
    let r := ffSigned (O z) (ffStoredAgeSign n) (M z true n)
    T z n (ffStoredSignedSeed z false) = J (O z) l r ∧
    T z n (ffStoredSignedSeed z true) = D (O z) l r := by
    dsimp only
    constructor
    · apply omegaHaarCompletion_pair_ext (O z)
      intro w
      exact (stored_read_plus z n w).trans
        ((stored_congr₂ (fun x y : H (O z) => B (O z) w x + B (O z) w y)
          (ff_stored_repeat_mark z n false) (ff_stored_repeat_mark z n true)).trans
            (omegaHaarCompletion_pair_add_right (O z) w _ _).symm)
    · apply omegaHaarCompletion_pair_ext (O z)
      intro w
      exact (stored_read_minus z n w).trans
        ((stored_congr₂ (fun x y : H (O z) => B (O z) w x + -B (O z) w y)
          (ff_stored_repeat_mark z n false) (ff_stored_repeat_mark z n true)).trans
            (omegaHaarCompletion_pair_difference_right (O z) w _ _).symm)

theorem ff_stored_all_label_weights_blind (z : TreeZ) (n k : TreeN) (a : Bool) :
    ffDualWeight z a k (T z n (ffStoredSignedSeed z false)) =
      ffDualWeight z a k (T z n (ffStoredSignedSeed z true)) := by
    dsimp only [ffDualWeight]
    rw [stored_read_plus,stored_read_minus]
    cases a
    · rw [stored_wrong_lane z n k false true (by decide),neg_zero,add_zero]
    · rw [stored_wrong_lane z n k true false (by decide),zero_add,zero_add,neg_mul_neg]

theorem ff_stored_full_weight_histories_equal (z : TreeZ) :
    (fun n b k => ffDualWeight z b k (T z n (ffStoredSignedSeed z false))) =
      (fun n b k => ffDualWeight z b k (T z n (ffStoredSignedSeed z true))) := by
    funext n b k
    exact ff_stored_all_label_weights_blind z n k b

theorem ff_stored_before_front_dark (z : TreeZ) (n k : TreeN) (b sign : Bool)
    (hk : TreeN.PathLT k (I n)) :
    B (O z) (m z b k) (T z n (ffStoredSignedSeed z sign)) = 𝟘 := by
    have hl := stored_before_front z n k b false hk
    have hr := stored_before_front z n k b true hk
    cases sign
    · rw [stored_read_plus,hl,hr,add_zero]
    · rw [stored_read_minus,hl,hr,neg_zero,add_zero]

theorem ff_stored_fixed_aperture_dark (z : TreeZ) (n k : TreeN) (b sign : Bool)
    (hk : TreeN.PathLE k (I n)) :
    ffDualAperture z b k (T z n (ffStoredSignedSeed z sign)) = Z (O z) := by
    rw [← ff_dual_aperture_zero z b k]
    unfold ffDualAperture
    apply IntrinsicLaneRead.finiteLine_congr
    intro j hj
    rw [ff_stored_before_front_dark z n j b sign (TreeN.lt_of_lt_of_le hj hk),
      omegaHaarCompletion_pair_zero_right]

theorem ff_stored_front_ahead (n : TreeN) : TreeN.PathLE n (I n) := by
    induction n with
    | nil => exact TreeN.zero_le _
    | cons c n ih =>
      cases c
      change TreeN.PathLE (s n) (s (s (I n)))
      exact TreeN.PathLE.succ_le _ _
        (TreeN.le_trans ih (TreeN.le_of_lt (TreeN.lt_succ_self _)))

theorem ff_stored_aperture_dark_after_width (z : TreeZ) (n k : TreeN) (b sign : Bool)
    (h : TreeN.PathLE k n) :
    ffDualAperture z b k (T z n (ffStoredSignedSeed z sign)) = Z (O z) :=
    ff_stored_fixed_aperture_dark z n k b sign (TreeN.le_trans h (ff_stored_front_ahead n))

def ffStoredMovingProbe (z : TreeZ) (n : TreeN) (x : H (O z)) : H (O z) :=
    T z n (ffStoredMouthReflect z (ffStoredUndo z n x))

theorem ff_stored_probe_covariance (z : TreeZ) (n : TreeN) (x : H (O z)) :
    B (O z) (T z n (M z false n0)) (ffStoredMovingProbe z n (T z n x)) =
      B (O z) (M z false n0) (ffStoredMouthReflect z x) := by
    rw [ffStoredMovingProbe,ff_stored_undo_repeat,ff_stored_repeat_pair]

theorem ff_stored_moving_probe_keeps_coefficients (z : TreeZ) (n : TreeN) :
    B (O z) (T z n (M z false n0))
      (ffStoredMovingProbe z n (T z n (M z false n0))) = ffStoredOwnReadScalar ∧
    B (O z) (T z n (M z false n0))
      (ffStoredMovingProbe z n (T z n (M z true n0))) = ffStoredCrossReadScalar := by
    rw [ff_stored_probe_covariance,ff_stored_probe_covariance]
    exact ff_stored_mouth_read z

def ffStoredSpatialProbe (z : TreeZ) (n : TreeN) (x : H (O z)) : H (O z) :=
    omegaHaarCompletion_reflection (O z)
      (ffStoredPhaseCut (O z) (p3ppSpine (I n) [p3daBinaryChild,p3daBinaryChild])) x

theorem ff_stored_spatial_probe_mark_coefficients (z : TreeZ) (n : TreeN) :
    B (O z) (M z false n) (ffStoredSpatialProbe z n (M z false n)) = ffStoredOwnReadScalar ∧
    B (O z) (M z false n) (ffStoredSpatialProbe z n (M z true n)) = ffStoredCrossReadScalar := by
    let w := p3ppSpine (I n) [p3daBinaryChild,p3daBinaryChild]
    have hl : M z false n = p3daBinaryMode (O z) (cnnaBinaryOne :: w) := by
      unfold ffAutoDualMark ffDualMark
      rw [ite_eq_right (by decide : false ≠ true)]
      rfl
    have hr : M z true n = p3cvT (O z) w (p3daBinaryMode (O z) w) := by
      unfold ffAutoDualMark ffDualMark
      rw [ite_eq_left rfl]
      rfl
    rw [hl,hr]
    exact ff_stored_phase_named_reads (O z) w

private theorem stored_spatial_probe_neg (z : TreeZ) (n : TreeN) (x : H (O z)) :
    ffStoredSpatialProbe z n (G (O z) x) = G (O z) (ffStoredSpatialProbe z n x) :=
    ffRunNeg (O z)
      [ffStoredPhaseCut (O z) (p3ppSpine (I n) [p3daBinaryChild,p3daBinaryChild])] x

private theorem stored_spatial_signed_pair (z : TreeZ) (n : TreeN) (sg : Bool)
    (x y : H (O z)) :
    B (O z) (ffSigned (O z) sg x) (ffStoredSpatialProbe z n (ffSigned (O z) sg y)) =
      B (O z) x (ffStoredSpatialProbe z n y) := by
    cases sg
    · rfl
    · change B (O z) (G (O z) x) (ffStoredSpatialProbe z n (G (O z) y)) = _
      rw [stored_spatial_probe_neg,omegaHaarCompletion_pair_neg_left,
        omegaHaarCompletion_pair_neg_right,neg_neg]

private theorem stored_spatial_repeat_pair (z : TreeZ) (n : TreeN) (b : Bool) :
    B (O z) (T z n (M z false n0)) (ffStoredSpatialProbe z n (T z n (M z b n0))) =
      B (O z) (M z false n) (ffStoredSpatialProbe z n (M z b n)) :=
    (stored_congr₂ (fun x y : H (O z) => B (O z) x (ffStoredSpatialProbe z n y))
      (ff_stored_repeat_mark z n false) (ff_stored_repeat_mark z n b)).trans
        (stored_spatial_signed_pair z n (ffStoredAgeSign n) (M z false n) (M z b n))

theorem ff_stored_spatial_probe_repeat_coefficients (z : TreeZ) (n : TreeN) :
    B (O z) (T z n (M z false n0))
      (ffStoredSpatialProbe z n (T z n (M z false n0))) = ffStoredOwnReadScalar ∧
    B (O z) (T z n (M z false n0))
      (ffStoredSpatialProbe z n (T z n (M z true n0))) = ffStoredCrossReadScalar :=
    ⟨(stored_spatial_repeat_pair z n false).trans (ff_stored_spatial_probe_mark_coefficients z n).1,
     (stored_spatial_repeat_pair z n true).trans (ff_stored_spatial_probe_mark_coefficients z n).2⟩

private theorem stored_spatial_adjoint (z : TreeZ) (n : TreeN) (x y : H (O z)) :
    B (O z) (ffStoredSpatialProbe z n x) y = B (O z) x (ffStoredSpatialProbe z n y) :=
    omegaHaarCompletion_reflection_selfAdjoint (O z) _ x y

theorem ff_stored_spatial_phase_reads (z : TreeZ) (n : TreeN) :
    let l := T z n (M z false n0)
    B (O z) l (ffStoredSpatialProbe z n (T z n (ffStoredSignedSeed z false))) =
      ffStoredOwnReadScalar + ffStoredCrossReadScalar ∧
    B (O z) l (ffStoredSpatialProbe z n (T z n (ffStoredSignedSeed z true))) =
      ffStoredOwnReadScalar + -ffStoredCrossReadScalar := by
    let l := T z n (M z false n0)
    let w := ffStoredSpatialProbe z n l
    have hc := ff_stored_spatial_probe_repeat_coefficients z n
    have hl : B (O z) w (T z n (M z false n0)) = ffStoredOwnReadScalar :=
      (stored_spatial_adjoint z n l _).trans hc.1
    have hr : B (O z) w (T z n (M z true n0)) = ffStoredCrossReadScalar :=
      (stored_spatial_adjoint z n l _).trans hc.2
    exact ⟨(stored_spatial_adjoint z n l _).symm.trans
      ((stored_read_plus z n w).trans (stored_congr₂ (fun x y : TreeR QStar => x+y) hl hr)),
      (stored_spatial_adjoint z n l _).symm.trans
        ((stored_read_minus z n w).trans (stored_congr₂ (fun x y : TreeR QStar => x + -y) hl hr))⟩

theorem ff_stored_spatial_normalized_contrast (z : TreeZ) (n : TreeN) :
    let l := T z n (M z false n0)
    let p := B (O z) l (ffStoredSpatialProbe z n (T z n (ffStoredSignedSeed z false)))
    let q := B (O z) l (ffStoredSpatialProbe z n (T z n (ffStoredSignedSeed z true)))
    TreeR.ofQ (bankRatQ TreeN.one TreeN.two) * (p*p + -(q*q)) =
      (let a := ffStoredOwnReadScalar + ffStoredCrossReadScalar
       let b := ffStoredOwnReadScalar + -ffStoredCrossReadScalar
       TreeR.ofQ (bankRatQ TreeN.one TreeN.two) * (a*a + -(b*b))) := by
    have h := ff_stored_spatial_phase_reads z n
    exact stored_congr₂ (fun x y : TreeR QStar =>
      TreeR.ofQ (bankRatQ TreeN.one TreeN.two) * (x*x + -(y*y))) h.1 h.2

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_stored_undo_adj
#print axioms LocalStar.Rootless.ff_stored_undo_repeat
#print axioms LocalStar.Rootless.ff_stored_repeat_mark
#print axioms LocalStar.Rootless.ff_stored_all_label_weights_blind
#print axioms LocalStar.Rootless.ff_stored_fixed_aperture_dark
#print axioms LocalStar.Rootless.ff_stored_aperture_dark_after_width

#print axioms LocalStar.Rootless.ff_stored_moving_probe_keeps_coefficients

#print axioms LocalStar.Rootless.ff_stored_full_weight_histories_equal

#print axioms LocalStar.Rootless.ff_stored_spatial_probe_mark_coefficients
#print axioms LocalStar.Rootless.ff_stored_spatial_probe_repeat_coefficients

#print axioms LocalStar.Rootless.ff_stored_spatial_phase_reads
#print axioms LocalStar.Rootless.ff_stored_spatial_normalized_contrast

#print axioms LocalStar.Rootless.ff_stored_transport_two_modes
