import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import Phase3_0211.A01FiniteGram
import Rootless_Global.G440SelectedConeLaminarity
import Rootless_Global.G302BalancedShellRecursion
import Rootless_Global.G260NoteLayerResistanceBridge
import Foundation.WordAlgebra
-- CL-28 (claim 38ab7be07f284e9390c8c3e56f9059b6): accepted candidate A01ActualR249.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

abbrev a01Child (b : TreeN) := Child (r248Arity b)

def a01Weight (b : TreeN) : QStar := 𝟙 + -inv (r249P b)

def a01Decay (b : TreeN) (s : R248Word b) : QStar :=
  omegaNoteDecay (TreeN.succ b) (Word.depth s)

def a01AncestorScalar (b d : TreeN) (s t : R248Word b) : QStar :=
  r248CEnergy b d * (a01Decay b s * a01Decay b t)

theorem a01_actual_ancestor_dyad (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (s t u v : R248Word b)
    (c f : a01Child b) (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun j => B j.idx) = 𝟘)
    (he : appL (appL s [c]) u = appL (appL t [f]) v) :
    omegaHaarCompletion_pair o (r249Block o b u A)
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d (appL (appL s [c]) u)) (r249Block o b v B)) =
      TreeR.ofQ (a01AncestorScalar b d s t * (A c.idx * B f.idx)) := by
  rw [r249_ancestor_matrix_entry o b d h s t c f u v A B hA hB he]
  simp only [r249Coeff, a01AncestorScalar, a01Decay, ← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem a01_actual_left_fixed_zero (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (π tail v : R248Word b) (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun j => B j.idx) = 𝟘)
    (hne : appL tail π ≠ v) :
    omegaHaarCompletion_pair o (r249Block o b (appL tail π) A)
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Block o b v B)) = 𝟘 := by
  rw [r246_compression_pair o (r249Base o b) _ _ _
    (r228_block_fixed o (r249Base o b) (appL tail π) A)
    (r228_block_fixed o (r249Base o b) v B),
    r249_block_below_fixed o b d h π tail A hA,
    ← omegaHaarCompletion_reminimize_selfAdjoint, r249_block_below_fixed o b d h π tail A hA]
  exact r249_block_pair_distinct o b (appL tail π) v A B hA hB hne

theorem a01_actual_right_disjoint_zero (o : OmegaNode TreeN.zero) (b d : TreeN)
    (π u v : R248Word b) (A B : TreeN → QStar)
    (hB : FinSum.sumC (r248Arity b) (fun j => B j.idx) = 𝟘)
    (hd : ∀ x, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) x →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o v) x) :
    omegaHaarCompletion_pair o (r249Block o b u A)
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Block o b v B)) = 𝟘 := by
  rw [r246_compression_pair o (r249Base o b) _ _ _
    (r228_block_fixed o (r249Base o b) u A) (r228_block_fixed o (r249Base o b) v B),
    r249_block_disjoint_zero o b d π v B hB hd, omegaHaarCompletion_pair_zero_right]

def a01StrictAncestor (b : TreeN) (u v : R248Word b) : Prop :=
  ∃ t : R248Word b, ∃ c : a01Child b, v = appL (c::t) u

theorem a01_angle_swap (o : OmegaNode TreeN.zero) (b d : TreeN)
    (π : R248Word b) (X Y : R174Vector o) :
    omegaHaarCompletion_pair o X
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d π) Y) =
    omegaHaarCompletion_pair o Y
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d π) X) := by
  rw [← omegaHaarAngle_selfAdjoint, omegaHaarCompletion_pair_comm]

theorem a01_no_strict_right (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (π u v : R248Word b) (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun j => B j.idx) = 𝟘)
    (hne : u ≠ v) (hv : ¬ a01StrictAncestor b v π) :
    omegaHaarCompletion_pair o (r249Block o b u A)
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Block o b v B)) = 𝟘 := by
  by_cases he : π = v
  · subst π
    rw [a01_angle_swap]
    exact a01_actual_left_fixed_zero o b d h v [] u B A hB hA (Ne.symm hne)
  · rcases omegaHaarWordsSeparated_of_ne o π v he with hd | hv' | hp
    · exact a01_actual_right_disjoint_zero o b d π u v A B hB hd
    · obtain ⟨t,c,ht⟩ := hv'
      rw [a01_angle_swap, ht]
      exact a01_actual_left_fixed_zero o b d h π (c::t) u B A hB hA
        (fun hh => hne (hh.symm.trans ht.symm))
    · exact (hv hp).elim

theorem a01_incomparable_blocks_zero (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (π u v : R248Word b) (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun j => B j.idx) = 𝟘)
    (hne : u ≠ v) (huv : ¬ a01StrictAncestor b u v) (hvu : ¬ a01StrictAncestor b v u) :
    omegaHaarCompletion_pair o (r249Block o b u A)
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Block o b v B)) = 𝟘 := by
  let x := omegaSelectedWordNode TreeN.zero o u
  let y := omegaSelectedWordNode TreeN.zero o π
  letI : Decidable (OmegaInCone TreeN.zero x y) := omegaConeDecidable x y
  by_cases hu : OmegaInCone TreeN.zero x y
  · apply a01_no_strict_right o b d h π u v A B hA hB hne
    intro hv
    obtain ⟨t,c,ht⟩ := hv
    have hv' := (omegaSelectedCone_iff_suffix TreeN.zero o v π).mpr ⟨c::t,ht⟩
    obtain hh | hh := omegaSelectedCone_overlap_comparable TreeN.zero o u v y hu hv'
    · obtain ⟨s,hs⟩ := hh
      cases s with
      | nil => exact hne hs
      | cons j r => exact hvu ⟨r,j,hs⟩
    · obtain ⟨s,hs⟩ := hh
      cases s with
      | nil => exact hne hs.symm
      | cons j r => exact huv ⟨r,j,hs⟩
  · rw [a01_angle_swap]
    apply a01_no_strict_right o b d h π v u B A hB hA (Ne.symm hne)
    intro hu'
    obtain ⟨t,c,ht⟩ := hu'
    exact hu ((omegaSelectedCone_iff_suffix TreeN.zero o u π).mpr ⟨c::t,ht⟩)

theorem a01_frame_parseval (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b)
    (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun j => B j.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r249Block o b w A) (r249Block o b w B) =
      TreeR.ofQ (a01Weight b * FinSum.sumC (r248Arity b) (fun j => A j.idx * B j.idx)) :=
  r249_block_pair_same o b w A B hA hB

theorem a01_frame_coords_symm (b : TreeN) (c j : a01Child b) :
    r249Amplitude b c j.idx = r249Amplitude b j c.idx := by
  cases Child.decEq c j with
  | isTrue h => rw [h]
  | isFalse h => rw [r249_amp_other b c j (Ne.symm h), r249_amp_other b j c h]

theorem a01_frame_unit_square (b : TreeN) (c : a01Child b) :
    a01Weight b * FinSum.sumC (r248Arity b) (fun j => a01Square (r249Amplitude b j c.idx)) = 𝟙 := by
  unfold a01Weight a01Square
  calc
    _ = (𝟙 + -inv (r249P b))*FinSum.sumC (r248Arity b)
          (fun j => r249Amplitude b c j.idx * r249Amplitude b c j.idx) := by
      apply congrArg
      apply FinSum.sumC_congr
      intro j
      rw [a01_frame_coords_symm b j c]
    _ = _ := by
      rw [r249_table_pair b c (r249Amplitude b c) (r249_amp_balanced b c), r249_amp_selected]

def a01FrameHS (b : TreeN) (M : a01Child b → a01Child b → QStar) : QStar :=
  a01Weight b * (a01Weight b *
    FinSum.sumC (r248Arity b) (fun i => FinSum.sumC (r248Arity b) (fun j => a01Square (M i j))))

theorem a01_frame_hs_dyad (b : TreeN) (c f : a01Child b) (k : QStar) :
    a01FrameHS b (fun i j => k * (r249Amplitude b i c.idx * r249Amplitude b j f.idx)) =
      a01Square k := by
  let R := r248Arity b
  let a := fun i : a01Child b => a01Square (r249Amplitude b i c.idx)
  let q := fun j : a01Child b => a01Square (r249Amplitude b j f.idx)
  have he : FinSum.sumC R (fun i => FinSum.sumC R (fun j =>
      a01Square (k*(r249Amplitude b i c.idx*r249Amplitude b j f.idx)))) =
      a01Square k * (FinSum.sumC R a * FinSum.sumC R q) := by
    calc
      _ = FinSum.sumC R (fun i => a01Square k * (a i * FinSum.sumC R q)) := by
        apply FinSum.sumC_congr
        intro i
        rw [← FinSum.sumC_mul_left, ← FinSum.sumC_mul_left]
        apply FinSum.sumC_congr
        intro j
        rw [a01_square_mul, a01_square_mul]
      _ = _ := by rw [FinSum.sumC_mul_left, LocalStar.sumC_mul_right]
  unfold a01FrameHS
  rw [he]
  calc
    _ = a01Square k * ((a01Weight b * FinSum.sumC R a) * (a01Weight b * FinSum.sumC R q)) := by
      simp only [mul_assoc, mul_left_comm]
    _ = _ := by rw [a01_frame_unit_square b c, a01_frame_unit_square b f, mul_one, mul_one]

theorem a01_actual_ancestor_frame_hs (b d : TreeN) (s t : R248Word b)
    (c f : a01Child b) (gU gV : QStar) :
    a01FrameHS b (fun i j => (gV + -gU) * (a01AncestorScalar b d s t *
      (r249Amplitude b i c.idx * r249Amplitude b j f.idx))) =
      a01Square (a01AncestorScalar b d s t) * a01Square (gV + -gU) := by
  change a01FrameHS b (fun i j => _ * (_ * _)) = _
  rw [show (fun i j : a01Child b => (gV + -gU) *
    (a01AncestorScalar b d s t * (r249Amplitude b i c.idx * r249Amplitude b j f.idx))) =
    (fun i j : a01Child b => ((gV + -gU) * a01AncestorScalar b d s t) *
      (r249Amplitude b i c.idx * r249Amplitude b j f.idx)) from
    funext fun _ => funext fun _ => (mul_assoc _ _ _).symm,
    a01_frame_hs_dyad, a01_square_mul, mul_comm]

theorem a01_actual_ancestor_hs_certificate (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (s t u v : R248Word b) (c f : a01Child b) (gU gV : QStar)
    (he : appL (appL s [c]) u = appL (appL t [f]) v) :
    ∃ M : a01Child b → a01Child b → QStar,
      (∀ i j, TreeR.ofQ (M i j) =
        TreeR.ofQ (gV + -gU) *
          omegaHaarCompletion_pair o (r249Eval o b u i)
            (omegaHaarAngle o (r249Base o b) (r249Deep o b d (appL (appL s [c]) u))
              (r249Eval o b v j))) ∧
      a01FrameHS b M = a01Square (a01AncestorScalar b d s t) * a01Square (gV + -gU) := by
  refine ⟨fun i j => (gV + -gU) * (a01AncestorScalar b d s t *
    (r249Amplitude b i c.idx * r249Amplitude b j f.idx)), ?_, a01_actual_ancestor_frame_hs b d s t c f gU gV⟩
  intro i j
  unfold r249Eval
  rw [a01_actual_ancestor_dyad o b d h s t u v c f _ _
    (r249_amp_balanced b i) (r249_amp_balanced b j) he, TreeR.ofQ_mul]

def a01Ratio (b : TreeN) : QStar :=
  inv (r249P b) * (inv (r249P b) * inv (r249P b))

theorem a01_ratio_lt_one (b : TreeN) : a01Ratio b < (𝟙 : QStar) := by
  let q := inv (r249P b)
  have hp : (𝟙 : QStar) < r249P b := by
    rw [← natCast_one (K := QStar)]
    exact natCast_lt (TreeN.lt_succ_of_le (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.zero_le b)))
  have hq : q < (𝟙 : QStar) := by
    rw [← inv_one (K := QStar)]
    exact inv_lt_inv zero_lt_one hp
  have hq0 : (𝟘 : QStar) ≤ q := le_of_lt (inv_pos (lt_trans zero_lt_one hp))
  have hs : q*q ≤ q := by
    have hh := TOField.mul_le_mul_of_nonneg_left hq0 (le_of_lt hq)
    rwa [mul_one] at hh
  exact lt_of_le_of_lt (le_trans (TOField.mul_le_mul_of_nonneg_left hq0 hs) hs) hq

theorem a01_profile_energy_normalized (b d : TreeN) :
    r248CEnergy b d =
      (inv (r249P b)*inv (r249P b)) *
        ((r249P b + -𝟙)*((r249P d + -r249P b)*inv (r249P d + -𝟙))) := by
  rw [r249_p_minus_one, r249_p_minus_one]
  rfl

theorem a01_decay_cons (b : TreeN) (c : a01Child b) (s : R248Word b) :
    a01Decay b (c::s) = inv (r249P b) * a01Decay b s := rfl

theorem a01_decay_length (b : TreeN) (s : R248Word b) :
    a01Decay b s = omegaRationalLayerPower (inv (r249P b)) (Word.depth s) :=
  omegaNoteDecay_eq_layerPower (TreeN.succ b) (Word.depth s)

theorem a01_pow_add (q : QStar) (m n : TreeN) :
    omegaRationalLayerPower q (m+n) = omegaRationalLayerPower q m * omegaRationalLayerPower q n := by
  induction m with
  | nil =>
    change omegaRationalLayerPower q n = 𝟙 * omegaRationalLayerPower q n
    rw [one_mul]
  | cons c m ih =>
    change q * omegaRationalLayerPower q (m+n) = (q * omegaRationalLayerPower q m) * omegaRationalLayerPower q n
    rw [ih, mul_assoc]

theorem a01_decay_app (b : TreeN) (s t : R248Word b) :
    a01Decay b (appL s t) = a01Decay b s * a01Decay b t := by
  rw [a01_decay_length, a01_decay_length, a01_decay_length, LocalStar.WordAlg.depth_appL, a01_pow_add]

theorem a01_actual_descendant_cut (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (u path t : R248Word b) (c f : a01Child b) (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun j => B j.idx) = 𝟘) :
    let v := appL (appL path [c]) u
    let π := appL (appL t [f]) v
    omegaHaarCompletion_pair o (r249Block o b u A)
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Block o b v B)) =
      TreeR.ofQ (a01AncestorScalar b d (appL (appL t [f]) path) t * (A c.idx * B f.idx)) := by
  let v := appL (appL path [c]) u
  let s := appL (appL t [f]) path
  have he : appL (appL s [c]) u = appL (appL t [f]) v := by
    dsimp only [s, v]
    simp only [appL_assoc]
  have hh := a01_actual_ancestor_dyad o b d h s t u v c f A B hA hB he
  rw [he] at hh
  exact hh

theorem a01_initial_letter_irrelevant (b : TreeN) (s : R248Word b) (c f : a01Child b) :
    a01Decay b (c::s) = a01Decay b (f::s) := rfl

theorem a01_extend_layer (b d : TreeN) (c : a01Child b) (s t : R248Word b) :
    r249P b * a01Square (a01AncestorScalar b d (c::s) (c::t)) =
      a01Ratio b * a01Square (a01AncestorScalar b d s t) := by
  unfold a01AncestorScalar
  rw [a01_decay_cons, a01_decay_cons]
  let q := inv (r249P b)
  have he : a01Square (r248CEnergy b d * ((q*a01Decay b s)*(q*a01Decay b t))) =
      q * (a01Ratio b * a01Square (r248CEnergy b d * (a01Decay b s*a01Decay b t))) := by
    unfold a01Square a01Ratio
    dsimp only [q]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  change r249P b * a01Square (r248CEnergy b d * ((q*a01Decay b s)*(q*a01Decay b t))) = _
  rw [he, ← mul_assoc]
  dsimp only [q]
  rw [(mul_inv_cancel' (show r249P b ≠ 𝟘 from omegaNoteArity_ne_zero (TreeN.succ b)) : r249P b * inv (r249P b) = 𝟙), one_mul]

def a01Layer (b d : TreeN) (s t : R248Word b) : TreeN → QStar
  | [] => a01Square (a01AncestorScalar b d s t)
  | _ :: n => FinSum.sumC (r248Arity b) (fun c => a01Layer b d (c::s) (c::t) n)

theorem a01_native_word_sum_snoc (b n : TreeN) (F : Word (Child b) → QStar) :
    omegaWordLevelSum b (TreeN.succ n) F =
      FinSum.sumC b (fun c => omegaWordLevelSum b n (fun w => F (appL w [c]))) := by
  induction n generalizing F with
  | nil => rfl
  | cons cN n ih =>
    cases cN
    change FinSum.sumC b (fun c => omegaWordLevelSum b (TreeN.succ n) (fun w => F (c::w))) =
      FinSum.sumC b (fun d => FinSum.sumC b (fun c =>
        omegaWordLevelSum b n (fun w => F (appL (c::w) [d]))))
    calc
      _ = FinSum.sumC b (fun c => FinSum.sumC b (fun d =>
          omegaWordLevelSum b n (fun w => F (c :: appL w [d])))) :=
        FinSum.sumC_congr (fun c => ih (fun w => F (c::w)))
      _ = _ := FinSum.sumC_swap b b (fun c d =>
        omegaWordLevelSum b n (fun w => F (c :: appL w [d])))

theorem a01_layer_is_cut_sum (b d : TreeN) (s t : R248Word b) (n : TreeN) :
    omegaWordLevelSum (r248Arity b) n (fun w => a01Square (a01AncestorScalar b d (appL w s) (appL w t))) =
      a01Layer b d s t n := by
  induction n generalizing s t with
  | nil => rfl
  | cons cN n ih =>
    cases cN
    change omegaWordLevelSum (r248Arity b) (TreeN.succ n)
      (fun w => a01Square (a01AncestorScalar b d (appL w s) (appL w t))) =
        a01Layer b d s t (TreeN.succ n)
    rw [a01_native_word_sum_snoc]
    change FinSum.sumC (r248Arity b) _ =
      FinSum.sumC (r248Arity b) (fun c => a01Layer b d (c::s) (c::t) n)
    apply FinSum.sumC_congr
    intro c
    calc
      _ = omegaWordLevelSum (r248Arity b) n (fun w =>
          a01Square (a01AncestorScalar b d (appL w (c::s)) (appL w (c::t)))) := by
        apply omegaWordLevelSum_congr
        intro w
        rw [appL_assoc, appL_assoc]
        rfl
      _ = _ := ih (c::s) (c::t)

theorem a01_word_sum_factors_right (b : TreeN) (n : TreeN) (F : R248Word b → QStar) (z : QStar) :
    omegaWordLevelSum (r248Arity b) n (fun w => F w * z) =
      omegaWordLevelSum (r248Arity b) n F * z := by
  calc
    _ = omegaWordLevelSum (r248Arity b) n (fun w => z * F w) :=
      omegaWordLevelSum_congr _ _ _ _ (fun w => mul_comm _ _)
    _ = z * omegaWordLevelSum (r248Arity b) n F := omegaWordLevelSum_mul_left _ _ _ _
    _ = _ := mul_comm _ _

theorem a01_hs_layer_is_cut_sum (b d : TreeN) (path : R248Word b)
    (c : a01Child b) (n : TreeN) (gU gV : QStar) :
    FinSum.sumC (r248Arity b) (fun f => omegaWordLevelSum (r248Arity b) n (fun w =>
      a01FrameHS b (fun i j => (gV + -gU) *
        (a01AncestorScalar b d (appL (appL w [f]) path) w *
          (r249Amplitude b i c.idx * r249Amplitude b j f.idx))))) =
      (r249P b * a01Layer b d (c::path) [] n) * a01Square (gV + -gU) := by
  rw [← LocalStar.sumC_const (r248Arity b) (a01Layer b d (c::path) [] n),
    ← LocalStar.sumC_mul_right]
  apply FinSum.sumC_congr
  intro f
  calc
    _ = omegaWordLevelSum (r248Arity b) n (fun w =>
        a01Square (a01AncestorScalar b d (appL w (c::path)) (appL w [])) *
          a01Square (gV + -gU)) := by
      apply omegaWordLevelSum_congr
      intro w
      rw [a01_actual_ancestor_frame_hs]
      have h := appL_assoc w [f] path
      rw [h, appL_nil]
      have hh : a01Decay b (appL w (f::path)) = a01Decay b (appL w (c::path)) := by
        rw [a01_decay_app, a01_decay_app, a01_initial_letter_irrelevant b path f c]
      unfold a01AncestorScalar
      rw [show appL [f] path = f::path from rfl, hh]
    _ = _ := by rw [a01_word_sum_factors_right, a01_layer_is_cut_sum]

theorem a01_layer_formula (b d : TreeN) (s t : R248Word b) (n : TreeN) :
    a01Layer b d s t n = omegaRationalLayerPower (a01Ratio b) n * a01Square (a01AncestorScalar b d s t) := by
  induction n generalizing s t with
  | nil => rw [a01Layer, omegaRationalLayerPower, one_mul]
  | cons cN n ih =>
    rw [a01Layer, omegaRationalLayerPower]
    calc
      _ = omegaRationalLayerPower (a01Ratio b) n * FinSum.sumC (r248Arity b) (fun c =>
            a01Square (a01AncestorScalar b d (c::s) (c::t))) := by
        rw [← FinSum.sumC_mul_left]
        exact FinSum.sumC_congr (fun c => ih (c::s) (c::t))
      _ = _ := by
        have hconst : (fun c : a01Child b => a01Square (a01AncestorScalar b d (c::s) (c::t))) =
            (fun _ => a01Square (r248CEnergy b d *
              ((inv (r249P b)*a01Decay b s)*(inv (r249P b)*a01Decay b t)))) := by
          funext c
          rw [a01AncestorScalar, a01_decay_cons, a01_decay_cons]
        rw [hconst, LocalStar.sumC_const]
        let c : a01Child b := ⟨TreeN.zero, TreeN.zero_lt_succ _⟩
        have hz := a01_extend_layer b d c s t
        unfold a01AncestorScalar at hz
        rw [a01_decay_cons, a01_decay_cons] at hz
        rw [hz, mul_left_comm, mul_assoc]
        rfl

def a01ConductanceWindow (b d : TreeN) (s : R248Word b) : TreeN → QStar
  | [] => 𝟘
  | _ :: n => FinSum.sumC (r248Arity b) (fun _ => a01Layer b d s [] n) +
       a01ConductanceWindow b d s n

theorem a01_geom_step (z : QStar) (n : TreeN) :
    a01Geom z (TreeN.succ n) = 𝟙 + z * a01Geom z n := rfl

theorem a01_geom_snoc (z : QStar) (n : TreeN) :
    a01Geom z (TreeN.succ n) = a01Geom z n + omegaRationalLayerPower z n := by
  induction n with
  | nil => change 𝟙 + z * 𝟘 = 𝟘 + 𝟙; rw [mul_zero, add_zero, zero_add]
  | cons cN n ih =>
    cases cN
    change a01Geom z (TreeN.succ (TreeN.succ n)) = a01Geom z (TreeN.succ n) + omegaRationalLayerPower z (TreeN.succ n)
    rw [a01_geom_step z (TreeN.succ n), omegaLayerPower_succ, ih, left_distrib, ← add_assoc, ← a01_geom_step, ih]

theorem a01_window_conductance (b d : TreeN) (s : R248Word b) (n : TreeN) :
    a01ConductanceWindow b d s n =
      (r249P b * a01Square (a01AncestorScalar b d s [])) * a01Geom (a01Ratio b) n := by
  induction n with
  | nil => rw [a01ConductanceWindow, a01Geom, mul_zero]
  | cons cN n ih =>
    cases cN
    change FinSum.sumC (r248Arity b) (fun _ => a01Layer b d s [] n) + a01ConductanceWindow b d s n =
      _ * a01Geom (a01Ratio b) (TreeN.succ n)
    rw [LocalStar.sumC_const, ← show r249P b = natCast (r248Arity b) from rfl,
      a01_layer_formula, ih, a01_geom_snoc, left_distrib]
    simp only [mul_left_comm, mul_comm, add_comm]
    rw [mul_assoc (r249P b) (a01Square (a01AncestorScalar b d s []))]

theorem a01_window_conductance_native (b d : TreeN) (s : R248Word b) (n : TreeN) :
    a01Ratio b * a01ConductanceWindow b d s n =
      (r249P b * a01Square (a01AncestorScalar b d s [])) *
        omegaRationalLayerResistance (a01Ratio b) n := by
  rw [a01_window_conductance, mul_left_comm, a01_geom_native_resistance]

theorem a01_window_conductance_closed (b d : TreeN) (s : R248Word b) (n : TreeN) :
    a01ConductanceWindow b d s n =
      (r249P b * a01Square (a01AncestorScalar b d s [])) *
        (inv (𝟙 + -a01Ratio b) * (𝟙 + -omegaRationalLayerPower (a01Ratio b) n)) := by
  have hh := add_lt_add_right (-a01Ratio b) (a01_ratio_lt_one b)
  rw [add_neg_cancel] at hh
  rw [a01_window_conductance, a01_geom_closed _ _ (fun h => ne_of_lt hh h.symm)]

def a01HSCutWindow (b d : TreeN) (path : R248Word b) (c : a01Child b) (gU gV : QStar) : TreeN → QStar
  | [] => 𝟘
  | _ :: n => FinSum.sumC (r248Arity b) (fun f => omegaWordLevelSum (r248Arity b) n (fun w =>
      a01FrameHS b (fun i j => (gV + -gU) *
        (a01AncestorScalar b d (appL (appL w [f]) path) w *
          (r249Amplitude b i c.idx * r249Amplitude b j f.idx))))) +
      a01HSCutWindow b d path c gU gV n

theorem a01_hs_window_conductance (b d : TreeN) (path : R248Word b)
    (c : a01Child b) (gU gV : QStar) (n : TreeN) :
    a01HSCutWindow b d path c gU gV n =
      a01ConductanceWindow b d (c::path) n * a01Square (gV + -gU) := by
  induction n with
  | nil => rw [a01HSCutWindow, a01ConductanceWindow, zero_mul]
  | cons cN n ih =>
    rw [a01HSCutWindow, a01_hs_layer_is_cut_sum, ih, a01ConductanceWindow,
      LocalStar.sumC_const, right_distrib]

theorem a01_window_conductance_length (b d : TreeN) (s : R248Word b) (n : TreeN) :
    a01ConductanceWindow b d s n =
      (r249P b * (a01Square (r248CEnergy b d) *
        omegaRationalLayerPower (inv (r249P b)) ((Word.depth s)+(Word.depth s)))) * a01Geom (a01Ratio b) n := by
  rw [a01_window_conductance]
  unfold a01AncestorScalar
  change (r249P b * a01Square (r248CEnergy b d * (a01Decay b s * 𝟙))) * _ = _
  rw [mul_one, a01_square_mul, a01_decay_length, a01_pow_add]
  rfl


theorem a01_actual_descendant_hs_certificate (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (u path t : R248Word b) (c f : a01Child b) (gU gV : QStar) :
    let v := appL (appL path [c]) u
    let π := appL (appL t [f]) v
    ∃ M : a01Child b → a01Child b → QStar,
      (∀ i j, TreeR.ofQ (M i j) =
        TreeR.ofQ (gV + -gU) *
          omegaHaarCompletion_pair o (r249Eval o b u i)
            (omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Eval o b v j))) ∧
      a01FrameHS b M =
        a01Square (a01AncestorScalar b d (appL (appL t [f]) path) t) * a01Square (gV + -gU) := by
  let v := appL (appL path [c]) u
  let s := appL (appL t [f]) path
  have he : appL (appL s [c]) u = appL (appL t [f]) v := by
    dsimp only [s, v]
    simp only [appL_assoc]
  have hc := a01_actual_ancestor_hs_certificate o b d h s t u v c f gU gV he
  rw [he] at hc
  exact hc

end LocalStar.Rootless
