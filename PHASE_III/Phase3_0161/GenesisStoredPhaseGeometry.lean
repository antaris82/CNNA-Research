import Phase3_0145.PacketPassage
import Phase3_0158.SharedRecordBankScalarQ

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "W" => R248Word TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "F" => TreeR.ofQ
local notation "s" => TreeN.succ
local notation "n0" => TreeN.zero
local notation "n1" => TreeN.one
local notation "n2" => TreeN.two
local notation "n3" => s n2
local notation "n4" => s n3
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "e" => p3daBinaryMode
local notation "q" => (fun o w => r249Deep o n0 n2 w)
local notation "y" => (fun w : W => c₁::w)
local notation "v" => (fun w : W => c₀::c₀::c₀::c₁::w)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def ffStoredPhaseCut (o : N) (w : W) : OmegaHaarAnchorIndex := q o (v w)

private theorem front_right_fixed (o : N) (n : TreeN) (w : W) (x : H o)
    (hx : P o (q o (c₁::w)) x = x) :
    p3frontGlobal o o n2 x (s n) w = p3frontGlobal o o n2 x n (c₁::w) := by
    change omegaHaarCompletion_add o (p3frontGlobal o o n2 x n (c₀::w))
        (p3frontGlobal o o n2 x n (c₁::w)) = _
    have hz := p3pf_sibling_zero o o n2 n n0 w c₀ c₁ p3pf_children_ne x
    change p3frontGlobal o o n2 (P o (q o (c₁::w)) x) n (c₀::w) = Z o at hz
    rw [hx] at hz
    rw [hz,omegaHaarCompletion_zero_add]

private theorem stored_subcut_fixed (o : N) (w : W) (k : TreeN) (hk : TreeN.PathLE k n3) (x : H o) :
    P o (q o (p3ppSpine k (y w))) (P o (ffStoredPhaseCut o w) x) =
        P o (ffStoredPhaseCut o w) x := by
    have h (u : W) : ∀ a b, TreeN.PathLE a b →
        OmegaHaarAnchorLE (q o (p3ppSpine b u)) (q o (p3ppSpine a u)) := by
      intro a
      induction a generalizing u with
      | nil =>
        intro b _; exact p3pp_spine_le o n2 b u
      | cons c a ih =>
        intro b hab
        cases hab with
        | succ_le c d h' => exact ih (c₀::u) _ h'
    have hb : ∀ k, TreeN.PathLE k n3 → P o (q o (p3ppSpine k (y w))) (P o (ffStoredPhaseCut o w) x) =
        P o (ffStoredPhaseCut o w) x := by
      intro k hk
      exact omegaHaarCompletion_reminimize_nested_up o _ _ (h (y w) k n3 hk) x
    exact hb k hk

theorem ff_stored_front_fixed (o : N) (w : W) (n : TreeN) (x : H o)
    (hn₁ : TreeN.PathLE n1 n) (hn₄ : TreeN.PathLE n n4) :
    p3frontGlobal o o n2 (P o (ffStoredPhaseCut o w) x) n w =
        P o (ffStoredPhaseCut o w) x := by
    let u := P o (ffStoredPhaseCut o w) x
    cases n with
    | nil => exact (TreeN.not_lt_of_le hn₁ (TreeN.lt_succ_self _)).elim
    | cons c n =>
      cases c
      change p3frontGlobal o o n2 u (s n) w = u
      rw [front_right_fixed o n w u (stored_subcut_fixed o w n0 (TreeN.zero_le n3) x)]
      have hn : TreeN.PathLE n n3 := by
        cases hn₄ with
        | succ_le _ _ h => exact h
      have step (k t : TreeN) (hkt : TreeN.PathLE (k+t) n3) :
          p3frontGlobal o o n2 u t (p3ppSpine k (y w)) = u := by
        induction t generalizing k with
        | nil =>
          change P o (q o (p3ppSpine k (y w))) u = u
          change TreeN.PathLE (k+n0) n3 at hkt
          rw [TreeN.add_zero] at hkt
          exact stored_subcut_fixed o w k hkt x
        | cons d t ih =>
          cases d
          have hnext : TreeN.PathLE ((s k)+t) n3 := by
            rw [TreeN.succ_add,← TreeN.add_succ]
            exact hkt
          have hk : TreeN.PathLE (s k) n3 :=
            TreeN.le_trans (TreeN.le_add _ _) hnext
          have he : c₀ :: p3ppSpine k (y w) = p3ppSpine (s k) (y w) := by
            have hh (a : TreeN) (w : W) : c₀ :: p3ppSpine a w = p3ppSpine a (c₀::w) := by
              induction a generalizing w with
              | nil => rfl
              | cons _ a ih => exact ih (c₀::w)
            exact hh k _
          change p3frontGlobal o o n2 u (s t) (p3ppSpine k (y w)) = u
          have hl := p3pp_left_fixed o o n2 t (p3ppSpine k (y w)) u
              (by rw [he]; exact stored_subcut_fixed o w (s k) hk x)
          change p3frontGlobal o o n2 u (s t) (p3ppSpine k (y w)) =
              p3frontGlobal o o n2 u t (c₀::p3ppSpine k (y w)) at hl
          rw [hl,he]
          exact ih (s k) hnext
      exact step n0 n (by rw [TreeN.zero_add]; exact hn)

private theorem stored_flip_read (o : N) (w : W) (n : TreeN) (x z : H o)
    (hn : TreeN.PathLE (s n) n4) :
    B o (P o (ffStoredPhaseCut o w) x) (p3pfWord o o n2 (s n) w z) =
        -B o (P o (ffStoredPhaseCut o w) x) z := by
    let u := P o (ffStoredPhaseCut o w) x
    have hu := ff_stored_front_fixed o w (s n) x
        (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.zero_le n)) hn
    rw [p3pf_word_step,p3pfFlip,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,← p3pf_symm]
    change B o u z + -(omegaRealTwo * B o (p3frontGlobal o o n2 u (s n) w) z) = -B o u z
    rw [hu]
    unfold omegaRealTwo
    rw [right_distrib,one_mul,neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem ff_stored_cut_axes (o : N) (w : W) (x : H o) :
    let z := P o (ffStoredPhaseCut o w) x
    B o z (p3cvA o w (e o w)) = -B o z (e o w) ∧
    B o z (p3cvB o w (e o w)) = -B o z (e o w) := by
    constructor
    · change B o (P o (ffStoredPhaseCut o w) x)
          (p3pfWord o o n2 n3 w (p3pfWord o o n2 n2 w (p3pfWord o o n2 n4 w (e o w)))) = _
      rw [stored_flip_read o w n2 x _ (by decide),stored_flip_read o w n1 x _ (by decide),
          stored_flip_read o w n3 x _ (by decide),neg_neg]
    · change B o (P o (ffStoredPhaseCut o w) x)
          (p3pfWord o o n2 n3 w (p3pfWord o o n2 n2 w (p3pfWord o o n2 n1 w (e o w)))) = _
      have h := stored_flip_read o w n0 x (e o w) (by decide)
      change B o (P o (ffStoredPhaseCut o w) x) (p3pfWord o o n2 n1 w (e o w)) =
          -B o (P o (ffStoredPhaseCut o w) x) (e o w) at h
      rw [stored_flip_read o w n2 x _ (by decide),stored_flip_read o w n1 x _ (by decide),h,neg_neg]

local notation "hQ" => inv (r249P n0)
local notation "kQ" => r248CEnergy n0 n2
local notation "aQ" => r249Amplitude n0 c₀

private theorem amp_one : aQ (c₁).idx = -(𝟙 : QStar) := by
    have hc : c₁ ≠ c₀ := Ne.symm p3pf_children_ne
    rw [r249_amp_other n0 c₀ c₁ hc]
    change -inv (natCast (K := QStar) n1) = -𝟙
    rw [natCast_one,inv_one]

theorem ff_stored_deep_pair (o : N) (w : W) :
    B o (e o (y w)) (P o (ffStoredPhaseCut o w) (e o w)) =
        F (hQ*hQ) * (F (-(hQ*(hQ*hQ))) * F kQ) := by
    have hm := r249_ancestor_matrix_entry o n0 n2 (TreeN.zero_le n2)
        [c₀,c₀] [c₀,c₀,c₀] c₀ c₁ (y w) w aQ aQ
        (r249_amp_balanced _ _) (r249_amp_balanced _ _) rfl
    change B o (e o (y w)) (omegaHaarAngle o (r249Base o n0) (ffStoredPhaseCut o w) (e o w)) = _ at hm
    unfold omegaHaarAngle at hm
    rw [p3da_binary_mode_fixed,← omegaHaarCompletion_reminimize_selfAdjoint,p3da_binary_mode_fixed] at hm
    rw [hm]
    simp only [r249_coeff_cons,r249_coeff_nil,r249_amp_selected,amp_one,mul_one,mul_neg]

theorem ff_stored_deep_self (o : N) (w : W) :
    B o (e o (y w)) (P o (ffStoredPhaseCut o w) (e o (y w))) =
        F (hQ*hQ) * (F (hQ*hQ) * F kQ) := by
    have hm := r249_ancestor_matrix_entry o n0 n2 (TreeN.zero_le n2)
        [c₀,c₀] [c₀,c₀] c₀ c₀ (y w) (y w) aQ aQ
        (r249_amp_balanced _ _) (r249_amp_balanced _ _) rfl
    change B o (e o (y w)) (omegaHaarAngle o (r249Base o n0) (ffStoredPhaseCut o w) (e o (y w))) = _ at hm
    unfold omegaHaarAngle at hm
    rw [p3da_binary_mode_fixed,← omegaHaarCompletion_reminimize_selfAdjoint,p3da_binary_mode_fixed] at hm
    rw [hm]
    simp only [r249_coeff_cons,r249_coeff_nil,r249_amp_selected,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_stored_front_fixed
#print axioms LocalStar.Rootless.ff_stored_cut_axes

#print axioms LocalStar.Rootless.ff_stored_deep_pair
#print axioms LocalStar.Rootless.ff_stored_deep_self
