import ThirdWriteDraft
import WordBoundDraft

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RiseWrite
open JoinedStar StarCompression OtherRoot WordBound StarOverlap

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)
local notation "t" => omegaRealTwo
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => r249Base
local notation "L" => omegaHaarCompletion_rebase
local notation "J" => OmegaHaarNamedEnergyCompletion
local notation "V" => ffMCSibV
local notation "F" => TreeR QStar

def quarter := ofQ (gain o k)

theorem quarter_four : (quarter + quarter) + (quarter + quarter) = (𝟙 : F) := by
    have e := congrArg (fun r : QStar => ofQ r) StarSampling.binary_triple
    rw [StarSampling.four,ofQ_add,ofQ_add,ofQ_one] at e
    exact e

theorem higher_fixed (p r a : N) (n m : TreeN) (hn : TreeN.PathLE k n)
    (hm : TreeN.PathLE n m) (hne : r ≠ a)
    (hpath : OmegaSelectedWordReach o r (r248Arity n) a)
    (x : J p) (h : P p (D a k) x = x) : move p r n m x = x := by
    have he : P p (D a n) x = x := by
      rw [← h,omegaHaarCompletion_reminimize_nested_up p (D a k) (D a n)
        ⟨hn,OmegaSelectedWordReach.origin⟩]
    have hr : P r (D a n) (L p r x) = L p r x := by
      rw [← omegaHaarCompletion_reminimize_rebase,he]
    rw [move,common_fixed r a n m hm hne hpath _ hr,omegaHaarCompletion_rebase_comp,
      omegaHaarCompletion_rebase_id]

variable (p : N) (i : I)
local notation "H" => J p
local notation "w" => tip p i old
local notation "B" => omegaHaarCompletion_pair p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "z₀" => z p i

def reserve := L w p (star w o k (V w o i))

theorem reserve_pair : B (reserve p i) z₀ = quarter ∧
    B (reserve p i) (reserve p i) = quarter := by
    have hh := full_column w o k (TreeN.zero_le _) i
    have hv : P w (D w o) (V w o i) = V w o i := r249_eval_fixed w o [] i
    have hu : omegaHaarCompletion_pair w (V w o i) (V w o i) = 𝟙 := r249_eval_unit w o [] i
    have ht : omegaHaarCompletion_pair w (star w o k (V w o i)) (V w o i) = quarter := by
      have ha := congrArg (fun x => omegaHaarCompletion_pair w x (V w o i)) hh
      rw [omegaHaarCompletion_reminimize_selfAdjoint,hv,omegaHaarCompletion_pair_scale_left,
        hu,mul_one] at ha
      exact ha
    change B (L w p (star w o k (V w o i))) (L w p (V w o i)) = quarter ∧ _
    rw [r252_rebase_pair,ht,reserve,r252_rebase_pair,← star_pair,star_idem,ht]
    exact ⟨rfl,rfl⟩

def allowed (a : N) := a = w ∨ a = v p i ∨ a = p

theorem path (r : N) (h : allowed p i r) (n : TreeN) (j : I) :
    r ≠ omegaStep o w j.idx ∧
    OmegaSelectedWordReach o r (r248Arity n) (omegaStep o w j.idx) := by
    let l := liftChild o n (TreeN.zero_le _)
    let e : I := ⟨o,TreeN.zero_lt_succ _⟩
    rcases h with rfl | rfl | rfl
    · refine ⟨fun h => ?_, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[l j],rfl⟩⟩
      have he := omega_no_forward_cycle o w [j.idx] h.symm
      cases he
    · refine ⟨fun h => ?_, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[l j,l e],rfl⟩⟩
      have he := omega_no_forward_cycle o (v p i) [j.idx,o] h.symm
      cases he
    · refine ⟨fun h => ?_, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[l j,l e,l i],rfl⟩⟩
      have he := omega_no_forward_cycle o r [j.idx,o,i.idx] h.symm
      cases he

theorem reserve_fixed (r : N) (h : allowed p i r)
    (n m : TreeN) (hn : TreeN.PathLE k n) (hm : TreeN.PathLE n m) :
    move p r n m (reserve p i) = reserve p i := by
    have hf (j : I) (x : H) (hx : P p (cut w o k j) x = x) :
        move p r n m x = x :=
      higher_fixed p r _ n m hn hm (path p i r h n j).1 (path p i r h n j).2 _ hx
    have ha (x y : H) : move p r n m (A x y) = A (move p r n m x) (move p r n m y) := by
      unfold move
      rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]
    unfold reserve star
    generalize Child.enum (r248Arity o) = l
    induction l with
    | nil =>
      apply hf i
      rw [← omegaHaarCompletion_reminimize_rebase]
      exact congrArg (L w p) (omegaHaarCompletion_reminimize_zero w _)
    | cons j l ih =>
      rw [family_cons,omegaHaarCompletion_rebase_add,ha,ih,hf j]
      rw [← omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_reminimize_idem]

def pathword (l : Schedule) :=
    admissible k l ∧ ∀ j, InL j l → allowed p i j.1

theorem retained (l : Schedule) (h : pathword p i l) :
    run p l (reserve p i) = reserve p i := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hh := h.1 j (Or.inl rfl)
      have hs : pathword p i l :=
        ⟨fun a ha => h.1 a (Or.inr ha),fun a ha => h.2 a (Or.inr ha)⟩
      rw [run,ih hs,reserve_fixed p i _ (h.2 j (Or.inl rfl)) _ _ hh.1 hh.2]

theorem read (l : Schedule) (h : pathword p i l) (x : H) :
    B (reserve p i) (run p l x) = B (reserve p i) x := by
    have hh := run_pair p l (reserve p i) x
    rw [retained p i l h] at hh
    exact hh

theorem distance (l : Schedule) (h : pathword p i l) :
    𝟙 ≤ r73HaarSqDist p (run p l z₀) (G z₀) := by
    let d := omegaHaarCompletion_difference p (run p l z₀) (G z₀)
    let e := A (reserve p i) (reserve p i)
    have hd : B (reserve p i) d = quarter + quarter := by
      unfold d
      rw [omegaHaarCompletion_pair_difference_right,read p i l h,omegaHaarCompletion_pair_neg_right,
          (reserve_pair p i).1,neg_neg]
    have he : B e d = 𝟙 := by
      unfold e
      rw [omegaHaarCompletion_pair_add_left,hd,quarter_four]
    have hh : B e e = 𝟙 := by
      unfold e
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        (reserve_pair p i).2,quarter_four]
    have hk := omegaHaarCompletion_energy_nonneg p (omegaHaarCompletion_difference p d e)
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right p d d e,omegaHaarCompletion_pair_difference_right p e d e,
        omegaHaarCompletion_pair_comm p d e,he,hh,add_neg_cancel,neg_zero,add_zero] at hk
    have hu := TreeR.add_le_add_right 𝟙 hk
    rw [zero_add,add_assoc,neg_add_cancel,add_zero,omegaHaarCompletion_pair_self] at hu
    exact hu

theorem no_reverse (l : Schedule) (h : pathword p i l) :
    run p l z₀ ≠ G z₀ := by
    intro he
    have hh := distance p i l h
    rw [he,r73HaarSqDist,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left] at hh
    exact TreeR.not_lt_of_le hh TreeR.zero_lt_one

theorem no_write (l : Schedule) (h : pathword p i l) :
    ¬ ∀ a b, run p l (MutualRead.prep p i a b) =
      ThirdWrite.write p i (MutualRead.prep p i a b) := by
    intro hx
    have ha (x y : H) : run p l (A x y) = A (run p l x) (run p l y) := by
      clear h hx
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [run,run,run,ih]
        unfold move
        rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]
    have hg : A (MutualRead.prep p i true true) (MutualRead.prep p i false false) = A z₀ z₀ := by
      apply omegaHaarCompletion_pair_ext p
      intro u
      change B u (A (A z₀ (A (Interleave.lost p i) (ReverseRead.lost p i)))
        (A z₀ (A (G (Interleave.lost p i)) (G (ReverseRead.lost p i))))) = _
      simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right]
      rw [add_add_add_comm,← neg_add,add_neg_cancel,add_zero]
    have hb : run p l (A z₀ z₀) = ThirdWrite.write p i (A z₀ z₀) := by
      rw [← hg,ha,ThirdWrite.write_add,hx,hx]
    rw [ha,ThirdWrite.write_add,ThirdWrite.write_ref] at hb
    apply no_reverse p i l h
    apply omegaHaarCompletion_pair_ext p
    intro x
    have hh := congrArg (B x) hb
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        ← omegaRealTwo_mul_eq_add,← omegaRealTwo_mul_eq_add] at hh
    exact TreeR.mul_left_cancel_of_ne Interleave.two_ne hh

end LocalStar.Rootless.RiseWrite
