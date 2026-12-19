import TurnBoundDraft
import EdgeLiftDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.GridCommute
open Energy StarCompression OtherRoot

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "I" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Q" => r249Base
local notation "J" k => Child (r248Arity k)
local notation "C" => OmegaInCone o

def part (u : N) (n m : TreeN) (a : I) : Prop :=
    a = Q u n ∨ ∃ i : J n, a = cut u n m i

def compatible (a d : I) : Prop :=
    OmegaHaarAnchorLE d a ∨ R251EdgeDisjoint a d

theorem part_cone (u : N) (n m : TreeN) (a : I) (ha : part u n m a) : C u a.root := by
    rcases ha with rfl | ⟨i,rfl⟩
    · exact ⟨[],rfl⟩
    · exact ⟨[i.idx],rfl⟩

theorem reverse_root (u v : N) (n m : TreeN) (a : I) (ha : part u n m a)
    (h : ¬ C v u) (hv : C v a.root) : a.root = v := by
    rcases ha with rfl | ⟨i,rfl⟩
    · exact (h hv).elim
    · exact (omega_inCone_step_back_or_root o v u i.idx hv).resolve_left h

theorem selected_cone (u v : N) (q : TreeN) (h : OmegaSelectedWordReach o u q v) :
    C u v := by
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
    exact ⟨ArityEmbedding.wordOmega w,hw⟩

theorem separated_parts (u v : N) (n m r t : TreeN)
    (h : ¬ C v u) (g : ¬ C u v)
    (a d : I) (ha : part u n m a) (hd : part v r t d) : R251EdgeDisjoint a d := by
    have hu := part_cone u n m a ha
    have hv := part_cone v r t d hd
    apply r251_disjoint_of_no_reach
    · intro he
      have hh := reverse_root v u r t d hd g
        (omegaConfluentCone_trans u a.root d.root hu (selected_cone _ _ _ he))
      rw [hh] at hv
      exact h hv
    · intro he
      have hh := reverse_root u v n m a ha h
        (omegaConfluentCone_trans v d.root a.root hv (selected_cone _ _ _ he))
      rw [hh] at hu
      exact g hu

theorem ordered_parts (u v : N) (n m r t : TreeN)
    (h : ¬ C v u) (hr : TreeN.PathLE r t) (ht : TreeN.PathLE t n)
    (hn : TreeN.PathLE n m) (a d : I) (ha : part u n m a) (hd : part v r t d) :
    compatible a d := by
    have hda : TreeN.PathLE d.b a.b := by
      have h₁ : TreeN.PathLE d.b t := by
        rcases hd with rfl | ⟨j,rfl⟩
        · exact hr
        · exact TreeN.le_refl _
      have h₂ : TreeN.PathLE n a.b := by
        rcases ha with rfl | ⟨i,rfl⟩
        · exact TreeN.le_refl _
        · exact hn
      exact TreeN.le_trans h₁ (TreeN.le_trans ht h₂)
    rcases r251_reach_or_not a.root d.root (r248Arity a.b) with hh | hh
    · exact Or.inl ⟨hda,hh⟩
    · right
      apply r251_disjoint_of_no_reach a d hh
      intro he
      have hv := part_cone v r t d hd
      have hw := selected_cone _ _ _ he
      have heq := reverse_root u v n m a ha h (omegaConfluentCone_trans _ _ _ hv hw)
      rw [heq] at hw hh
      rw [omegaInCone_antisymm _ _ hv hw] at hh
      exact hh .origin

theorem projection (p : N) (a d : I) (h : compatible a d) (x : H p) :
    P p a (P p d x) = P p d (P p a x) := by
    rcases h with hn | hd
    · rw [omegaHaarCompletion_reminimize_nested_up p d a hn,
        omegaHaarCompletion_reminimize_nested_down p d a hn]
    · rw [omegaHaarCompletion_reminimize_disjoint_zero p a d x hd,
        omegaHaarCompletion_reminimize_disjoint_zero p d a x (r185AnchorDisjoint_symm a d hd)]

theorem through_turn (u : N) (n m : TreeN) (T : H u → H u)
    (hz : T (Z u) = Z u)
    (ha : ∀ x y, T (A u x y) = A u (T x) (T y))
    (hs : ∀ x, T (S u omegaRealTwo x) = S u omegaRealTwo (T x))
    (hd : ∀ x y, T (D u x y) = D u (T x) (T y))
    (hc : ∀ a, part u n m a → ∀ x, T (P u a x) = P u a (T x))
    (x : H u) : T (turn u n m x) = turn u n m (T x) := by
    have hf : ∀ L : List (J n), T (family u n m L x) = family u n m L (T x) := by
      intro L
      induction L with
      | nil => exact hz
      | cons i L ih =>
        rw [family_cons,family_cons,ha,ih,hc _ (Or.inr ⟨i,rfl⟩)]
    unfold turn omegaHaarCompletion_reflection star
    rw [hd,hs,hc _ (Or.inl rfl),hd,hs,hf]

theorem through_projection (p v : N) (r t : TreeN) (a : I)
    (hc : ∀ d, part v r t d → compatible a d) (x : H p) :
    P p a (move p v r t x) = move p v r t (P p a x) := by
    unfold move
    rw [← omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_reminimize_rebase p v]
    exact congrArg (R v p) (through_turn v r t (P v a)
      (omegaHaarCompletion_reminimize_zero v a) (omegaHaarCompletion_reminimize_add v a)
      (fun z => omegaHaarCompletion_reminimize_scale v a z omegaRealTwo)
      (omegaHaarCompletion_reminimize_difference v a)
      (fun d hd => projection v a d (hc d hd)) _)

theorem rebase (p q v : N) (r t : TreeN) (x : H p) :
    R p q (move p v r t x) = move q v r t (R p q x) := by
    unfold move
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_comp]

theorem exchange (p u v : N) (n m r t : TreeN)
    (hc : ∀ a d, part u n m a → part v r t d → compatible a d) (x : H p) :
    move p u n m (move p v r t x) = move p v r t (move p u n m x) := by
    have hi := move_pair u v r t
    have hd : ∀ y z : H u, move u v r t (D u y z) =
        D u (move u v r t y) (move u v r t z) := by
      intro y z
      unfold omegaHaarCompletion_difference
      rw [EdgeLift.maps_add u _ hi,TurnBound.move_neg]
    have hm := through_turn u n m (move u v r t)
      (EdgeLift.maps_zero u _ hi) (EdgeLift.maps_add u _ hi)
      (EdgeLift.maps_scale u _ hi omegaRealTwo) hd
      (fun a ha y => (through_projection u v r t a (fun d hd' => hc a d ha hd') y).symm)
    change R u p (turn u n m (R p u (move p v r t x))) =
      move p v r t (R u p (turn u n m (R p u x)))
    rw [rebase p u v r t,← hm,rebase u p v r t]

theorem commute (p u v : N) (n r : TreeN) (h : ¬ C v u) (hr : TreeN.PathLT r n)
    (x : H p) :
    move p u n (s n) (move p v r (s r) x) = move p v r (s r) (move p u n (s n) x) :=
    exchange p u v n (s n) r (s r)
      (ordered_parts u v n (s n) r (s r) h (TreeN.le_succ r)
        (TreeN.succ_le_of_lt hr) (TreeN.le_succ n)) x

theorem disjoint (p u v : N) (n m r t : TreeN) (h : ¬ C v u) (g : ¬ C u v)
    (x : H p) :
    move p u n m (move p v r t x) = move p v r t (move p u n m x) :=
    exchange p u v n m r t
      (fun a d ha hd => Or.inr (separated_parts u v n m r t h g a d ha hd)) x

end LocalStar.Rootless.GridCommute
