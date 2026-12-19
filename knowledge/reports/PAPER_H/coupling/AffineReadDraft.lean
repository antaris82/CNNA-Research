import MutualReadDraft

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.AffineRead
open JoinedStar JoinedMean SharedTicks MutualRead

local notation "o" => TreeN.zero
local notation "I" => Child (r248Arity o)

variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "M" => keep p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "u" => M (U (Interleave.lost p i))
local notation "v" => M (V (ReverseRead.lost p i))
local notation "X" => prep p i

def Preserves (F : H → H) := ∀ w x y z, A w x = A y z → A (F w) (F x) = A (F y) (F z)

theorem rectangle : A (X false false) (X true true) = A (X false true) (X true false) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  simp only [prep,omegaHaarCompletion_pair_add_right]
  rw [add_add_add_comm,add_add_add_comm (B t (z p i))
    (B t (signed p false (Interleave.lost p i)) + B t (signed p true (ReverseRead.lost p i)))]
  rw [add_add_add_comm (B t (signed p false (Interleave.lost p i))),
    add_add_add_comm (B t (signed p false (Interleave.lost p i))) (B t (signed p true (ReverseRead.lost p i))),
    add_comm (B t (signed p false (ReverseRead.lost p i)))]

private theorem lower_sum (x y : H) : M (V (A x y)) = A (M (V x)) (M (V y)) := by
  unfold W1
  rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add,
    Interleave.keep_add]

private theorem cancel (x y : H) (h : A x x = A y y) : x = y := by
  apply omegaHaarCompletion_pair_ext p
  intro z'
  apply TreeR.mul_left_cancel_of_ne Interleave.two_ne
  rw [omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add,
    ← omegaHaarCompletion_pair_add_right,← omegaHaarCompletion_pair_add_right,h]

theorem parity_obstruction (F : H → H) (c : Bool)
    (h : ∀ a b, ∃ j, F (X a b) = X j (b ^^ (a ^^ c))) : ¬ Preserves p F := by
  intro hf
  obtain ⟨j,hj⟩ := h false false
  obtain ⟨l,hl⟩ := h true true
  obtain ⟨m,hm⟩ := h false true
  obtain ⟨n,hn⟩ := h true false
  have he := congrArg (fun x => M (V x))
    (hf _ _ _ _ (rectangle p i))
  rw [lower_sum,lower_sum,hj,hl,hm,hn,lower_output,lower_output,lower_output,lower_output] at he
  have hsame : M (V (X j false)) = M (V (X j true)) := by
    rw [lower_output,lower_output]
    cases c
    · exact cancel p _ _ he
    · exact (cancel p _ _ he).symm
  have hp := (on_off p i j true).2.mpr rfl
  unfold down at hp
  rw [← hsame] at hp
  exact Bool.noConfusion ((on_off p i j false).2.mp hp)

variable (f g : OmegaHaarNamedEnergyCompletion p → Prop) (c d : Bool)

theorem no_round (hf : Responds p i f u c) (hg : Responds p i g v d) :
    ¬ ∃ F, Preserves p F ∧ ∀ a b, Round p i f g (X a b) (F (X a b)) := by
  rintro ⟨F,hF,h⟩
  apply parity_obstruction p i F c _ hF
  intro a b
  exact ⟨_,(round_iff p i f g c d hf hg a b _).mp (h a b)⟩

theorem no_sweep (hf : Responds p i f u c) (hg : Responds p i g v d) :
    ¬ ∃ F, Preserves p F ∧ ∀ a b, Sweep p i f g (X a b) (F (X a b)) := by
  rintro ⟨F,hF,h⟩
  apply parity_obstruction p i F c _ hF
  intro a b
  exact ⟨_,(sweep_iff p i f g c d hf hg a b _).mp (h a b)⟩

theorem no_reverse (hf : Responds p i f u c) (hg : Responds p i g v d) :
    ¬ ∃ F, Preserves p F ∧ ∀ a b, Reverse p i f g (X a b) (F (X a b)) := by
  rintro ⟨F,hF,h⟩
  apply no_sweep p i f g c d hf hg
  refine ⟨fun x => F (F x), fun _ _ _ _ he => hF _ _ _ _ (hF _ _ _ _ he),?_⟩
  have hh (a b : Bool) := (reverse_iff p i f g c d hf hg a b _).mp (h a b)
  intro a b
  change Sweep p i f g (X a b) (F (F (X a b)))
  rw [sweep_iff p i f g c d hf hg,hh,hh]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem affine_preserves (w : H) (L : H → H)
    (h : ∀ x y, L (A x y) = A (L x) (L y)) : Preserves p (fun x => A w (L x)) := by
  intro a b j l he
  apply omegaHaarCompletion_pair_ext p
  intro t
  simp only [omegaHaarCompletion_pair_add_right]
  rw [add_add_add_comm,add_add_add_comm (B t w) (B t (L j)),
    ← omegaHaarCompletion_pair_add_right p t (L a),← h,he,h,
    omegaHaarCompletion_pair_add_right]

end LocalStar.Rootless.AffineRead
