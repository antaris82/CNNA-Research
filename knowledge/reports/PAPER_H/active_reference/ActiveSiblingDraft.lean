import RelativePhaseDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ActiveSibling
open JoinedStar JoinedMean SharedTicks StarCompression StarResonance OtherRoot RelativePhase

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => r249Base
local notation "L" => omegaHaarCompletion_rebase
local notation "r" => ref p i
local notation "z₀" => z p i
local notation "s" => tip p i peer
local notation "w" => tip p i old
local notation "C" => ThirdWrite.write p i

def peerWrite := move p s o o

theorem peer_reverse : peerWrite p i r = G r := by
    change L s p (turn s o o (L p s (L s p (ffMCSibV s o i)))) =
      G (L s p (ffMCSibV s o i))
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
        ThirdWrite.reverse_ref,omegaHaarCompletion_rebase_neg]

theorem peer_passive (x : H) (h : P p (D s o) x = Z) :
    peerWrite p i x = x := by
    have he : P s (D s o) (L p s x) = omegaHaarCompletion_zero s := by
      rw [← omegaHaarCompletion_reminimize_rebase,h]
      apply (omegaHaarCompletion_pair_definite _ _).mp
      rw [r252_rebase_pair,omegaHaarCompletion_pair_zero_left]
    unfold peerWrite move
    rw [ThirdWrite.on_kernel s _ he,omegaHaarCompletion_rebase_comp,
        omegaHaarCompletion_rebase_id]

theorem old_passive : peerWrite p i z₀ = z₀ := by
    apply peer_passive
    have hz : P p (D w o) z₀ = z₀ :=
      mode_fixed p i old _ OmegaSelectedWordReach.origin
    have hd : R251EdgeDisjoint (D s o) (D w o) :=
      p3gp_sibling_disjoint (v p i) o o TreeN.one o (fun h => TreeN.zero_ne_one h.symm)
    rw [← hz,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd]

theorem peer_pairs (x : H) :
    B r (peerWrite p i x) = -B r x ∧ B z₀ (peerWrite p i x) = B z₀ x := by
    have he := move_pair p s o o r x
    have hf := move_pair p s o o z₀ x
    change B (peerWrite p i r) (peerWrite p i x)=B r x at he
    change B (peerWrite p i z₀) (peerWrite p i x)=B z₀ x at hf
    rw [peer_reverse,omegaHaarCompletion_pair_neg_left] at he
    rw [old_passive] at hf
    exact ⟨by rw [← he,neg_neg],hf⟩

theorem peer_relative (x : H) :
    relative p i (peerWrite p i x) = -relative p i x := by
    rw [relative,(peer_pairs p i x).1,(peer_pairs p i x).2,neg_mul]
    rfl

def matched (x : H) := peerWrite p i (C x)

theorem matched_pairs (x : H) :
    B r (matched p i x) = -B r x ∧ B z₀ (matched p i x) = -B z₀ x := by
    have hr := ThirdWrite.write_pair p i r x
    rw [(fixed p i).2.2] at hr
    have hz := (ThirdWrite.ref_safe p i x).2.2
    exact ⟨by rw [matched,(peer_pairs p i (C x)).1,hr],
      by rw [matched,(peer_pairs p i (C x)).2,hz]⟩

theorem matched_relative (x : H) :
    relative p i (matched p i x) = relative p i x := by
    rw [matched,peer_relative,(covariant p i x).2.2,neg_neg]

theorem reverse_relative (x : H) :
    relative p i (C (peerWrite p i x)) = relative p i x := by
    rw [(covariant p i (peerWrite p i x)).2.2,peer_relative,neg_neg]

theorem matched_reference_moves : matched p i r = G r := by
    rw [matched,(fixed p i).2.2,peer_reverse]

theorem matched_old_moves : matched p i z₀ = G z₀ := by
    unfold matched
    rw [ThirdWrite.write_ref]
    unfold peerWrite move
    rw [omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]
    exact congrArg G (old_passive p i)

def iterateMatched : TreeN → H → H
    | .zero, x => x
    | .succ n, x => matched p i (iterateMatched n x)

theorem repeat_relative (n : TreeN) (x : H) :
    relative p i (iterateMatched p i n x) = relative p i x := by
    induction n with
    | nil => rfl
    | cons u n ih =>
      cases u
      rw [iterateMatched,matched_relative,ih]

theorem repeat_no_birth (n : TreeN) (x : H) (hx : relative p i x = 𝟘) :
    relative p i (iterateMatched p i n x) = 𝟘 := by
    rw [repeat_relative,hx]

theorem erased_discrimination (x : H) (hx : relative p i x = 𝟘) :
    relative p i (peerWrite p i x) = 𝟘 ∧ relative p i (C x) = 𝟘 := by
    rw [peer_relative,(covariant p i x).2.2,hx,neg_zero]
    exact ⟨rfl,rfl⟩

end LocalStar.Rootless.ActiveSibling
