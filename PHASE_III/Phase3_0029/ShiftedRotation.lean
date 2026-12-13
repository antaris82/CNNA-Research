import Phase3_0029.ShiftedStreams
import Phase3_0029.ParallelEndpoint

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (p3gTwice n))
local notation "S" => (fun c n => p3gSquareSum (p3gStreamCoeff c) n)

theorem p3ac_shift_congr (m : TreeN → Bool) (a d a' d' : CSeq QStar) (c f : P3gStreams)
    (ha : mkR a = mkR a') (hd : mkR d = mkR d') (hc : ∀ i, p3gStreamCoeff c i = p3gStreamCoeff f i) (i : TreeN) :
    p3gStreamCoeff (p3acShiftStreams m a d c) i = p3gStreamCoeff (p3acShiftStreams m a' d' f) i := by
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change p3gStreamCoeff (p3acShiftStreams m a d c) TreeN.zero = p3gStreamCoeff (p3acShiftStreams m a' d' f) TreeN.zero
      simp only [p3ac_shift_zero,hc]
    | cons u n =>
      cases u
      change p3gStreamCoeff (p3acShiftStreams m a d c) (ev (TreeN.succ n)) = p3gStreamCoeff (p3acShiftStreams m a' d' f) (ev (TreeN.succ n))
      simp only [p3ac_shift_even,ha,hd,hc]
  · simp only [p3ac_shift_odd,ha,hd,hc]

theorem p3ac_shift_odd_sum_converges (c : P3gStreams) (L : TreeR QStar)
    (h : TreeR.ConvergesTo (fun n => S c (ev n)) L) : TreeR.ConvergesTo (fun n => S c (od n)) L := by
  intro k
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun n hn => ⟨?_,?_⟩⟩
  · exact TreeR.le_trans (p3ac_shift_le_next_even c n) (hN (TreeN.succ n) (TreeN.le_trans hn (TreeN.le_succ n))).1
  · exact TreeR.le_trans (hN n hn).2 (TreeR.add_le_add_right (ofQ (eps k)) (p3ac_even_le_shift c n))

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ

def p3acNamedRotation (m : TreeN → Bool) (a d : CSeq QStar) (h : mkR a*mkR a+mkR d*mkR d = 𝟙) : V → V :=
  Quotient.lift (fun D => p3hPairClass o b x ρ (p3acShiftBlock D m a d h)) (by
    intro D F he
    apply Quotient.sound
    apply p3g_block_limit_congr o b x ρ
    exact p3ac_shift_congr m a d a d D.streams F.streams rfl rfl (p3g_block_limit_injective_classes o b x ρ D F he))

local notation "G" => p3acNamedRotation o b x ρ

theorem p3ac_rotation_zero (m : TreeN → Bool) (a d : CSeq QStar) (h : mkR a*mkR a+mkR d*mkR d = 𝟙) (A : V) :
    c (G m a d h A) TreeN.zero = c A TreeN.zero := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) TreeN.zero) (p3gBlockLimit o b x ρ (p3acShiftBlock D m a d h)) = omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) TreeN.zero) (p3gBlockLimit o b x ρ D)
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient]
    exact p3ac_shift_zero m a d D.streams

theorem p3ac_rotation_even (m : TreeN → Bool) (a d : CSeq QStar) (h : mkR a*mkR a+mkR d*mkR d = 𝟙) (A : V) (n : TreeN) :
    c (G m a d h A) (ev (TreeN.succ n)) = if m n then mkR a*c A (ev (TreeN.succ n))+mkR d*c A (od n) else c A (ev (TreeN.succ n)) := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (ev (TreeN.succ n))) (p3gBlockLimit o b x ρ (p3acShiftBlock D m a d h)) = if m n then mkR a*omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (ev (TreeN.succ n))) (p3gBlockLimit o b x ρ D)+mkR d*omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (od n)) (p3gBlockLimit o b x ρ D) else omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (ev (TreeN.succ n))) (p3gBlockLimit o b x ρ D)
    simp only [p3g_block_limit_coefficient]
    exact p3ac_shift_even m a d D.streams n

theorem p3ac_rotation_odd (m : TreeN → Bool) (a d : CSeq QStar) (h : mkR a*mkR a+mkR d*mkR d = 𝟙) (A : V) (n : TreeN) :
    c (G m a d h A) (od n) = if m n then mkR a*c A (od n)+ -(mkR d*c A (ev (TreeN.succ n))) else c A (od n) := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (od n)) (p3gBlockLimit o b x ρ (p3acShiftBlock D m a d h)) = if m n then mkR a*omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (od n)) (p3gBlockLimit o b x ρ D)+ -(mkR d*omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (ev (TreeN.succ n))) (p3gBlockLimit o b x ρ D)) else omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) (od n)) (p3gBlockLimit o b x ρ D)
    simp only [p3g_block_limit_coefficient]
    exact p3ac_shift_odd m a d D.streams n

theorem p3ac_named_rotation_energy (m : TreeN → Bool) (a d : CSeq QStar) (h : mkR a*mkR a+mkR d*mkR d = 𝟙) (A : V) :
    E (G m a d h A) (G m a d h A) = E A A := by
  induction A using Quotient.ind with
  | _ D =>
    let F := p3acShiftBlock D m a d h
    have hF := p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ F)
    have hD := p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ D)
    simp only [p3g_block_partial_energy] at hF hD
    have hF' := p3ac_shift_odd_sum_converges F.streams _ hF
    have hD' := p3ac_shift_odd_sum_converges D.streams _ hD
    have he : (fun n => S F.streams (od n)) = (fun n => S D.streams (od n)) := funext (p3ac_shift_prefix_invariant m a d D.streams h)
    rw [he] at hF'
    change omegaHaarCompletion_pair o (p3gBlockLimit o b x ρ F) (p3gBlockLimit o b x ρ F) = omegaHaarCompletion_pair o (p3gBlockLimit o b x ρ D) (p3gBlockLimit o b x ρ D)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    exact TreeR.limit_unique hF' hD'

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ac_shift_congr
#print axioms LocalStar.Rootless.p3ac_shift_odd_sum_converges
#print axioms LocalStar.Rootless.p3acNamedRotation
#print axioms LocalStar.Rootless.p3ac_rotation_zero
#print axioms LocalStar.Rootless.p3ac_rotation_even
#print axioms LocalStar.Rootless.p3ac_rotation_odd
#print axioms LocalStar.Rootless.p3ac_named_rotation_energy
