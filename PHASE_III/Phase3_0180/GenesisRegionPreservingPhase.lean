import Phase3_0179.GenesisRegionalSeparation
import Phase3_0174.GenesisHaarNonRelaxation
import Phase3_0149.ComplementReflectionWords
import Phase3_0115.PrimitiveObservation

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "J" => omegaHaarCompletion_rebase
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "R" => omegaHaarCompletion_reflection
local notation "I" => cnnaMemory_iter
local notation "U" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "g" => ffRegionalSeparationSite
local notation "u" => OmegaHaarAnchorIndex.root (ffPhaseOutput ffRegionalSeparationSite)
local notation "v" => ffRegionalSeparationSite.node
local notation "c" => p3daBinaryChild
local notation "e₀" => (p3daBinaryMode u [])
local notation "e₁" => (p3daBinaryMode u [c])

def ffReturningPhasePartner : OmegaHaarAnchorIndex := ffHaarMixCut u

def ffReturningPhaseWord : List OmegaHaarAnchorIndex :=
  [ffReturningPhasePartner,ffPhaseOutput g,ffReturningPhasePartner,ffPhaseOutput g,ffReturningPhasePartner]

def ffReturningPhaseStep (p : N) (x : H p) : H p :=
  p3dbFive p (ffPhaseOutput g) ffReturningPhasePartner x

theorem ff_returning_phase_is_five (p : N) (x : H p) :
    ffReturningPhaseStep p x =
      R p ffReturningPhasePartner (R p (ffPhaseOutput g)
        (R p ffReturningPhasePartner (R p (ffPhaseOutput g) (R p ffReturningPhasePartner x)))) := rfl

theorem ff_returning_phase_rebase (p q : N) (x : H p) :
    J p q (ffReturningPhaseStep p x) = ffReturningPhaseStep q (J p q x) := by
  simp only [ff_returning_phase_is_five,omegaHaarCompletion_reflection_rebase]

theorem ff_returning_phase_self_adjoint (p : N) (x y : H p) :
    B p (ffReturningPhaseStep p x) y = B p x (ffReturningPhaseStep p y) := by
  have hh := p3db_five_pair p (ffPhaseOutput g) ffReturningPhasePartner x (ffReturningPhaseStep p y)
  change B p (ffReturningPhaseStep p x) (ffReturningPhaseStep p (ffReturningPhaseStep p y)) = _
    at hh
  rw [show ffReturningPhaseStep p (ffReturningPhaseStep p y) = y from
    p3db_five_involution p _ _ y] at hh
  exact hh

private theorem ff_returning_local_range (x : H u) (hx : P u (ffPhaseOutput g) x = x) :
    P u (ffPhaseOutput g) (ffReturningPhaseStep u x) = ffReturningPhaseStep u x :=
  p3db_five_binary_return u x hx

theorem ff_returning_phase_range (p : N) (x : H p) (hx : P p (ffPhaseOutput g) x = x) :
    P p (ffPhaseOutput g) (ffReturningPhaseStep p x) = ffReturningPhaseStep p x := by
  let y := J p u x
  have hxy : J u p y = x := by
    change J u p (J p u x) = x
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
  have hy : P u (ffPhaseOutput g) y = y := by
    change P u (ffPhaseOutput g) (J p u x) = J p u x
    rw [← omegaHaarCompletion_reminimize_rebase,hx]
  have h := congrArg (J u p) (ff_returning_local_range y hy)
  rw [omegaHaarCompletion_reminimize_rebase,ff_returning_phase_rebase,hxy] at h
  exact h

theorem ff_returning_phase_commutes (p : N) (x : H p) :
    P p (ffPhaseOutput g) (ffReturningPhaseStep p x) =
      ffReturningPhaseStep p (P p (ffPhaseOutput g) x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hz := ff_returning_phase_range p (P p (ffPhaseOutput g) z)
    (omegaHaarCompletion_reminimize_idem p _ z)
  have hx := ff_returning_phase_range p (P p (ffPhaseOutput g) x)
    (omegaHaarCompletion_reminimize_idem p _ x)
  calc
    _ = B p (ffReturningPhaseStep p (P p (ffPhaseOutput g) z)) x := by
      rw [← omegaHaarCompletion_reminimize_selfAdjoint,ff_returning_phase_self_adjoint]
    _ = B p (ffReturningPhaseStep p (P p (ffPhaseOutput g) z)) (P p (ffPhaseOutput g) x) := by
      rw [← omegaHaarCompletion_reminimize_selfAdjoint p (ffPhaseOutput g),hz]
    _ = _ := by
      rw [ff_returning_phase_self_adjoint,omegaHaarCompletion_reminimize_selfAdjoint,hx]

private theorem ff_returning_mode_reanchor (w : R248Word o) :
    r249Eval v o (ListOps.appL w [ffRegionalSeparationSite.out]) c =
      J u v (p3daBinaryMode u w) := by
  change r228Block v (r249Base v o) (ListOps.appL w [ffRegionalSeparationSite.out]) (r249Amplitude o c) =
    J u v (r228Block u (r249Base u o) w (r249Amplitude o c))
  have hb := r249_amp_balanced o c
  rw [r228_block_reanchor v (r249Base v o) _ _ hb,r228_block_reanchor u (r249Base u o) _ _ hb]
  let q := omegaSelectedWordNode o u w
  have hw : omegaSelectedWordNode o v (ListOps.appL w [ffRegionalSeparationSite.out]) = q :=
    omegaSelectedWordNode_appL o v w [ffRegionalSeparationSite.out]
  change r228Block v ⟨omegaSelectedWordNode o v (ListOps.appL w [ffRegionalSeparationSite.out]),o⟩ [] (r249Amplitude o c) =
    J u v (r228Block u ⟨q,o⟩ [] (r249Amplitude o c))
  rw [hw,← r249_ancestor_rebase v q o _ hb,← r249_ancestor_rebase u q o _ hb]
  unfold r248Ancestor
  rw [omegaHaarCompletion_rebase_comp]

theorem ff_returning_modes_on_outlet (p : N) :
    X p g o = J u p e₀ ∧ X p g (s o) = J u p e₁ := by
  constructor
  · have h := congrArg (J v p) (ff_returning_mode_reanchor [])
    rw [omegaHaarCompletion_rebase_comp] at h
    exact h
  · have h := congrArg (J v p) (ff_returning_mode_reanchor [c])
    rw [omegaHaarCompletion_rebase_comp] at h
    exact h

private def den : QStar := natCast (s (s (s (s TreeN.one))))
private def qA : QStar := -(natCast (s (s TreeN.one))*inv den)
private def qB : QStar := natCast (s (s (s TreeN.one)))*inv den

theorem ff_returning_phase_root_row (p : N) :
    B p (X p g o) (ffReturningPhaseStep p (X p g o)) = ofQ qA ∧
    B p (X p g o) (ffReturningPhaseStep p (X p g (s o))) = ofQ qB := by
  obtain ⟨h0,h1⟩ := ff_returning_modes_on_outlet p
  have hm : ffReturningPhaseStep u e₀ = A u (S u (ofQ qA) e₀) (S u (ofQ qB) e₁) :=
    ff_haar_packet_b_exact u
  have h01 : B u e₀ e₁ = 𝟘 := p3da_binary_mode_orth u [] [c] (by decide)
  have h10 : B u e₁ e₀ = 𝟘 := p3da_binary_mode_orth u [c] [] (by decide)
  constructor
  · rw [h0,← ff_returning_phase_rebase,r252_rebase_pair,hm,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      p3da_binary_mode_unit,h01,mul_one,mul_zero,add_zero]
  · rw [h0,h1,← ff_returning_phase_rebase,r252_rebase_pair,
      ← ff_returning_phase_self_adjoint,omegaHaarCompletion_pair_comm,hm,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,h10,p3da_binary_mode_unit,mul_zero,mul_one,zero_add]

private theorem returnWordPairLinear (p : N) (x y z : H p) (t : TreeR QStar) :
    B p z (ffReturningPhaseStep p (A p x (S p t y))) =
      B p z (ffReturningPhaseStep p x) + t*B p z (ffReturningPhaseStep p y) := by
  rw [← ff_returning_phase_self_adjoint,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,ff_returning_phase_self_adjoint,ff_returning_phase_self_adjoint]

theorem ff_returning_phase_amplitude (p : N) (t : TreeR QStar) :
    B p (X p g o) (ffReturningPhaseStep p (ffPersistentPhasePacket p g o t)) =
      ofQ qA + t*ofQ qB := by
  unfold ffPersistentPhasePacket
  rw [returnWordPairLinear,(ff_returning_phase_root_row p).1,(ff_returning_phase_root_row p).2]

def ffReturningPhaseWeight (p : N) (x : H p) : TreeR QStar :=
  let a := B p (X p g o) (ffReturningPhaseStep p x)
  a*a

def ffReturningPhaseValues (p : N) (n : TreeN) (t : TreeR QStar) : TreeR QStar :=
  ffReturningPhaseWeight p (I p (U p g false) (s (s o)+n) (ffDelayedPhase p g n t))

theorem ff_returning_phase_exact_read (p : N) (n : TreeN) :
    ffReturningPhaseValues p n 𝟙 = ofQ ((qA+qB)*(qA+qB)) ∧
    ffReturningPhaseValues p n (-𝟙) = ofQ ((qA+ -qB)*(qA+ -qB)) := by
  have h (t : TreeR QStar) :
      ffReturningPhaseValues p n t = (ofQ qA+t*ofQ qB)*(ofQ qA+t*ofQ qB) := by
    unfold ffReturningPhaseValues
    rw [ff_delay_joins_original_input,ff_phase_capture_packet]
    unfold ffReturningPhaseWeight
    dsimp only
    rw [ff_returning_phase_amplitude]
  constructor
  · rw [h,one_mul,← ofQ_add,← ofQ_mul]
  · rw [h,neg_mul,one_mul,← ofQ_neg,← ofQ_add,← ofQ_mul]

theorem ff_returning_phase_final_state_in_region (p : N) (n : TreeN) (t : TreeR QStar) :
    let x := I p (U p g false) (s (s o)+n) (ffDelayedPhase p g n t)
    P p (ffPhaseOutput g) (ffReturningPhaseStep p x) = ffReturningPhaseStep p x := by
  dsimp only
  apply ff_returning_phase_range
  rw [ff_delay_joins_original_input]
  exact (ff_phase_full_and_no_return p g o t).1


theorem ff_returning_phase_is_primitive_word (p : N) (x : H p) :
    p3wlEvalLetters p ffReturningPhaseWord x = ffReturningPhaseStep p x := rfl

theorem ff_returning_phase_word_length : ffReturningPhaseWord.length = 5 := rfl

theorem ff_returning_phase_strict_read (p : N) (n : TreeN) :
    ffReturningPhaseValues p n 𝟙 < ffReturningPhaseValues p n (-𝟙) := by
  obtain ⟨hp,hm⟩ := ff_returning_phase_exact_read p n
  rw [hp,hm]
  have ha : qA+qB = inv den :=
    of_decide_eq_true (inst := decEqK _ _) rfl
  let k := s (s (s (s (s (s TreeN.one)))))
  have hb : qA+ -qB = -(natCast k*inv den) :=
    of_decide_eq_true (inst := decEqK _ _) rfl
  rw [ha,hb,neg_mul,mul_neg,neg_neg,ofQ_mul,ofQ_mul,ofQ_mul]
  let a : TreeR QStar := ofQ (inv den)
  let b : TreeR QStar := ofQ (natCast k : QStar)*a
  change a*a < b*b
  have hpos : (𝟘 : TreeR QStar) < a := by
    rw [← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (TOField.inv_pos (natCast_pos (TreeN.zero_lt_succ _)))
  have hk : (𝟙 : TreeR QStar) < ofQ (natCast k : QStar) := by
    rw [← ofQ_one]
    apply TreeR.ofQ_lt_ofQ
    decide
  have hc : a < b := by
    have hh := TreeR.mul_lt_mul_of_pos_left hpos hk
    rw [mul_one,mul_comm] at hh
    exact hh
  have hd := TreeR.mul_lt_mul_of_pos_left hpos hc
  have he := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.le_of_lt (TreeR.lt_of_lt_of_le hpos (TreeR.le_of_lt hc))) (TreeR.le_of_lt hc)
  rw [mul_comm b a] at he
  exact TreeR.lt_of_lt_of_le hd he

theorem ff_returning_phase_finite_prefix_read (p : N) (n : TreeN) :
    ∃ l : TreeN, ∀ b : TreeN, TreeN.PathLE l b →
      ffReturningPhaseWeight p
        (I p (ffSeparationWindow p g b) (s (s o)+n) (ffDelayedPhase p g n 𝟙)) <
      ffReturningPhaseWeight p
        (I p (ffSeparationWindow p g b) (s (s o)+n) (ffDelayedPhase p g n (-𝟙))) := by
  let m := s (s o)+n
  obtain ⟨l,h⟩ := ff_delay_common_finite_window p g n m
  refine ⟨l, ?_⟩
  intro b hb
  obtain ⟨hp,hm⟩ := h b m hb (TreeN.le_refl m)
  change ffReturningPhaseWeight p (I p (ffSeparationWindow p g b) m (ffDelayedPhase p g n 𝟙)) <
    ffReturningPhaseWeight p (I p (ffSeparationWindow p g b) m (ffDelayedPhase p g n (-𝟙)))
  rw [hp,hm]
  exact ff_returning_phase_strict_read p n


theorem ff_returning_phase_partner_distinct : ffReturningPhasePartner ≠ ffPhaseOutput g := by
  intro h
  have hb : (s (s (s TreeN.one))) = o := congrArg OmegaHaarAnchorIndex.b h
  exact (show (s (s (s TreeN.one))) ≠ o from by decide) hb

theorem ff_returning_phase_first_letter_crosses :
    ∃ x : H u, P u (ffPhaseOutput g) x = x ∧
      P u (ffPhaseOutput g) (R u ffReturningPhasePartner x) ≠ R u ffReturningPhasePartner x := by
  let d := s (s (s TreeN.one))
  let x := r249Eta u o [c,c]
  let l := r247L4
  let z := omegaHaarAngleTransverse u ffReturningPhasePartner l x
  have hm : OmegaHaarAngleMode u (ffPhaseOutput g) ffReturningPhasePartner l x := by
    have hh := r249_eta_angleMode u o d (TreeN.zero_le d) [c,c]
    change OmegaHaarAngleMode u (ffPhaseOutput g) ffReturningPhasePartner
      (r249CL o (s (s (s TreeN.one))) [c,c]) x at hh
    rw [cnnaMixedBinarySixAngle] at hh
    exact hh
  have hz : P u (ffPhaseOutput g) z = omegaHaarCompletion_zero u :=
    omegaHaarAngleTransverse_projector_zero u _ _ _ _ hm
  have hxz : B u z x = 𝟘 := (omegaHaarCompletion_pair_comm u z x).trans
    (omegaHaarAngleTransverse_orthogonal u _ _ _ _ hm)
  have hzz : B u z z = (𝟙 + -l)*(l*B u x x) :=
    cnna_primitive_transverse_norm u _ _ _ _ hm
  have hx0 : (𝟘 : TreeR QStar) < B u x x := by
    change (𝟘 : TreeR QStar) < B u (r249Eta u o [c,c]) (r249Eta u o [c,c])
    rw [r249_eta_norm,← ofQ_zero]
    apply TreeR.ofQ_lt_ofQ
    decide
  have hl0 : (𝟘 : TreeR QStar) < l := by
    change (𝟘 : TreeR QStar) < ofQ (eps (K := QStar) (s TreeN.one))
    rw [← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (eps_pos _)
  have hl1 : (𝟘 : TreeR QStar) < 𝟙 + -l := by
    change (𝟘 : TreeR QStar) < 𝟙 + -(ofQ (eps (K := QStar) (s TreeN.one)))
    rw [← ofQ_zero,← ofQ_one,← ofQ_neg,← ofQ_add]
    apply TreeR.ofQ_lt_ofQ
    decide
  have he : B u z z = B u z (P u ffReturningPhasePartner x) := by
    conv => lhs; arg 3; unfold z omegaHaarAngleTransverse
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      hxz,mul_zero,neg_zero,add_zero]
  have hr : B u z (R u ffReturningPhasePartner x) = omegaRealTwo*B u z z := by
    rw [omegaHaarCompletion_pair_reflection_right,hxz,neg_zero,add_zero,← he]
  refine ⟨x,hm.1,?_⟩
  intro hrp
  have h0 : B u z (R u ffReturningPhasePartner x) = 𝟘 := by
    conv => lhs; arg 3; rw [← hrp]
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_left]
  have ht : (𝟘 : TreeR QStar) < omegaRealTwo := by
    rw [show omegaRealTwo = ofQ (𝟙+𝟙 : QStar) from by rw [ofQ_add,ofQ_one]; rfl,← ofQ_zero]
    apply TreeR.ofQ_lt_ofQ
    decide
  have hh := TreeR.mul_pos ht (TreeR.mul_pos hl1 (TreeR.mul_pos hl0 hx0))
  rw [← hzz,← hr,h0] at hh
  exact TreeR.lt_irrefl _ hh


theorem ff_returning_phase_involutive (p : N) (x : H p) :
    ffReturningPhaseStep p (ffReturningPhaseStep p x) = x :=
  p3db_five_involution p _ _ x

theorem ff_returning_phase_two_more (p : N) (n : TreeN) (x : H p) :
    I p (ffReturningPhaseStep p) (s (s n)) x = I p (ffReturningPhaseStep p) n x := by
  change ffReturningPhaseStep p (ffReturningPhaseStep p (I p (ffReturningPhaseStep p) n x)) = _
  exact ff_returning_phase_involutive p _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffReturningPhaseWord
#print axioms LocalStar.Rootless.ff_returning_phase_is_five
#print axioms LocalStar.Rootless.ff_returning_phase_rebase
#print axioms LocalStar.Rootless.ff_returning_phase_self_adjoint
#print axioms LocalStar.Rootless.ff_returning_phase_range
#print axioms LocalStar.Rootless.ff_returning_phase_commutes
#print axioms LocalStar.Rootless.ff_returning_modes_on_outlet
#print axioms LocalStar.Rootless.ff_returning_phase_root_row
#print axioms LocalStar.Rootless.ff_returning_phase_amplitude
#print axioms LocalStar.Rootless.ff_returning_phase_exact_read
#print axioms LocalStar.Rootless.ff_returning_phase_final_state_in_region

#print axioms LocalStar.Rootless.ff_returning_phase_is_primitive_word
#print axioms LocalStar.Rootless.ff_returning_phase_word_length
#print axioms LocalStar.Rootless.ff_returning_phase_strict_read
#print axioms LocalStar.Rootless.ff_returning_phase_finite_prefix_read

#print axioms LocalStar.Rootless.ff_returning_phase_partner_distinct
#print axioms LocalStar.Rootless.ff_returning_phase_first_letter_crosses

#print axioms LocalStar.Rootless.ff_returning_phase_involutive
#print axioms LocalStar.Rootless.ff_returning_phase_two_more
