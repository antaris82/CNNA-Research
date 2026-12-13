import Phase3_0104.RecordReturn
import Phase3_0104.BinaryAtoms
import Phase3_0105.Memory

set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "c" => p3daBinaryChild
local notation "e₀" => (fun p => p3daBinaryMode p [])
local notation "e₁" => (fun p => p3daBinaryMode p [c])
local notation "d₆" => (s (s (s TreeN.one)))

def ffHaarMixBase (p : N) : OmegaHaarAnchorIndex := r249Base p o
def ffHaarMixCut (p : N) : OmegaHaarAnchorIndex := r249Deep p o d₆ [c,c]
def ffHaarMix (p : N) (x : H p) : H p := p3dbFive p (ffHaarMixBase p) (ffHaarMixCut p) x

private def ffQ2 : QStar := natCast (s TreeN.one)
private def ffQ3 : QStar := natCast (s (s TreeN.one))
private def ffQ4 : QStar := natCast d₆
private def ffQ5 : QStar := natCast (s d₆)
private def ffQa : QStar := -(ffQ3 * inv ffQ5)
private def ffQm : QStar := ffQ2 * inv ffQ5
private def ffQb : QStar := ffQ4 * inv ffQ5

def ffHaarPacketA (p : N) : H p := e₀ p
def ffHaarPacketB (p : N) : H p := ffHaarMix p (ffHaarPacketA p)

def ffHaarWeight (p : N) (u x : H p) : TreeR QStar := B p u x * B p u x

def ffHaarMixIter (p : N) (n : TreeN) (x : H p) : H p := cnnaMemory_iter p (ffHaarMix p) n x

private theorem ff_mix_normalization : r247L4 = TreeR.ofQ (eps (K := QStar) (s TreeN.one)) := rfl

private theorem ff_mix_eta (p : N) :
    r249Eta p o [c,c] = A p (S p (TreeR.ofQ (inv ffQ2)) (e₀ p)) (e₁ p) := by
  rw [r249_eta_cons,r249_eta_cons]
  change A p (S p (TreeR.ofQ (inv ffQ2))
    (A p (S p (TreeR.ofQ (inv ffQ2)) (Z p)) (e₀ p))) (e₁ p) = _
  have hz : S p (TreeR.ofQ (inv ffQ2)) (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  rw [hz,omegaHaarCompletion_zero_add]

private theorem ff_mix_angle_a (p : N) :
    omegaHaarAngle p (ffHaarMixBase p) (ffHaarMixCut p) (e₀ p) =
      S p (TreeR.ofQ (inv ffQ2 * inv ffQ5)) (r249Eta p o [c,c]) := by
  have hh := r249_ancestor_action p o d₆ (TreeN.zero_le _) [c] c [] (r249Amplitude o c)
    (r249_amp_balanced o c)
  change omegaHaarAngle p (ffHaarMixBase p) (ffHaarMixCut p) (e₀ p) =
    S p (TreeR.ofQ (r249Coeff o (r249Amplitude o c) c [c]) * TreeR.ofQ (r248CEnergy o d₆))
      (r249Eta p o [c,c]) at hh
  rw [hh,← TreeR.ofQ_mul]
  have h : r249Coeff o (r249Amplitude o c) c [c] * r248CEnergy o d₆ = inv ffQ2 * inv ffQ5 :=
    of_decide_eq_true (inst := decEqK _ _) rfl
  rw [h]

private theorem ff_mix_L_inverse : TreeR.ofQ ffQ4 * r247L4 = 𝟙 := by
  rw [← TreeR.ofQ_one,ff_mix_normalization,← TreeR.ofQ_mul]
  exact congrArg TreeR.ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

theorem ff_haar_packet_b_exact (p : N) :
    ffHaarPacketB p = A p (S p (TreeR.ofQ ffQa) (e₀ p)) (S p (TreeR.ofQ ffQb) (e₁ p)) := by
  let a := ffHaarMixBase p
  let d := ffHaarMixCut p
  let x := e₀ p
  let u := r247E0 p a d r247L4 r247N4 x
  let m := r247Emid p a d r247L4 r247N4 x
  let w := r247E1 p a d r247L4 r247N4 x
  have hx : P p a x = x := p3da_binary_mode_fixed p []
  have heta := r249_eta_eigen p o d₆ (TreeN.zero_le _) [c,c]
  change omegaHaarAngle p a d (r249Eta p o [c,c]) =
    S p (r249CL o d₆ [c,c]) (r249Eta p o [c,c]) at heta
  rw [cnnaMixedBinarySixAngle,← ff_mix_normalization] at heta
  have hw : w = Z p := r247C_E1_on_feed p a d r247L4 r247N4 _ x _ (ff_mix_angle_a p) heta
  have hm : S p r247L4 m = S p (TreeR.ofQ (inv ffQ2 * inv ffQ5)) (r249Eta p o [c,c]) := by
    have hh := r247_A_reconstruct p a d r247L4 r247N4 r247_normalizes_four x
    change A p (S p r247L4 m) w = _ at hh
    rw [hw,omegaHaarCompletion_add_zero,ff_mix_angle_a] at hh
    exact hh
  have hM : m = S p (TreeR.ofQ ffQm) (r249Eta p o [c,c]) := by
    have hh := congrArg (S p (TreeR.ofQ ffQ4)) hm
    rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,ff_mix_L_inverse,
      omegaHaarCompletion_scale_one,← TreeR.ofQ_mul] at hh
    have hc : ffQ4 * (inv ffQ2 * inv ffQ5) = ffQm := of_decide_eq_true (inst := decEqK _ _) rfl
    rw [hc] at hh
    exact hh
  have hs := r247_E_sum p a d r247L4 r247N4 x
  change A p u (A p m w) = x at hs
  rw [hw,omegaHaarCompletion_add_zero] at hs
  have hstep := cnnaMixedBinarySixFiveNoPadding p x hx
  change ffHaarPacketB p = r247I p a d r247Three x at hstep
  have hspec := cnnaMixedBinarySixThreeSpectral p x hx
  change r247I p a d r247Three x = A p (omegaHaarCompletion_neg p u) (A p m w) at hspec
  rw [hstep,hspec]
  change A p (omegaHaarCompletion_neg p u) (A p m w) = _
  rw [hw,omegaHaarCompletion_add_zero]
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hh := congrArg (B p z) hs
  change B p z (A p u m) = B p z x at hh
  rw [omegaHaarCompletion_pair_add_right] at hh
  have hn : -B p z u + B p z m = (B p z m + B p z m) + -B p z x := by
    rw [← hh,neg_add,add_assoc,add_left_comm (B p z m) (-B p z u),
      add_neg_cancel,add_zero,add_comm]
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,hn,hM,ff_mix_eta,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
  change _ = TreeR.ofQ ffQa * B p z x + TreeR.ofQ ffQb * B p z (e₁ p)
  rw [← omegaRealTwo_mul_eq_add,← mul_assoc,left_distrib,← mul_assoc]
  have hm₂ : omegaRealTwo * TreeR.ofQ ffQm = TreeR.ofQ ffQb := by
    change (TreeR.ofQ 𝟙 + TreeR.ofQ 𝟙) * TreeR.ofQ ffQm = _
    rw [← TreeR.ofQ_add,← TreeR.ofQ_mul]
    exact congrArg TreeR.ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  have hc : TreeR.ofQ ffQb * TreeR.ofQ (inv ffQ2) = TreeR.ofQ ffQm := by
    rw [← TreeR.ofQ_mul]
    exact congrArg TreeR.ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  have hd : TreeR.ofQ ffQm + -𝟙 = TreeR.ofQ ffQa := by
    rw [← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    exact congrArg TreeR.ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  rw [hm₂,hc]
  have hxz : ofQ ffQm * B p z x + -B p z x = ofQ ffQa * B p z x := by
    rw [← hd,right_distrib,neg_mul,one_mul]
  rw [add_right_comm, hxz]

theorem ff_haar_mix_involutive (p : N) (x : H p) :
    ffHaarMix p (ffHaarMix p x) = x := p3db_five_involution p _ _ x

theorem ff_haar_mix_preserves_energy (p : N) (x : H p) :
    E p (ffHaarMix p x) = E p x := by
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  exact p3db_five_pair p _ _ x x

theorem ff_haar_same_every_invariant (p : N) {T : Type} (f : H p → T)
    (hf : ∀ x, f (ffHaarMix p x) = f x) : f (ffHaarPacketA p) = f (ffHaarPacketB p) :=
  (hf (ffHaarPacketA p)).symm

theorem ff_haar_equal_unit_energy (p : N) :
    E p (ffHaarPacketA p) = 𝟙 ∧ E p (ffHaarPacketB p) = 𝟙 := by
  have he : E p (ffHaarPacketA p) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self]
    exact p3da_binary_mode_unit p []
  exact ⟨he,(ff_haar_mix_preserves_energy p _).trans he⟩

theorem ff_haar_binary_no_exterior_at_rounds (p : N) (n : TreeN) :
    P p (ffHaarMixBase p) (ffHaarMixIter p n (ffHaarPacketA p)) =
      ffHaarMixIter p n (ffHaarPacketA p) ∧
    P p (ffHaarMixBase p) (ffHaarMixIter p n (ffHaarPacketB p)) =
      ffHaarMixIter p n (ffHaarPacketB p) := by
  have hf (x : H p) (hx : P p (ffHaarMixBase p) x = x) :
      P p (ffHaarMixBase p) (ffHaarMix p x) = ffHaarMix p x :=
    p3db_five_binary_return p x hx
  have ha : P p (ffHaarMixBase p) (ffHaarPacketA p) = ffHaarPacketA p := p3da_binary_mode_fixed p []
  induction n with
  | nil => exact ⟨ha,hf _ ha⟩
  | cons h n ih =>
    cases h
    exact ⟨hf _ ih.1,hf _ ih.2⟩

theorem ff_haar_packets_switch_every_round (p : N) (n : TreeN) :
    let x := ffHaarMixIter p n (ffHaarPacketA p)
    let y := ffHaarMixIter p n (ffHaarPacketB p)
    (x = ffHaarPacketA p ∧ y = ffHaarPacketB p) ∨
      (x = ffHaarPacketB p ∧ y = ffHaarPacketA p) := by
  have h : ffHaarMix p (ffHaarPacketB p) = ffHaarPacketA p := ff_haar_mix_involutive p _
  induction n with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons t n ih =>
    cases t
    change ((ffHaarMix p (ffHaarMixIter p n (ffHaarPacketA p)) = ffHaarPacketA p ∧
      ffHaarMix p (ffHaarMixIter p n (ffHaarPacketB p)) = ffHaarPacketB p) ∨
      (ffHaarMix p (ffHaarMixIter p n (ffHaarPacketA p)) = ffHaarPacketB p ∧
      ffHaarMix p (ffHaarMixIter p n (ffHaarPacketB p)) = ffHaarPacketA p))
    rcases ih with ha | hb
    · exact Or.inr ⟨congrArg (ffHaarMix p) ha.1,(congrArg (ffHaarMix p) ha.2).trans h⟩
    · exact Or.inl ⟨(congrArg (ffHaarMix p) hb.1).trans h,congrArg (ffHaarMix p) hb.2⟩

def ffHaarResolved (p : N) (x : H p) : TreeR QStar × TreeR QStar :=
  (ffHaarWeight p (e₀ p) x,ffHaarWeight p (e₁ p) x)

private theorem ff_haar_cross_orth (p : N) :
    B p (e₀ p) (e₁ p) = 𝟘 ∧ B p (e₁ p) (e₀ p) = 𝟘 :=
  ⟨p3da_binary_mode_orth p [] [c] (by intro h; cases h),
    p3da_binary_mode_orth p [c] [] (by intro h; cases h)⟩

theorem ff_haar_resolved_initial (p : N) :
    ffHaarResolved p (ffHaarPacketA p) = (𝟙,𝟘) ∧
    ffHaarResolved p (ffHaarPacketB p) = (TreeR.ofQ (ffQa*ffQa),TreeR.ofQ (ffQb*ffQb)) := by
  have hp := ff_haar_cross_orth p
  have h₀ : B p (e₀ p) (ffHaarPacketB p) = TreeR.ofQ ffQa := by
    rw [ff_haar_packet_b_exact,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,hp.1,mul_one,mul_zero,add_zero]
  have h₁ : B p (e₁ p) (ffHaarPacketB p) = TreeR.ofQ ffQb := by
    rw [ff_haar_packet_b_exact,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,hp.2,mul_one,mul_zero,zero_add]
  constructor
  · unfold ffHaarResolved ffHaarWeight
    change (B p (e₀ p) (e₀ p)*B p (e₀ p) (e₀ p),B p (e₁ p) (e₀ p)*B p (e₁ p) (e₀ p)) = _
    rw [p3da_binary_mode_unit,hp.2,one_mul,mul_zero]
  · unfold ffHaarResolved ffHaarWeight
    rw [h₀,h₁,TreeR.ofQ_mul,TreeR.ofQ_mul]

def ffHaarGap : TreeR QStar := TreeR.ofQ (ffQb*ffQb)

theorem ff_haar_gap_pos : (𝟘 : TreeR QStar) < ffHaarGap := by
  rw [← TreeR.ofQ_zero]
  have hp : (𝟘 : QStar) < ffQb := TOField.mul_pos (natCast_pos (TreeN.zero_lt_succ _))
    (TOField.inv_pos (natCast_pos (TreeN.zero_lt_succ _)))
  exact TreeR.ofQ_lt_ofQ (TOField.mul_pos hp hp)

private theorem ff_haar_resolved_total_b (p : N) :
    TreeR.ofQ (ffQa*ffQa) + TreeR.ofQ (ffQb*ffQb) = 𝟙 := by
  let y := ffHaarPacketB p
  let a := TreeR.ofQ ffQa
  let b := TreeR.ofQ ffQb
  have hb₀ : B p (e₀ p) y = a := by
    unfold y a
    rw [ff_haar_packet_b_exact,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,(ff_haar_cross_orth p).1,mul_one,mul_zero,add_zero]
  have hb₁ : B p (e₁ p) y = b := by
    unfold y b
    rw [ff_haar_packet_b_exact,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,(ff_haar_cross_orth p).2,mul_one,mul_zero,zero_add]
  have he : B p y y = 𝟙 := by rw [omegaHaarCompletion_pair_self]; exact (ff_haar_equal_unit_energy p).2
  calc
    _ = a * a + b * b := by rw [TreeR.ofQ_mul,TreeR.ofQ_mul]
    _ = B p y y := by
      conv => rhs; arg 2; change ffHaarPacketB p; rw [ff_haar_packet_b_exact]
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,hb₀,hb₁]
    _ = _ := he

theorem ff_haar_resolved_nonrelaxation (p : N) (n : TreeN) :
    let x := ffHaarResolved p (ffHaarMixIter p n (ffHaarPacketA p))
    let y := ffHaarResolved p (ffHaarMixIter p n (ffHaarPacketB p))
    x.1+x.2 = 𝟙 ∧ y.1+y.2 = 𝟙 ∧
      ((x.2 = 𝟘 ∧ y.2 = ffHaarGap) ∨ (x.2 = ffHaarGap ∧ y.2 = 𝟘)) := by
  have hh := ff_haar_resolved_initial p
  have ht := ff_haar_resolved_total_b p
  dsimp only
  rcases ff_haar_packets_switch_every_round p n with h | h
  · rw [h.1,h.2,hh.1,hh.2]
    exact ⟨add_zero _,ht,Or.inl ⟨rfl,rfl⟩⟩
  · rw [h.1,h.2,hh.2,hh.1]
    exact ⟨ht,add_zero _,Or.inr ⟨rfl,rfl⟩⟩

theorem ff_haar_one_step_balance_false_positive (p : N) :
    ffHaarWeight p (e₁ p) (ffHaarMix p (e₀ p)) =
      ffHaarWeight p (e₀ p) (ffHaarMix p (e₁ p)) ∧
    ffHaarWeight p (e₁ p) (ffHaarMix p (e₀ p)) = ffHaarGap := by
  have h := p3db_five_pair p (ffHaarMixBase p) (ffHaarMixCut p) (e₁ p) (ffHaarMix p (e₀ p))
  change B p (ffHaarMix p (e₁ p)) (ffHaarMix p (ffHaarMix p (e₀ p))) =
    B p (e₁ p) (ffHaarMix p (e₀ p)) at h
  rw [ff_haar_mix_involutive,omegaHaarCompletion_pair_comm p _ (e₀ p)] at h
  constructor
  · unfold ffHaarWeight
    rw [h]
  · exact congrArg Prod.snd (ff_haar_resolved_initial p).2

theorem ff_haar_weight_is_actual_shell_energy (p : N) (w : R248Word o) (x : H p) :
    E p (cnnaBinaryShell p w x) = ffHaarWeight p (p3daBinaryMode p w) x := by
  rw [cnna_binary_shell_rank_one,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,
    p3da_binary_mode_unit,mul_one,omegaHaarCompletion_pair_comm p x]
  rfl

theorem ff_haar_no_common_resolved_limit (p : N) :
    ¬ ∃ L : TreeR QStar,
      TreeR.ConvergesTo (fun n => (ffHaarResolved p (ffHaarMixIter p n (ffHaarPacketA p))).2) L ∧
      TreeR.ConvergesTo (fun n => (ffHaarResolved p (ffHaarMixIter p n (ffHaarPacketB p))).2) L := by
  intro h
  obtain ⟨L,ha,hb⟩ := h
  have hh : ffHaarGap ≤ 𝟘 := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨i,hi⟩ := ha (s k)
    obtain ⟨j,hj⟩ := hb (s k)
    let n := TreeN.maxN i j
    have hu := hi n (TreeN.le_maxN_left _ _)
    have hv := hj n (TreeN.le_maxN_right _ _)
    dsimp only at hu hv
    have hw := (ff_haar_resolved_nonrelaxation p n).2.2
    have hh (t : TreeR QStar) (hl : L ≤ 𝟘 + ofQ (eps (K := QStar) (s k)))
        (ht : t ≤ L + ofQ (eps (K := QStar) (s k))) : t ≤ 𝟘 + ofQ (eps (K := QStar) k) := by
      have he := TreeR.le_trans ht (TreeR.add_le_add_right (ofQ (eps (K := QStar) (s k))) hl)
      rw [add_assoc,← TreeR.ofQ_add,eps_succ_add] at he
      exact he
    rcases hw with hw | hw
    · rw [hw.1] at hu
      rw [hw.2] at hv
      exact hh _ hu.2 hv.1
    · rw [hw.1] at hu
      rw [hw.2] at hv
      exact hh _ hv.2 hu.1
  exact TreeR.not_lt_of_le hh ff_haar_gap_pos

theorem ff_haar_two_gap_balance_test (r u v w z : QStar)
    (h₁ : u = r*v) (h₂ : w = (r*r)*z) : w*(v*v) = (u*u)*z := by
  rw [h₁,h₂]
  calc
    (r*r*z)*(v*v) = ((r*r)*(v*v))*z := mul_right_comm (r*r) z (v*v)
    _ = _ := by
      have hh : (r*r)*(v*v) = (r*v)*(r*v) := by
        calc
          (r*r)*(v*v) = r*(r*(v*v)) := mul_assoc _ _ _
          _ = r*(v*(r*v)) := congrArg (fun x => r*x) (mul_left_comm r v v)
          _ = (r*v)*(r*v) := (mul_assoc _ _ _).symm
      rw [hh]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_haar_packet_b_exact
#print axioms LocalStar.Rootless.ff_haar_mix_involutive
#print axioms LocalStar.Rootless.ff_haar_mix_preserves_energy
#print axioms LocalStar.Rootless.ff_haar_same_every_invariant
#print axioms LocalStar.Rootless.ff_haar_equal_unit_energy
#print axioms LocalStar.Rootless.ff_haar_binary_no_exterior_at_rounds
#print axioms LocalStar.Rootless.ff_haar_packets_switch_every_round
#print axioms LocalStar.Rootless.ff_haar_resolved_initial
#print axioms LocalStar.Rootless.ff_haar_gap_pos
#print axioms LocalStar.Rootless.ff_haar_resolved_nonrelaxation
#print axioms LocalStar.Rootless.ff_haar_one_step_balance_false_positive
#print axioms LocalStar.Rootless.ff_haar_weight_is_actual_shell_energy
#print axioms LocalStar.Rootless.ff_haar_no_common_resolved_limit
#print axioms LocalStar.Rootless.ff_haar_two_gap_balance_test
