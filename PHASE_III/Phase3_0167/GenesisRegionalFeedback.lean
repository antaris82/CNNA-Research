import Phase3_0165.GenesisFlagArityTail
import Phase3_0099.RankFamilyBridge
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "F" => TreeR.ofQ
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ

def ffFeedbackLine (o : N) (v x : H o) : H o := S o (B o x v) v

def ffFeedbackRitz (o : N) (K : H o → H o) (v : H o) : H o :=
  D o (K v) (S o (B o (K v) v) v)

theorem ff_feedback_scaled_line (o : N) (b : TreeN) (c : Child (r248Arity b)) (x : H o) :
    let a := r249Base o b
    let d := r249Deep o b (s b) [c]
    let m := r249Deep o b b [c]
    let v := r249Eta o b [c]
    D o (P o a (P o d (P o a x))) (P o m x) =
      S o (F (r248CEnergy b (s b))) (ffFeedbackLine o v x) := by
  dsimp only
  change D o (omegaHaarAngle o (r249Base o b) (r249Deep o b (s b) [c]) x)
    (P o (r249Deep o b b [c]) x) = _
  rw [p3qm_crossed_meet o b (s b) (TreeN.lt_succ_self b) c [] x]
  unfold ffFeedbackLine
  rw [omegaHaarCompletion_scale_mul]
  apply omegaHaarCompletion_pair_ext o
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    add_assoc,add_neg_cancel,add_zero]

theorem ff_feedback_line_commutes (o : N) (b : TreeN) (c : Child (r248Arity b))
    (K : H o → H o)
    (hd : ∀ x y, K (D o x y) = D o (K x) (K y))
    (hs : ∀ a x, K (S o a x) = S o a (K x))
    (ha : ∀ x, K (P o (r249Base o b) x) = P o (r249Base o b) (K x))
    (hq : ∀ x, K (P o (r249Deep o b (s b) [c]) x) = P o (r249Deep o b (s b) [c]) (K x))
    (hm : ∀ x, K (P o (r249Deep o b b [c]) x) = P o (r249Deep o b b [c]) (K x))
    (x : H o) :
    K (ffFeedbackLine o (r249Eta o b [c]) x) = ffFeedbackLine o (r249Eta o b [c]) (K x) := by
  have he := congrArg K (ff_feedback_scaled_line o b c x)
  rw [hd,ha,hq,ha,hm,ff_feedback_scaled_line,hs] at he
  apply omegaHaarCompletion_pair_ext o
  intro y
  have hp := congrArg (B o y) he
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at hp
  have hn : F (r248CEnergy b (s b)) ≠ 𝟘 := by
    intro hz
    have hl := (p3cy_adjacent_angle_strict b c).1
    change (𝟘 : QStar) < (((inv (r249P b)*inv (r249P b))*𝟘+𝟙)*r248CEnergy b (s b)) at hl
    rw [mul_zero,zero_add,one_mul] at hl
    exact LocalStar.ne_zero_of_pos hl (TreeR.ofQ_injective (hz.trans TreeR.ofQ_zero.symm))
  exact TreeR.mul_left_cancel_of_ne hn hp.symm

theorem ff_feedback_ritz_zero (o : N) (K : H o → H o) (v : H o)
    (hu : B o v v = 𝟙)
    (hc : K (ffFeedbackLine o v v) = ffFeedbackLine o v (K v)) :
    ffFeedbackRitz o K v = omegaHaarCompletion_zero o := by
  unfold ffFeedbackLine at hc
  rw [hu,omegaHaarCompletion_scale_one] at hc
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr hc

private def v0 : PE := PE.var z
private def v1 : PE := PE.var (s z)
private def v2 : PE := PE.var (s (s z))
private def v3 : PE := PE.var (s (s (s z)))

private theorem ffRitzCert : polyCheck
    ((v0 + -(v1*v3)) + -(v0 + -(v2*v3)))
    ((v2 + -v1)*v3) = true := by decide +kernel

theorem ff_feedback_ritz_exchange (o : N) (K : H o → H o)
    (hK : ∀ x y, B o (K x) y = B o x (K y)) (x y : H o) :
    B o (ffFeedbackRitz o K x) y + -B o x (ffFeedbackRitz o K y) =
      (B o (K y) y + -B o (K x) x)*B o x y := by
  unfold ffFeedbackRitz
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hK x y]
  exact polyCheck_sound (ρ := lookup [B o x (K y),B o (K x) x,B o (K y) y,B o x y]) ffRitzCert

theorem ff_feedback_ritz_equal_if_both_zero (o : N) (K : H o → H o)
    (hK : ∀ x y, B o (K x) y = B o x (K y)) (x y : H o)
    (hx : ffFeedbackRitz o K x = omegaHaarCompletion_zero o)
    (hy : ffFeedbackRitz o K y = omegaHaarCompletion_zero o)
    (hxy : B o x y ≠ 𝟘) :
    B o (K x) x = B o (K y) y := by
  have he := ff_feedback_ritz_exchange o K hK x y
  rw [hx,hy,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right,neg_zero,zero_add,mul_comm] at he
  have hz : (B o (K y) y + -B o (K x) x) = 𝟘 := by
    apply TreeR.mul_left_cancel_of_ne hxy
    rw [he.symm,mul_zero]
  have hf := congrArg (fun r : TreeR QStar => r+B o (K x) x) hz
  change ((B o (K y) y + -B o (K x) x)+B o (K x) x) = 𝟘+B o (K x) x at hf
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hf
  exact hf.symm

theorem ff_feedback_simplex_offdiag (o : N) (b : TreeN) (c d : Child (r248Arity b))
    (h : d ≠ c) :
    B o (r249Eta o b [c]) (r249Eta o b [d]) = F (-inv (r249M b)) := by
  rw [p3cw_eta_root_pair,r249_amp_other b c d h]

theorem ff_feedback_four_line_test (o : N) (K : H o → H o)
    (hd : ∀ x y, K (D o x y) = D o (K x) (K y))
    (hs : ∀ a x, K (S o a x) = S o a (K x))
    (hK : ∀ x y, B o (K x) y = B o x (K y))
    (x y f g : H o) (t : TreeR QStar)
    (hx : ffFeedbackRitz o K x = omegaHaarCompletion_zero o)
    (hy : ffFeedbackRitz o K y = omegaHaarCompletion_zero o)
    (hf : ffFeedbackRitz o K f = omegaHaarCompletion_zero o)
    (hg : ffFeedbackRitz o K g = omegaHaarCompletion_zero o)
    (hxy : B o x y ≠ 𝟘) (hyf : B o y f ≠ 𝟘) (hyg : B o y g ≠ 𝟘)
    (hw : B o (S o t (D o f g)) (S o t (D o f g)) = 𝟙) :
    B o (K x) x = B o (K (S o t (D o f g))) (S o t (D o f g)) := by
  let k := B o (K x) x
  have hef : B o (K f) f = k :=
    ((ff_feedback_ritz_equal_if_both_zero o K hK x y hx hy hxy).trans
      (ff_feedback_ritz_equal_if_both_zero o K hK y f hy hf hyf)).symm
  have heg : B o (K g) g = k :=
    ((ff_feedback_ritz_equal_if_both_zero o K hK x y hx hy hxy).trans
      (ff_feedback_ritz_equal_if_both_zero o K hK y g hy hg hyg)).symm
  have hf' := (omegaHaarCompletion_difference_zero_iff o _ _).mp hf
  have hg' := (omegaHaarCompletion_difference_zero_iff o _ _).mp hg
  rw [hef] at hf'
  rw [heg] at hg'
  have hm : K (S o t (D o f g)) = S o k (S o t (D o f g)) := by
    rw [hs,hd,hf',hg']
    have hh : D o (S o k f) (S o k g) = S o k (D o f g) := by
      apply omegaHaarCompletion_pair_ext o
      intro c
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]
    rw [hh,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm t k]
  rw [hm,omegaHaarCompletion_pair_scale_left,hw,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_feedback_scaled_line
#print axioms LocalStar.Rootless.ff_feedback_line_commutes
#print axioms LocalStar.Rootless.ff_feedback_ritz_zero
#print axioms LocalStar.Rootless.ff_feedback_ritz_exchange
#print axioms LocalStar.Rootless.ff_feedback_ritz_equal_if_both_zero
#print axioms LocalStar.Rootless.ff_feedback_simplex_offdiag

#print axioms LocalStar.Rootless.ff_feedback_four_line_test
