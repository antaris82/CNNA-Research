import Phase3_0229.CL227RetainedClock
import Phase3_0229.CL227Interleave
import Phase3_0223.CL221SimplexAngle

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ReverseRead
open JoinedStar JoinedMean SharedTicks MeanResponse StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "I" => Child (r248Arity o)
local notation "t" => omegaRealTwo

variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "L" => omegaHaarCompletion_scale p
local notation "K" => keep p i
local notation "W" => W1 p i
local notation "X" => ffMCSibV p o i
local notation "E" => E0 p
local notation "C" => childMirror p o k
local notation "P" => D1 p i
local notation "a" => (-ofQ r242HalfQ)

def lost := D (L t (P X)) (E X)
def witness := StarOverlap.childMode p o k i old

theorem on_shared : E (lost p i) = lost p i := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  have hp : E (P X) = P X := shared_fixed p i _ (omegaHaarCompletion_reminimize_idem p _ _)
  unfold E0 at hp
  unfold lost E0
  rw [← star_pair,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    star_pair,star_pair,hp,star_idem,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right]

theorem off_parent : D0 p (lost p i) = Z := by
  have ht := gain_eq o k
  rw [show r249M o = (𝟙 : QStar) from natCast_one,inv_one,mul_one] at ht
  change r248CEnergy o k * (𝟙 + (𝟙+𝟘)) = gain o k at ht
  rw [add_zero,left_distrib,mul_one] at ht
  have h : D0 p (E X) = L (ofQ (gain o k)) X := full_column p o k (TreeN.zero_le _) i
  have h' := Interleave.picked p i
  unfold D0 at h h'
  unfold lost D0
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,h,h',
    omegaHaarCompletion_scale_mul,omegaRealTwo_mul_eq_add,← ofQ_add,ht]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem negative : first p (lost p i) = G (lost p i) := by
  have h : W0 p (lost p i) = G (lost p i) := by
    unfold W0
    rw [turn_on_child p o k _ (on_shared p i)]
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hu := off_parent p i
    unfold D0 at hu
    rw [omegaHaarCompletion_pair_reflection_right,hu,omegaHaarCompletion_pair_zero_right,
      mul_zero,zero_add,omegaHaarCompletion_pair_neg_right]
  unfold first triple
  rw [h,Interleave.turn_neg0,h,Interleave.turn_neg0,Interleave.turn_neg0,h]
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

private theorem ef (x y : H) : B (E x) y = B x (E y) := star_pair _ _ _ _ _

theorem positive : second p i (lost p i) = lost p i := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [second_self,← on_shared p i,← ef,shared_static,ef]

theorem erased : K (lost p i) = Z := by
  unfold keep MeanProjection.M
  rw [positive,negative]
  unfold mean weighted
  rw [omegaHaarCompletion_add_comm]
  exact (opposite p (lost p i)).1

theorem picked : P (witness p i) = witness p i := by
  unfold witness StarOverlap.childMode D1
  dsimp only
  unfold v
  rw [← omegaHaarCompletion_reminimize_rebase,r249_eval_fixed]

theorem paired : B (lost p i) (witness p i) ≠ 𝟘 := by
  have hp := shared_fixed p i _ (picked p i)
  have hc : B X (witness p i) = ofQ (r248CEnergy o k) := by
    rw [← ff_ew_sibling_eta_eval]
    exact StarOverlap.cross_old p o k (TreeN.zero_le _) i old (TreeN.zero_lt_succ _)
  have hs : B (P X) (witness p i) = B X (P (witness p i)) :=
    omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
  unfold lost
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    hs,picked,ef,hp,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero,hc]
  have h := TreeR.ofQ_lt_ofQ (r249C_energy_pos o k (TreeN.zero_lt_succ _))
  rw [ofQ_zero] at h
  exact r171Positive_ne_zero _ h

theorem turn_projection : P (W (witness p i)) = L a (witness p i) := by
  change P (W (omegaHaarCompletion_rebase (v p i) p (ffMCSibV (v p i) k old))) =
    L a (omegaHaarCompletion_rebase (v p i) p (ffMCSibV (v p i) k old))
  unfold D1 W1
  rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
    ← omegaHaarCompletion_reminimize_rebase,SimplexAngle.projection,
    omegaHaarCompletion_rebase_scale]

theorem column : E (W (witness p i)) = L a (witness p i) := by
  let c := witness p i
  have hall : (fun j : I => D1 p j (W c)) = (fun j : I => D1 p j (P (W c))) := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (omegaHaarCompletion_reminimize_idem p _ _).symm
    · rw [sibling_turn p i j hj, sibling_d1 p i j hj]
      exact (congrArg (D1 p j) (picked p i).symm).trans (sibling_d1 p i j hj c)
  have he : E (W c) = E (P (W c)) := by
    change p3bFiniteLinearSum p _ (fun j : I => D1 p j (W c)) (fun _ => 𝟙) =
      p3bFiniteLinearSum p _ (fun j : I => D1 p j (P (W c))) (fun _ => 𝟙)
    rw [hall]
  exact he.trans ((shared_fixed p i _ (omegaHaarCompletion_reminimize_idem p _ _)).trans
    (turn_projection p i))

private theorem wp (x y : H) : B (W x) (W y) = B x y := by
  unfold W1
  rw [r252_rebase_pair,StarPeriod.turn_pair,r252_rebase_pair]

private theorem ce (x : H) (hx : E x = x) : C x = x := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  unfold E0 at hx
  rw [child_read,hx,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem visible (x : H) (hx : E x = x) : B x (W (witness p i)) = a * B x (witness p i) := by
  have h := ef p x (W (witness p i))
  rw [hx,column,omegaHaarCompletion_pair_scale_right] at h
  exact h

theorem reverse : B (W (lost p i)) (witness p i) = a * B (lost p i) (witness p i) := by
  have h := wp p i (lost p i) (C (W (witness p i)))
  rw [RetainedClock.shared_reverse,ce p _ (shared_fixed p i _ (picked p i)),
    ← child_self,ce p _ (on_shared p i)] at h
  exact h.trans (visible p i _ (on_shared p i))

theorem leaves : E (W (lost p i)) ≠ W (lost p i) := by
  intro h
  have hh := visible p i _ h
  rw [wp,reverse,← mul_assoc,SimplexAngle.quarter_scalar] at hh
  have he := TreeR.mul_left_cancel_of_ne (paired p i)
    ((mul_one _).trans (hh.trans (mul_comm _ _)))
  exact SimplexAngle.quarter_ne_one he.symm

private theorem scope (x : H) (hs : second p i x = x) (h : K x = Z) : E x = x := by
  have ht : first p x = G x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hu := congrArg (B z) h
    unfold keep MeanProjection.M mean weighted at hu
    rw [hs,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,← left_distrib,omegaHaarCompletion_pair_zero_right] at hu
    have hv := TreeR.mul_left_cancel_of_ne half_ne (hu.trans (mul_zero _).symm)
    rw [omegaHaarCompletion_pair_neg_right]
    exact add_right_cancel (hv.trans (neg_add_cancel _).symm)
  have he : E (D (first p x) x) = D (first p x) x :=
    (StarSupport.support p o k (TreeN.zero_lt_succ _) StarSampling.binary_triple (first_static p) x).2
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hu := congrArg (B z) he
  rw [ht,← ef,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,ef,
    ← omegaRealTwo_mul_eq_add,← omegaRealTwo_mul_eq_add] at hu
  have hn := congrArg Neg.neg (TreeR.mul_left_cancel_of_ne Interleave.two_ne hu)
  rw [neg_neg,neg_neg] at hn
  exact hn

theorem recovered : K (W (lost p i)) ≠ Z := by
  intro h
  apply leaves p i
  apply scope p i _ _ h
  change W (second p i (lost p i)) = W (lost p i)
  rw [positive]

theorem no_update : ¬ ∃ f : H → H, ∀ x, K (W x) = f (K x) := by
  rintro ⟨f,h⟩
  have hz : K Z = Z := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold keep
    rw [(actual p i).self,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]
  apply recovered p i
  rw [h,erased,← hz,← h,EdgeLift.maps_zero p W (wp p i),hz]

end LocalStar.Rootless.ReverseRead
