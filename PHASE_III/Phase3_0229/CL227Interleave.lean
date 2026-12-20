import Phase3_0225.CL223JoinedMean
import Phase3_0220.CL218CrossCoupling

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.Interleave
open StarCompression StarResonance JoinedStar SharedTicks JoinedMean StarOverlap

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "m" => StarSampling.seven
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "Q" => r249Base
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "I" => Child (r248Arity o)
local notation "J" => Child (r248Arity k)
local notation "V" => ffMCSibV
local notation "t" => omegaRealTwo

def left : I := ⟨o, TreeN.zero_lt_succ _⟩
def right : I := ⟨k, TreeN.lt_succ_self _⟩
def embed := liftChild o k (TreeN.zero_le _)

def branch (p : N) (j : J) := P p (cut p k m j) (V p k j)

def packet (p : N) :=
  A p (branch p (embed left)) (A p (branch p (embed right)) (branch p fresh))

def lost (p : N) (i : I) := R (v p i) p (packet (v p i))

theorem vanish (p : N) : P p (Q p k) (packet p) = Z p := by
  have hc := c103_full_collective_zero p k
  change A p (S p (ofQ 𝟙) (V p k (embed left)))
    (A p (S p (ofQ 𝟙) (V p k (embed right))) (A p (S p (ofQ 𝟙) (V p k fresh)) (Z p))) = _ at hc
  rw [ofQ_one,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one,
    omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero] at hc
  have hh (j : J) : P p (Q p k) (branch p j) = S p (ofQ (r248CEnergy k m)) (V p k j) := by
    rw [branch,one_column p k m (TreeN.le_of_lt one_seven),r249_amp_selected,mul_one]
  rw [packet,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
      hh,hh,hh,← omegaHaarCompletion_scale_add,← omegaHaarCompletion_scale_add,hc,
      omegaHaarCompletion_scale_zeroVector]

theorem collected (p : N) : star p k m (packet p) = packet p := by
  have hh (j : J) : star p k m (branch p j) = branch p j :=
    child_fix p k m j _ (omegaHaarCompletion_reminimize_idem p _ _)
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← star_pair,packet,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    star_pair,star_pair,star_pair,hh,hh,hh,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right]

theorem flip (p : N) (i : I) : W1 p i (lost p i) = G p (lost p i) := by
  have ht (w : N) : turn w k m (packet w) = G w (packet w) := by
    rw [turn_on_child _ _ _ _ (collected w)]
    apply omegaHaarCompletion_pair_ext w
    intro x
    rw [omegaHaarCompletion_pair_reflection_right,vanish,omegaHaarCompletion_pair_zero_right,
      mul_zero,zero_add,omegaHaarCompletion_pair_neg_right]
  rw [W1,lost,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,ht,
    omegaHaarCompletion_rebase_neg]

theorem flip_three (p : N) (i : I) : second p i (lost p i) = G p (lost p i) := by
  have hn (x : H p) : W1 p i (G p x) = G p (W1 p i x) := by
    rw [W1,omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]
    rfl
  rw [second,triple,flip,hn,flip]
  have hg (x : H p) : G p (G p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
  rw [hg,flip]

theorem hidden (p : N) (i : I) : E0 p (lost p i) = Z p := by
  have he := shared_static p i (lost p i)
  rw [flip_three] at he
  apply omegaHaarCompletion_pair_ext p
  intro u
  unfold E0 at he ⊢
  have hx := congrArg (B p u) he
  rw [← star_pair,← star_pair,omegaHaarCompletion_pair_neg_right] at hx
  rw [← star_pair,omegaHaarCompletion_pair_zero_right]
  apply TreeR.mul_left_cancel_of_ne (x := t)
  · intro h
    have hu := TreeR.ofQ_lt_ofQ r241C_two_pos
    rw [ofQ_zero,ofQ_add,ofQ_one] at hu
    change 𝟘 < t at hu
    rw [h] at hu
    exact TreeR.lt_irrefl _ hu
  rw [omegaRealTwo_mul_eq_add,mul_zero]
  exact (congrArg (fun y => B p (star p o k u) (lost p i) + y) hx.symm).trans (add_neg_cancel _)

theorem fixed_first (p : N) (i : I) : first p (lost p i) = lost p i :=
  StarSupport.fixes_kernel p o k (TreeN.zero_lt_succ _) StarSampling.binary_triple
    (first_static p) _ (hidden p i)

theorem erased (p : N) (i : I) : keep p i (lost p i) = Z p := by
  unfold keep MeanProjection.M
  rw [fixed_first,flip_three]
  exact (MeanResponse.opposite p _).1

def signal : QStar := CrossCoupling.rho o * inv (r249P o) *
  (inv (r249P k) * (𝟙 + -(r249M k * inv (r249M m))))

theorem signal_positive : (𝟘 : QStar) < signal := by
  have he : 𝟙 + -(r249M k * inv (r249M m)) = (r249P m + -r249P k)*inv (r249M m) := by
    have hg : r249P m + -r249P k = r249M m + -r249M k := by
      rw [← r249_p_minus_one,← r249_p_minus_one,neg_add,neg_neg,add_add_add_comm,
        neg_add_cancel,add_zero]
    rw [hg,right_distrib,neg_mul,mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) m)]
  have hp : (𝟘 : QStar) < inv (r249P o) := inv_pos (natCast_pos (TreeN.zero_lt_succ _))
  unfold signal
  rw [he]
  exact mul_pos (mul_pos (mul_pos (natCast_pos (TreeN.zero_lt_succ _)) hp) hp)
    (gain_bound k m one_seven).1

theorem coupling (p : N) (i : I) :
    B p (V p o i) (lost p i) = ofQ (signal + signal) := by
  have ht (j : J) : R (v p i) p (branch (v p i) j) =
      P p (CrossCoupling.cut p o k m i j) (childMode p o k i j) := by
    rw [branch,omegaHaarCompletion_reminimize_rebase]
    rfl
  have hu (j : I) : B p (r249Eta p o [i]) (R (v p i) p (branch (v p i) (embed j))) =
      ofQ signal := by
    rw [ht]
    exact CrossCoupling.old_closed p o k m (TreeN.zero_le _) (TreeN.le_of_lt one_seven) i j
  have hf : B p (r249Eta p o [i]) (R (v p i) p (branch (v p i) fresh)) = 𝟘 := by
    rw [ht]
    exact CrossCoupling.fresh p o k m (TreeN.zero_le _) (TreeN.le_of_lt one_seven) i fresh
      (TreeN.lt_irrefl _)
  rw [← ff_ew_sibling_eta_eval,lost,packet,omegaHaarCompletion_rebase_add,
    omegaHaarCompletion_rebase_add,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,hu,hu,hf,add_zero,ofQ_add]

theorem picked (p : N) (i : I) : D0 p (D1 p i (V p o i)) =
    S p (ofQ (r248CEnergy o k)) (V p o i) := by
  rw [shared_cut,D0,one_column p o k (TreeN.zero_le _),r249_amp_selected,mul_one]

theorem hidden_shared (p : N) (i : I) : D1 p i (lost p i) = Z p := by
  rw [← shared_read,hidden,D1,omegaHaarCompletion_reminimize_zero]

def reading (p : N) (i : I) (x : H p) := B p (V p o i) (D1 p i x)

def out : TreeR QStar := -(t * (ofQ (r248CEnergy o k) * ofQ (signal + signal)))

theorem released (p : N) (i : I) :
    reading p i (W0 p (lost p i)) = out := by
  have he : star p o k (lost p i) = Z p := hidden p i
  have hc : childMirror p o k (lost p i) = G p (lost p i) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [child_read,he,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
      omegaHaarCompletion_pair_neg_right]
  have hg : P p (Q p o) (P p (Q (v p i) k) (V p o i)) =
      S p (ofQ (r248CEnergy o k)) (V p o i) := picked p i
  have hz : P p (Q (v p i) k) (lost p i) = Z p := hidden_shared p i
  change B p (V p o i) (P p (Q (v p i) k)
    (omegaHaarCompletion_reflection p (Q p o) (childMirror p o k (lost p i)))) = out
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,hc,omegaHaarCompletion_pair_reflection_right,
    ← omegaHaarCompletion_reminimize_selfAdjoint,hg,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right,
    neg_zero,neg_zero,add_zero,coupling,mul_neg,mul_neg]
  rfl

theorem two_ne : t ≠ 𝟘 := by
  intro h
  have hh := TreeR.ofQ_lt_ofQ r241C_two_pos
  rw [ofQ_zero,ofQ_add,ofQ_one] at hh
  change 𝟘 < t at hh
  rw [h] at hh
  exact TreeR.lt_irrefl _ hh

theorem out_nonzero : out ≠ 𝟘 := by
  have hg := LocalStar.ne_zero_of_pos (gain_bound o k (TreeN.zero_lt_succ _)).1
  have he : r248CEnergy o k ≠ 𝟘 := by
    intro h
    apply hg
    rw [← gain_eq,h,zero_mul,zero_mul]
  have hs := LocalStar.ne_zero_of_pos (TOField.lt_trans signal_positive
    (TOField.lt_add_of_pos_right (x := signal) signal_positive))
  intro h
  have hh := congrArg Neg.neg h
  unfold out at hh
  rw [neg_neg,neg_zero,← ofQ_mul,← mul_zero t] at hh
  exact TField.mul_ne_zero' he hs (ofQ_injective
    ((TreeR.mul_left_cancel_of_ne two_ne hh).trans ofQ_zero.symm))

theorem opposite_sign : -out ≠ out := by
  intro h
  apply out_nonzero
  apply TreeR.mul_left_cancel_of_ne two_ne
  rw [omegaRealTwo_mul_eq_add,mul_zero]
  exact (congrArg (fun y => out + y) h.symm).trans (add_neg_cancel _)

theorem triple_commutes_turn (p : N) (x : H p) :
    first p (W0 p x) = W0 p (first p x) := rfl

theorem same_shared (p : N) (i : I) (x : H p) (h : first p x = x) :
    D1 p i (keep p i x) = D1 p i x := by
  unfold keep MeanProjection.M MeanResponse.mean MeanResponse.weighted
  rw [h]
  have he : P p (Q (v p i) k) (second p i x) = P p (Q (v p i) k) x := second_static p i x
  rw [D1,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,he]
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,← right_distrib,
    MeanResponse.half_sum,one_mul]

theorem recovered (p : N) (i : I) :
    reading p i (keep p i (W0 p (lost p i))) = out := by
  have h : first p (W0 p (lost p i)) = W0 p (lost p i) := by
    rw [triple_commutes_turn,fixed_first]
  rw [reading,same_shared p i _ h]
  exact released p i

theorem read_neg (p : N) (i : I) (x : H p) : reading p i (G p x) = -reading p i x := by
  rw [reading,D1,omegaHaarCompletion_reminimize_neg,omegaHaarCompletion_pair_neg_right]
  rfl

theorem turn_neg0 (p : N) (x : H p) : W0 p (G p x) = G p (W0 p x) := turn_neg p o k x

theorem mixed_triple (p : N) (i : I) :
    D1 p i (W0 p (second p i (lost p i))) ≠ D1 p i (second p i (W0 p (lost p i))) := by
  intro h
  rw [second_static,flip_three,turn_neg0] at h
  have he : reading p i (G p (W0 p (lost p i))) = reading p i (W0 p (lost p i)) :=
    congrArg (B p (V p o i)) h
  rw [read_neg,released] at he
  exact opposite_sign he

theorem interleaving (p : N) (i : I) :
    W0 p (W1 p i (lost p i)) ≠ W1 p i (W0 p (lost p i)) := by
  intro h
  rw [flip,turn_neg0] at h
  have hn (x : H p) : W1 p i (G p x) = G p (W1 p i x) := by
    rw [W1,omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]
    rfl
  have hg (x : H p) : G p (G p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
  apply mixed_triple p i
  rw [flip_three,turn_neg0,second,triple,← h,hn,← h,hg,← h]

theorem keep_add (p : N) (i : I) (x w : H p) :
    keep p i (A p x w) = A p (keep p i x) (keep p i w) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  unfold keep
  rw [(actual p i).self,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    ← (actual p i).self,← (actual p i).self]

theorem keep_neg (p : N) (i : I) (x : H p) :
    keep p i (G p x) = G p (keep p i x) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  unfold keep
  rw [(actual p i).self,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
    ← (actual p i).self]

theorem erased_neg (p : N) (i : I) : keep p i (G p (lost p i)) = Z p := by
  rw [keep_neg,erased]
  apply omegaHaarCompletion_pair_ext p
  intro x
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]

theorem opposite_read (p : N) (i : I) :
    reading p i (keep p i (W0 p (G p (lost p i)))) = -out := by
  rw [turn_neg0,keep_neg,read_neg,recovered]

theorem same_energy (p : N) (x : H p) :
    omegaHaarCompletion_energy p (G p x) = omegaHaarCompletion_energy p x := by
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem no_update (p : N) (i : I) : ¬ ∃ L : H p → TreeR QStar → H p,
    ∀ x, keep p i (W0 p x) = L (keep p i x) (omegaHaarCompletion_energy p x) := by
  rintro ⟨L,h⟩
  have he := h (G p (lost p i))
  rw [erased_neg,same_energy,← erased p i,← h] at he
  have hh := congrArg (reading p i) he
  rw [opposite_read,recovered] at hh
  exact opposite_sign hh

def plus (p : N) (i : I) := A p (z p i) (lost p i)
def minus (p : N) (i : I) := A p (z p i) (G p (lost p i))

theorem common (p : N) (i : I) :
    keep p i (plus p i) = z p i ∧ keep p i (minus p i) = z p i := by
  rw [plus,minus,keep_add,keep_add,retained,erased,erased_neg,omegaHaarCompletion_add_zero]
  exact ⟨rfl,rfl⟩

theorem orthogonal (p : N) (i : I) : B p (z p i) (lost p i) = 𝟘 := by
  have he : P p (Q (v p i) k) (z p i) = z p i := d1_mode p i old
  have hf : P p (Q (v p i) k) (lost p i) = Z p := hidden_shared p i
  rw [← he,omegaHaarCompletion_reminimize_selfAdjoint,hf,omegaHaarCompletion_pair_zero_right]

theorem equal_energy (p : N) (i : I) :
    omegaHaarCompletion_energy p (plus p i) = omegaHaarCompletion_energy p (minus p i) := by
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,plus,minus]
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,orthogonal,
    omegaHaarCompletion_pair_comm p (lost p i) (z p i),zero_add,neg_zero,neg_neg]

def next (p : N) (i : I) (x : H p) := keep p i (W0 p x)

theorem translated (p : N) (i : I) (x : H p) :
    next p i (A p (z p i) x) = A p (z p i) (next p i x) := by
  have hh : W0 p (A p (z p i) x) = A p (W0 p (z p i)) (W0 p x) := turn_add p o k _ _
  rw [next,hh,z_stays,keep_add,retained]
  rfl

theorem distinct (p : N) (i : I) : next p i (plus p i) ≠ next p i (minus p i) := by
  intro he
  rw [plus,minus,translated,translated] at he
  have ht := congrArg (reading p i) he
  unfold reading D1 at ht
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at ht
  have hh : reading p i (next p i (lost p i)) = reading p i (next p i (G p (lost p i))) :=
    add_left_cancel ht
  unfold next at hh
  rw [recovered,opposite_read] at hh
  exact opposite_sign hh.symm

theorem reference (p : N) (i : I) (x : H p) :
    B p (z p i) (next p i x) = B p (z p i) x := by
  have ht : B p (W0 p (z p i)) (W0 p x) = B p (z p i) x :=
    StarPeriod.turn_pair p o k _ _
  rw [z_stays] at ht
  rw [next,JoinedMean.read p i _ _ ⟨z_first p i,z_second p i⟩,ht]

theorem reference_pair (p : N) (i : I) :
    B p (z p i) (next p i (plus p i)) = 𝟙 ∧ B p (z p i) (next p i (minus p i)) = 𝟙 := by
  rw [reference,reference,plus,minus,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,z_unit,orthogonal,
    neg_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem not_opposite (p : N) (i : I) :
    next p i (plus p i) ≠ G p (next p i (minus p i)) := by
  obtain ⟨h,g⟩ := reference_pair p i
  intro e
  rw [e,omegaHaarCompletion_pair_neg_right,g] at h
  apply two_ne
  change 𝟙 + 𝟙 = (𝟘 : TreeR QStar)
  exact (congrArg (fun y => (𝟙 : TreeR QStar) + y) h.symm).trans (add_neg_cancel _)

theorem no_phase_update (p : N) (i : I) : ¬ ∃ L : H p → TreeR QStar → H p,
    ∀ x, next p i x = L (keep p i x) (omegaHaarCompletion_energy p x) ∨
      next p i x = G p (L (keep p i x) (omegaHaarCompletion_energy p x)) := by
  rintro ⟨L,h⟩
  have ha := h (plus p i)
  have hb := h (minus p i)
  rw [(common p i).1,equal_energy] at ha
  rw [(common p i).2] at hb
  have hn (x : H p) : G p (G p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
  rcases ha with a|a <;> rcases hb with b|b
  · exact distinct p i (a.trans b.symm)
  · apply not_opposite p i
    rw [a,b,hn]
  · apply not_opposite p i
    rw [a,b]
  · exact distinct p i (a.trans b.symm)

theorem sigma_exact : StarSampling.four signal = gain k m := by
  let h := inv (r249P o)
  have he : 𝟙 + -(r249M k * inv (r249M m)) = (r249P m + -r249P k)*inv (r249M m) := by
    have hg : r249P m + -r249P k = r249M m + -r249M k := by
      rw [← r249_p_minus_one,← r249_p_minus_one,neg_add,neg_neg,add_add_add_comm,
        neg_add_cancel,add_zero]
    rw [hg,right_distrib,neg_mul,mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) m)]
  have hp : h+h=𝟙 := by
    have ht := mul_inv_cancel' (a := r249P o) (TField.natCast_succ_ne_zero (K := QStar) k)
    change (𝟙 + (𝟙 + 𝟘)) * h = 𝟙 at ht
    rw [add_zero,right_distrib,one_mul] at ht
    exact ht
  have hs : signal = h*(h*gain k m) := by
    unfold signal CrossCoupling.rho
    rw [he,show r249M o = (𝟙 : QStar) from natCast_one,one_mul,mul_assoc]
    rfl
  unfold StarSampling.four
  rw [hs,← right_distrib,hp,one_mul,← right_distrib,hp,one_mul]

theorem calibrated : t*(t*(t*(t*(t*out)))) = -𝟙 := by
  have ht := gain_eq o k
  rw [show r249M o = (𝟙 : QStar) from natCast_one,inv_one,mul_one] at ht
  change r248CEnergy o k * (𝟙 + (𝟙+𝟘)) = gain o k at ht
  rw [add_zero,left_distrib,mul_one] at ht
  have he : out = -(ofQ (gain o k) * ofQ (signal + signal)) := by
    unfold out
    rw [← mul_assoc,omegaRealTwo_mul_eq_add,← ofQ_add,ht]
  have hx (x : QStar) : t*(t*(ofQ x)) = ofQ (StarSampling.four x) := by
    rw [omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add,← ofQ_add,← ofQ_add]
    rfl
  rw [he,mul_neg,mul_neg,mul_neg,mul_neg,mul_neg,
    ← mul_assoc t (ofQ (gain o k)),← mul_assoc t (t*ofQ (gain o k)),
    hx,StarSampling.binary_triple,ofQ_one,one_mul,
    omegaRealTwo_mul_eq_add (ofQ (signal + signal)),← ofQ_add,hx]
  change -(ofQ (StarSampling.four (StarSampling.four signal))) = _
  rw [sigma_exact,StarSampling.ternary_nine,ofQ_one]

end LocalStar.Rootless.Interleave
