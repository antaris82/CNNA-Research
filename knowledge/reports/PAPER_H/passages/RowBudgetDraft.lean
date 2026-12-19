import EdgeReturnDraft
import FiniteEscapeDraft

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RowBudget
open StarCompression StarResonance PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Q" => r249Base
local notation "t" => omegaRealTwo
local notation "J" k => Child (r248Arity k)
local notation "L" => TreeN.PathLE
local notation "δ" => r73HaarSqDist

def offset (k : TreeN) : F := t*(𝟙 + -EdgeReturn.mass k)

def potential (k : TreeN) : F := ofQ (inv (r249M k))

def eight (r : F) := t*(t*(t*r))

def budget (k : TreeN) := offset k + eight (potential k)

theorem support (a : N) (k m : TreeN) (hk : L k m) (l : List (J k)) (x : H a) :
    P a (Q a m) (family a k m l x) = family a k m l x := by
  induction l with
  | nil => exact omegaHaarCompletion_reminimize_zero a _
  | cons j l ih =>
    have h : L (r248Arity k) (r248Arity m) := .succ_le _ _ (.succ_le _ _ hk)
    have hl : OmegaHaarAnchorLE (cut a k m j) (Q a m) :=
      p3gp_anchor_le a m j.idx (TreeN.lt_of_lt_of_le j.lt h)
    rw [family_cons,omegaHaarCompletion_reminimize_add,
      omegaHaarCompletion_reminimize_nested_up a _ _ hl,ih]

theorem carries (a : N) (k m : TreeN) (hk : L k m) (x e : H a)
    (hx : P a (Q a k) (D a x e) = D a x e) :
    P a (Q a m) (D a (turn a k m x) e) = D a (turn a k m x) e := by
  have h : OmegaHaarAnchorLE (Q a k) (Q a m) := ⟨hk,OmegaSelectedWordReach.origin⟩
  have he : D a (turn a k m x) e = D a (D a x e)
      (D a (S a t (star a k m x)) (S a t (P a (Q a k) (childMirror a k m x)))) := by
    apply omegaHaarCompletion_pair_ext a
    intro z
    change B a z (D a (omegaHaarCompletion_reflection a (Q a k) (childMirror a k m x)) e) = _
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_reflection_right,
      child_read,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right]
    let r := PE.var o
    let b := PE.var TreeN.one
    let c := PE.var TreeN.two
    let d := PE.var (s TreeN.two)
    have hh : polyCheck ((r + -(b + -c)) + -d) ((c + -d) + -(b + -r)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [t*B a z (P a (Q a k) (childMirror a k m x)),
      t*B a z (star a k m x),B a z x,B a z e]) hh
  have hm : P a (Q a m) (D a x e) = D a x e := by
    rw [← hx,omegaHaarCompletion_reminimize_nested_up a _ _ h]
  rw [he,omegaHaarCompletion_reminimize_difference,hm,omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_nested_up a _ _ h,star,support a k m hk]

theorem projected (a : N) (k m : TreeN) (hk : L k m) (i : J k) (z : H a)
    (hz : P a (Q a k) z = z) :
    B a (P a (Q a k) (U a (a,i.idx))) (star a k m z) = ofQ (gain k m)*B a (U a (a,i.idx)) z := by
  have hh : B a (P a (Q a k) (U a (a,i.idx))) (star a k m z) =
      ofQ (gain k m)*B a (P a (Q a k) (U a (a,i.idx))) z := by
    rw [StarOverlap.edge_projection,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,← star_pair]
    have he := congrArg (B a (star a k m (r249Eval a k [] i))) hz
    change B a _ (P a (Q a k) z) = _ at he
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,full_column a k m hk i,
      omegaHaarCompletion_pair_scale_left] at he
    rw [← he,mul_left_comm]
  rw [hh,omegaHaarCompletion_reminimize_selfAdjoint,hz]

theorem update (a : N) (k m : TreeN) (hk : L k m) (i : J k) (x : H a)
    (hx : P a (Q a k) (D a x (U a (a,i.idx))) = D a x (U a (a,i.idx))) :
    B a (U a (a,i.idx)) (turn a k m x) =
      (offset k + -B a (U a (a,i.idx)) x) + t*(t*(ofQ (gain k m)*(B a (U a (a,i.idx)) x + -𝟙))) := by
  let e := U a (a,i.idx)
  let u := P a (Q a k) e
  let r := B a e x
  have hg : B a u (star a k m x) = ofQ (gain k m)*(r + -𝟙) := by
    have he := projected a k m hk i _ hx
    rw [← star_pair,omegaHaarCompletion_pair_difference_right,star_pair,star_pair,
      RootLayer.star_root,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero,
      omegaHaarCompletion_pair_difference_right,r163EdgeUnit_pair_self] at he
    exact he
  have ha : B a u e = EdgeReturn.mass k := EdgeReturn.initial_mode a k i
  have hm : B a u x = (r + -𝟙) + EdgeReturn.mass k := by
    have he : B a u (D a x e) = B a e (D a x e) := by
      unfold u
      rw [omegaHaarCompletion_reminimize_selfAdjoint,hx]
    rw [omegaHaarCompletion_pair_difference_right,ha,omegaHaarCompletion_pair_difference_right,
      r163EdgeUnit_pair_self] at he
    rw [show r + -𝟙 = B a u x + -EdgeReturn.mass k from he.symm,LocalStar.sub_add_cancel']
  have hs := EdgeReturn.step a k m i x
  rw [EdgeReturn.mode_turn,EdgeReturn.shift,EdgeReturn.signal,EdgeReturn.signal,
    child_read,EdgeReturn.root] at hs
  change B a e (turn a k m x) + -r = t*(t*B a u (star a k m x) + -B a u x) at hs
  rw [hg,hm] at hs
  apply CRing.add_right_cancel (c := -r)
  rw [hs,offset,omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add (𝟙 + -EdgeReturn.mass k),omegaRealTwo_mul_eq_add (t*(ofQ (gain k m)*(r + -𝟙)))]
  let b := PE.var o
  let c := PE.var TreeN.one
  let d := PE.var TreeN.two
  let h := b + -((c + -PE.one) + d)
  have hp : polyCheck (h+h) ((((PE.one + -d)+(PE.one + -d)) + -c) + (b+b) + -c) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [t*(ofQ (gain k m)*(r + -𝟙)),r,EdgeReturn.mass k]) hp

theorem inv_move (k m : TreeN) (hk : L k m) : inv (r249M m) ≤ inv (r249M k) :=
  TOField.inv_le_inv (TOField.natCast_pos (TreeN.zero_lt_succ _))
    (TOField.natCast_le (.succ_le _ _ hk))

theorem telescope (k m l : TreeN) (hk : L k m) (hm : L m l) :
    𝟘 ≤ ofQ (gain k m) ∧ ofQ (gain k m) + potential l ≤ potential k := by
  have hd : (𝟘 : QStar) ≤ r249P m + -r249P k := by
    have hh := TOField.add_le_add_right (-r249P k)
      (TOField.natCast_le (K := QStar) (m := s (s k)) (n := s (s m)) (.succ_le _ _ (.succ_le _ _ hk)))
    rw [add_neg_cancel] at hh
    exact hh
  have hp := TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (K := QStar)
    (TreeN.zero_lt_succ m)))
  have hv : (𝟘 : QStar) ≤ (r249P m + -r249P k)*inv (r249M m) := TOField.mul_nonneg hd hp
  constructor
  · rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.mul_nonneg (TOField.le_of_lt (TOField.inv_pos
      (TOField.natCast_pos (TreeN.zero_lt_succ _)))) hv)
  · unfold potential
    rw [← ofQ_add]
    apply ofQ_le_ofQ
    have ha := TOField.mul_le_mul_of_nonneg_right hv (inv_move k (s k) (TreeN.le_succ k))
    apply TOField.le_trans (TOField.add_le_add ha (inv_move m l hm))
    have he : r249P m + -r249P k = r249M m + -r249M k := by
      rw [← r249_p_minus_one,← r249_p_minus_one,neg_add,neg_neg,
        add_comm (-r249P k),← add_assoc,add_assoc (r249P m),neg_add_cancel,add_zero]
    rw [he,right_distrib,neg_mul,mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) m),
      left_distrib,mul_one,mul_neg,← mul_assoc,inv_mul_cancel' (TField.natCast_succ_ne_zero
        (K := QStar) k),one_mul,LocalStar.sub_add_cancel']
    exact TOField.le_refl _

theorem offset_bounds (k l : TreeN) (hk : L k l) : 𝟘 ≤ offset l ∧ offset l ≤ offset k := by
  let r (i : TreeN) := 𝟙 + -inv (r249P i)
  have h0 : (𝟘 : QStar) ≤ r k := by
    have hh := TOField.inv_le_inv (K := QStar) TOField.zero_lt_one
      (show (𝟙 : QStar) ≤ r249P k by
        rw [← TOField.natCast_one]
        exact TOField.natCast_le (.succ_le _ _ (TreeN.zero_le _)))
    rw [TOField.inv_one] at hh
    have ht := TOField.add_le_add_left (𝟙 : QStar) (TOField.neg_le_neg hh)
    rw [add_neg_cancel] at ht
    exact ht
  have h1 : r k ≤ r l := TOField.add_le_add_left _ (TOField.neg_le_neg
    (inv_move (s k) (s l) (.succ_le _ _ hk)))
  have h2 : r l ≤ (𝟙 : QStar) := by
    have hh := TOField.add_le_add_left (𝟙 : QStar) (TOField.neg_le_neg (TOField.le_of_lt
      (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ (s l))))))
    rw [neg_zero,add_zero] at hh
    exact hh
  have hb := TOField.le_trans h0 h1
  have hu : r l*r l ≤ 𝟙 := by
    have hh := TOField.mul_le_mul_of_nonneg_left hb h2
    rw [mul_one] at hh
    exact TOField.le_trans hh h2
  have hl := TOField.le_trans (TOField.mul_le_mul_of_nonneg_left h0 h1)
    (TOField.mul_le_mul_of_nonneg_right hb h1)
  constructor
  · have hh : EdgeReturn.mass l ≤ 𝟙 := by rw [← ofQ_one]; exact ofQ_le_ofQ hu
    have ht := TreeR.add_le_add_left (𝟙 : F) (TreeR.neg_le_neg hh)
    rw [add_neg_cancel] at ht
    have hd := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ht
    rw [mul_zero] at hd
    exact hd
  · exact TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      (TreeR.add_le_add_left _ (TreeR.neg_le_neg (ofQ_le_ofQ hl)))

inductive History (a : N) (c start : TreeN) : TreeN → H a → Bool → Prop where
  | base : History a c start start (U a (a,c)) false
  | step {k m l : TreeN} {x : H a} {b : Bool} (h : History a c start k x b)
      (hkm : L k m) (hml : L m l) : History a c start l (turn a k m x) (!b)

def threshold (i : TreeN) := TOField.archBound (inv (eps (K := QStar) (s (s (s (s (s i)))))))

theorem eight_mono {x y : F} (h : x ≤ y) : eight x ≤ eight y :=
  TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h))

theorem eight_zero : eight 𝟘 = 𝟘 := by rw [eight,mul_zero,mul_zero,mul_zero]

theorem eight_add (x y : F) : eight (x+y) = eight x + eight y := by
  unfold eight
  rw [left_distrib,left_distrib,left_distrib]

theorem eight_nonneg (k : TreeN) : 𝟘 ≤ eight (potential k) := by
  rw [← eight_zero]
  apply eight_mono
  rw [← ofQ_zero]
  exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _))))

theorem disturbance (r g : F) (hr : r ≤ 𝟙) (hl : -r ≤ 𝟙) (hg : 𝟘 ≤ g) :
    t*(t*(g*(r + -𝟙))) ≤ 𝟘 ∧ -(t*(t*(g*(r + -𝟙)))) ≤ eight g := by
  have hm {x y : F} (h : x ≤ y) : t*(t*(g*x)) ≤ t*(t*(g*y)) :=
    TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (TreeR.mul_le_mul_of_nonneg_left hg h))
  have hh := hm (TreeR.add_le_add_right (-𝟙) hr)
  rw [add_neg_cancel,mul_zero,mul_zero,mul_zero] at hh
  have hu := hm (TreeR.add_le_add_right (𝟙 : F) hl)
  have he : -(r + -𝟙) = -r + 𝟙 := by rw [neg_add,neg_neg]
  rw [← he,mul_neg,mul_neg,mul_neg,left_distrib g 𝟙 𝟙,mul_one,← omegaRealTwo_mul_eq_add] at hu
  exact ⟨hh,hu⟩

theorem advance (e q f g u v w b : F) (he : e + u ≤ b) (hd : (f + -e) + u ≤ b)
    (hq : q ≤ 𝟘) (hq' : -q ≤ w) (hf : g ≤ f) (hw : w + v ≤ u) (hw0 : 𝟘 ≤ w) :
    ((f + -e) + q) + v ≤ b ∧ (g + -((f + -e) + q)) + v ≤ b := by
  have hu := TreeR.add_le_add_right v hw0
  rw [zero_add] at hu
  refine ⟨TreeR.le_trans ?_ hd,TreeR.le_trans ?_ he⟩
  · have hh := TreeR.add_le_add (TreeR.add_le_add_left (f + -e) hq) (TreeR.le_trans hu hw)
    rw [add_zero] at hh
    exact hh
  · have hh := TreeR.add_le_add (TreeR.add_le_add_right (-(f + -e)) hf) hq'
    rw [neg_add,neg_neg,← add_assoc f,add_neg_cancel,zero_add] at hh
    rw [neg_add,← add_assoc g,neg_add,neg_neg]
    have ht := TreeR.add_le_add_right v hh
    rw [add_assoc e] at ht
    exact TreeR.le_trans ht (TreeR.add_le_add_left _ hw)

def error (a : N) (c : TreeN) (x : H a) (b : Bool) : F :=
  B a (U a (a,c)) x + -SignMask.sign b 𝟙

theorem invariant (a : N) (c start k : TreeN) (x : H a) (b : Bool)
    (hc : TreeN.PathLT c (r248Arity start)) (h : History a c start k x b) :
    TreeN.PathLT c (r248Arity k) ∧ B a x x = 𝟙 ∧
    P a (Q a k) (D a x (U a (a,c))) = D a x (U a (a,c)) ∧
    error a c x b + eight (potential k) ≤ budget start ∧
    (offset k + -error a c x b) + eight (potential k) ≤ budget start := by
  induction h with
  | base =>
    refine ⟨hc,r163EdgeUnit_pair_self a _,?_,?_,?_⟩
    · apply omegaHaarCompletion_pair_ext a
      intro w
      rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_difference_right,
         omegaHaarCompletion_pair_difference_right,add_neg_cancel,add_neg_cancel]
    · change (B a (U a (a,c)) (U a (a,c)) + -𝟙) + _ ≤ _
      rw [r163EdgeUnit_pair_self,add_neg_cancel]
      exact TreeR.add_le_add_right _ (offset_bounds start start (TreeN.le_refl _)).1
    · change (offset start + -(B a (U a (a,c)) (U a (a,c)) + -𝟙)) + _ ≤ _
      rw [r163EdgeUnit_pair_self,add_neg_cancel,neg_zero,add_zero]
      exact TreeR.le_refl _
  | @step k m l x b _ hkm hml ih =>
    obtain ⟨hi,hx,hp,he,hd⟩ := ih
    have hl := TreeN.le_trans hkm hml
    refine ⟨TreeN.lt_of_lt_of_le hi (.succ_le _ _ (.succ_le _ _ hl)),?_,?_,?_⟩
    · rw [StarPeriod.turn_pair,hx]
    · have hh := carries a k m hkm _ _ hp
      have hh' : OmegaHaarAnchorLE (Q a m) (Q a l) := ⟨hml,OmegaSelectedWordReach.origin⟩
      rw [← hh,omegaHaarCompletion_reminimize_nested_up a _ _ hh']
    · let r := B a (U a (a,c)) x
      let g := ofQ (gain k m)
      have hs : error a c (turn a k m x) (!b) =
          ((offset k + -error a c x b) + t*(t*(g*(r + -𝟙)))) := by
        have hs' : SignMask.sign (!b) 𝟙 = -SignMask.sign b 𝟙 := by
          cases b
          · rfl
          · exact (neg_neg _).symm
        rw [error,error,update a k m hkm ⟨c,hi⟩ x hp,hs',neg_neg,neg_add,neg_neg,
          add_right_comm,add_assoc (offset k)]
      rw [hs]
      obtain ⟨hg,ht⟩ := telescope k m l hkm hml
      have hj := r61C_haarPair_cauchySchwarz a (U a (a,c)) x
      rw [r163EdgeUnit_pair_self,hx] at hj
      have hu := FiniteEscape.scalar r 𝟙 TreeR.zero_lt_one hj
      have hv := FiniteEscape.scalar (-r) 𝟙 TreeR.zero_lt_one (by rw [neg_mul,mul_neg,neg_neg]; exact hj)
      obtain ⟨hq,hq'⟩ := disturbance r g hu hv hg
      have hw := eight_mono ht
      rw [eight_add] at hw
      have hw0 := eight_mono hg
      rw [eight_zero] at hw0
      exact advance _ _ _ _ _ _ _ _ he hd hq hq' (offset_bounds k l hl).2 hw hw0

theorem both (a : N) (c start k : TreeN) (x : H a) (b : Bool)
    (hc : TreeN.PathLT c (r248Arity start)) (h : History a c start k x b) :
    error a c x b ≤ budget start ∧ -error a c x b ≤ budget start := by
  obtain ⟨_,_,_,he,hd⟩ := invariant a c start k x b hc h
  have hh (r : F) : r ≤ r + eight (potential k) := by
    have hl := TreeR.add_le_add_left r (eight_nonneg k)
    rw [add_zero] at hl
    exact hl
  have hz := TreeR.add_le_add_right (-error a c x b) (offset_bounds k k (TreeN.le_refl k)).1
  rw [zero_add] at hz
  exact ⟨TreeR.le_trans (hh _) he,TreeR.le_trans hz (TreeR.le_trans (hh _) hd)⟩

theorem distance (a : N) (c start k : TreeN) (x : H a) (f : N → Bool)
    (hc : TreeN.PathLT c (r248Arity start)) (h : History a c start k x (f a)) :
    δ a x (SignMask.flip a f (U a (a,c))) ≤ t * budget start := by
  have hx := (invariant a c start k x _ hc h).2.1
  have hh := both a c start k x _ hc h
  let e := U a (a,c)
  have he : B a (SignMask.flip a f e) (SignMask.flip a f e) = 𝟙 :=
    (SignMask.pair a f e e).trans (r163EdgeUnit_pair_self a _)
  change δ a x (SignMask.flip a f e) ≤ _
  rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    he,hx,omegaHaarCompletion_pair_comm a x (SignMask.flip a f e),omegaRealTwo_mul_eq_add,
    neg_add,neg_neg,add_comm (-(B a (SignMask.flip a f e) x)) 𝟙]
  have hb : 𝟙 + -B a (SignMask.flip a f e) x ≤ budget start := by
    unfold e
    rw [SignMask.edge]
    change 𝟙 + -B a (if f a then omegaHaarCompletion_neg a (U a (a,c)) else U a (a,c)) x ≤ _
    cases hf : f a with
    | false =>
      rw [hf] at hh
      have hd := hh.2
      change -(B a (U a (a,c)) x + -𝟙) ≤ _ at hd
      rw [neg_add,neg_neg,add_comm] at hd
      exact hd
    | true =>
      rw [hf] at hh
      have hd := hh.1
      change B a (U a (a,c)) x + -(-𝟙) ≤ _ at hd
      rw [neg_neg,add_comm] at hd
      change 𝟙 + -B a (omegaHaarCompletion_neg a (U a (a,c))) x ≤ _
      rw [omegaHaarCompletion_pair_neg_left,neg_neg]
      exact hd
  exact TreeR.add_le_add hb hb

theorem offset_small (k : TreeN) : offset k ≤ eight (potential k) := by
  let a := inv (r249P k)
  have hm : 𝟙 + -EdgeReturn.mass k = (potential (s k) + potential (s k)) + -ofQ (a*a) := by
    unfold EdgeReturn.mass potential
    rw [← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_add,← ofQ_neg,← ofQ_add]
    apply congrArg ofQ
    let r := PE.var o
    have h : polyCheck (PE.one + -((PE.one + -r)*(PE.one + -r))) ((r+r) + -(r*r)) = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [a]) h
  have hp : (𝟘 : QStar) ≤ a := TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos
    (TreeN.zero_lt_succ (s k))))
  have hh := TreeR.neg_le_neg (TreeR.ofQ_le_ofQ (TOField.mul_nonneg hp hp))
  rw [ofQ_zero,neg_zero] at hh
  have hk : potential (s k) ≤ potential k := TreeR.ofQ_le_ofQ (inv_move k (s k) (TreeN.le_succ k))
  have hu : 𝟘 ≤ potential k := TreeR.le_trans (by rw [← ofQ_zero]; exact TreeR.ofQ_le_ofQ hp) hk
  have hv := TreeR.add_le_add (TreeR.le_refl (potential k)) hu
  rw [add_zero] at hv
  have hw := TreeR.le_trans hk hv
  have hz := TreeR.add_le_add (TreeR.add_le_add hw hw) hh
  rw [add_zero] at hz
  rw [offset,hm,eight,omegaRealTwo_mul_eq_add (t*potential k),omegaRealTwo_mul_eq_add (potential k)]
  exact TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hz

theorem distance_eps (a : N) (c start k : TreeN) (x : H a) (f : N → Bool) (i : TreeN)
    (hc : TreeN.PathLT c (r248Arity start)) (hn : L (threshold i) start)
    (h : History a c start k x (f a)) :
    δ a x (SignMask.flip a f (U a (a,c))) ≤ ofQ (eps (K := QStar) i) := by
  have hd := distance a c start k x f hc h
  have hh := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
    (TreeR.add_le_add (offset_small start) (TreeR.le_refl (eight (potential start))))
  apply TreeR.le_trans hd
  apply TreeR.le_trans hh
  have hr := p3f_arity_inverse_small o (s (s (s (s (s i))))) start hn
  rw [TreeN.zero_add] at hr
  have ha := TOField.add_le_add hr hr
  rw [eps_succ_add] at ha
  have hb := TOField.add_le_add ha ha
  rw [eps_succ_add] at hb
  have hc' := TOField.add_le_add hb hb
  rw [eps_succ_add] at hc'
  have he := TOField.add_le_add hc' hc'
  rw [eps_succ_add] at he
  have hf := TOField.add_le_add he he
  rw [eps_succ_add] at hf
  unfold eight potential
  simp only [omegaRealTwo_mul_eq_add,← ofQ_add]
  exact ofQ_le_ofQ hf

end LocalStar.Rootless.RowBudget
