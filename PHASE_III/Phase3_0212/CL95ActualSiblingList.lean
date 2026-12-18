import Phase3_0202.FoilMultiChannelSpectrum
-- CR-claude-524a82d2f12546a29d44861ec895dd23 (claim 6f71d817f88842b29c9976f1fdcd1847): accepted candidate file candidates/CR-claude-524a82d2f12546a29d44861ec895dd23/6f71d817f88842b29c9976f1fdcd1847/CL95ActualSiblingList.lean, body verbatim; integrated as native module Phase3_0212.CL95ActualSiblingList.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxHeartbeats 600000
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "T" => omegaRealTwo
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "R" => omegaHaarCompletion_reflection
local notation "C" => ffMCSibCut
local notation "A" => ffMCSiblingSum
local notation "J" k => Child (r248Arity k)

private theorem c95_cons (p : N) (k : TreeN) (i : J k) (L : List (J k)) (x : H p) :
    A p k (i::L) x = G p (P p (C p k i) x) (A p k L x) := by
    change G p (S p 𝟙 (P p (C p k i) x)) (A p k L x) = _
    rw [omegaHaarCompletion_scale_one]

private theorem c95_disjoint (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    R251EdgeDisjoint (C p k i) (C p k j) :=
  p3gp_sibling_disjoint p (TreeN.succ k) (TreeN.succ k) i.idx j.idx
    (fun h' => h (Child.ext h'))

private theorem c95_sum_congr (p : N) (k : TreeN) (L : List (J k)) (x y : H p)
    (h : ∀ i, InL i L → P p (C p k i) x = P p (C p k i) y) : A p k L x = A p k L y := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      rw [c95_cons,c95_cons,h j (Or.inl rfl),ih (fun i hi => h i (Or.inr hi))]

private theorem c95_absent (p : N) (k : TreeN) (i : J k) (L : List (J k)) (x : H p)
    (h : ¬ InL i L) : P p (C p k i) (A p k L x) = Z p := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons j L ih =>
      rw [c95_cons,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (c95_disjoint p k i j
          (fun hij => h (Or.inl hij))),ih (fun hi => h (Or.inr hi)),omegaHaarCompletion_zero_add]

private theorem c95_present (p : N) (k : TreeN) (i : J k) (L : List (J k)) (x : H p)
    (hn : NodupL L) (hi : InL i L) : P p (C p k i) (A p k L x) = P p (C p k i) x := by
    induction L with
    | nil => exact False.elim hi
    | cons j L ih =>
      change (¬ InL j L) ∧ NodupL L at hn
      rcases hi with h | h
      · subst j
        rw [c95_cons,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
            c95_absent p k i L x hn.1,omegaHaarCompletion_add_zero]
      · have hij : i ≠ j := fun h' => hn.1 (h' ▸ h)
        rw [c95_cons,omegaHaarCompletion_reminimize_add,
          omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (c95_disjoint p k i j hij),
          ih hn.2 h,omegaHaarCompletion_zero_add]

private theorem c95_idem (p : N) (k : TreeN) (L : List (J k)) (hn : NodupL L) (x : H p) :
    A p k L (A p k L x) = A p k L x :=
    c95_sum_congr p k L _ _ (fun i hi => c95_present p k i L x hn hi)

private theorem c95_self (p : N) (k : TreeN) (L : List (J k)) (x y : H p) :
    B p (A p k L x) y = B p x (A p k L y) := by
    induction L with
    | nil =>
      exact (omegaHaarCompletion_pair_zero_left p y).trans
        (omegaHaarCompletion_pair_zero_right p x).symm
    | cons i L ih =>
      rw [c95_cons,c95_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_reminimize_selfAdjoint,ih]

def ewComplement (p : N) (a : OmegaHaarAnchorIndex) (x : H p) : H p :=
    D p x (S p T (P p a x))

def ewComplementWord (p : N) (L : List OmegaHaarAnchorIndex) (x : H p) : H p :=
    L.foldl (fun y a => ewComplement p a y) x

def ewWordParity {α : Type} : List α → F
    | [] => 𝟙
    | _::L => -ewWordParity L

private theorem ewComplement_scale (p : N) (a : OmegaHaarAnchorIndex) (s : F) (x : H p) :
    ewComplement p a (S p s x) = S p s (ewComplement p a x) := by
    unfold ewComplement
    rw [omegaHaarCompletion_reminimize_scale]
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    let t := PE.var o
    let aa := PE.var TreeN.one
    let b := PE.var (TreeN.succ TreeN.one)
    let c := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (aa*b + -(t*(aa*c))) (aa*(b+-(t*c))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [T,s,B p y x,B p y (P p a x)]) hc

private theorem ewComplementWord_scale (p : N) (L : List OmegaHaarAnchorIndex) (s : F) (x : H p) :
    ewComplementWord p L (S p s x) = S p s (ewComplementWord p L x) := by
    induction L generalizing x with
    | nil => rfl
    | cons a L ih =>
      change ewComplementWord p L (ewComplement p a (S p s x)) =
        S p s (ewComplementWord p L (ewComplement p a x))
      rw [ewComplement_scale,ih]

private theorem ewReflection_complement (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    R p a x = S p (-𝟙) (ewComplement p a x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_pair_scale_right,ewComplement,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    rw [neg_mul,one_mul,neg_add,neg_neg,add_comm]

theorem ff_ew_word_complement_sign (p : N) (L : List OmegaHaarAnchorIndex) (x : H p) :
    p3psWord p L x = S p (ewWordParity L) (ewComplementWord p L x) := by
    induction L generalizing x with
    | nil => exact (omegaHaarCompletion_scale_one p x).symm
    | cons a L ih =>
      change p3psWord p L (R p a x) =
        S p (-ewWordParity L) (ewComplementWord p L (ewComplement p a x))
      rw [ih,ewReflection_complement,ewComplementWord_scale,omegaHaarCompletion_scale_mul,
        mul_neg,mul_one]

private theorem c95_preserve (p : N) (k : TreeN) (i j : J k) (hne : j ≠ i) (x : H p) :
    P p (C p k j) (ewComplement p (C p k i) x) = P p (C p k j) x := by
    unfold ewComplement
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (c95_disjoint p k j i hne),
        omegaHaarCompletion_scale_zeroVector]
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_ew_sibling_list_word (p : N) (k : TreeN) (L : List (J k)) (hn : NodupL L) (x : H p) :
    ewComplementWord p (L.map (C p k)) x = D p x (S p T (A p k L x)) := by
    induction L generalizing x with
    | nil =>
      apply omegaHaarCompletion_pair_ext p
      intro y
      change B p y x = B p y (D p x (S p T (Z p)))
      rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    | cons i L ih =>
      change (¬ InL i L) ∧ NodupL L at hn
      change ewComplementWord p (L.map (C p k)) (ewComplement p (C p k i) x) = _
      rw [ih hn.2]
      have h := c95_sum_congr p k L (ewComplement p (C p k i) x) x
        (fun j hj => c95_preserve p k i j (fun h' => hn.1 (h' ▸ hj)) x)
      rw [h,c95_cons]
      apply omegaHaarCompletion_pair_ext p
      intro y
      unfold ewComplement
      simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_add_right]
      let t := PE.var o
      let a := PE.var TreeN.one
      let b := PE.var (TreeN.succ TreeN.one)
      let c := PE.var (TreeN.succ (TreeN.succ TreeN.one))
      have hc : polyCheck ((a + -(t*b)) + -(t*c)) (a + -(t*(b+c))) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [T,B p y x,B p y (P p (C p k i) x),B p y (A p k L x)]) hc

theorem ff_ew_sibling_list_defect_plane (p : N) (k : TreeN) (q : OmegaHaarAnchorIndex)
    (L : List (J k)) (hn : NodupL L) (v : H p) (l : F)
    (hv : P p q v = v) (he : P p q (A p k L v) = S p l v) :
    let x := omegaHaarCompletion_residual p q (A p k L v)
    let u := fun z => R p q (ewComplementWord p (L.map (C p k)) z)
    B p v x = 𝟘 ∧ B p x x = (l + -(l*l))*B p v v ∧
        u v = G p (S p (𝟙 + -(T*l)) v) (S p T x) ∧
        u x = G p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x) := by
    dsimp only
    let U := A p k L
    let x := omegaHaarCompletion_residual p q (U v)
    change P p q (U v) = S p l v at he
    have hsplit : G p (S p l v) x = U v := by
        rw [← he]
        exact omegaHaarCompletion_residual_decompose p q (U v)
    have hdark : P p q x = Z p := by
        change P p q (D p (U v) (P p q (U v))) = Z p
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have hself (y z : H p) : B p (U y) z = B p y (U z) := c95_self p k L y z
    have hvx : B p v x = 𝟘 := by
        calc
            B p v x = B p (P p q v) x := by rw [hv]
            _ = B p v (P p q x) := omegaHaarCompletion_reminimize_selfAdjoint p q v x
            _ = 𝟘 := by rw [hdark,omegaHaarCompletion_pair_zero_right]
    have hxx : B p x x = (l + -(l*l))*B p v v := by
        have h : B p (U v) (U v) = l*B p v v := by
            rw [hself v (U v)]
            change B p v (U (U v)) = _
            rw [show U (U v) = U v from c95_idem p k L hn v]
            calc
                B p v (U v) = B p (P p q v) (U v) := by rw [hv]
                _ = B p v (P p q (U v)) := omegaHaarCompletion_reminimize_selfAdjoint p q v (U v)
                _ = _ := by rw [he,omegaHaarCompletion_pair_scale_right]
        have hxl : B p x v = 𝟘 := (omegaHaarCompletion_pair_comm p x v).trans hvx
        rw [← hsplit,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_left,hvx,hxl,
            mul_zero,add_zero,zero_add,← mul_assoc] at h
        have hb := congrArg (fun k : F => -(l*l*B p v v)+k) h
        rw [← add_assoc,neg_add_cancel,zero_add,add_comm (-(l*l*B p v v)),← neg_mul,← right_distrib] at hb
        exact hb
    have ax : U x = S p (𝟙 + -l) (U v) := by
        have hxd : x = D p (U v) (S p l v) := by
            change D p (U v) (P p q (U v)) = _
            rw [he]
        apply omegaHaarCompletion_pair_ext p
        intro y
        rw [hxd,← hself y,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_scale_right,hself y (U v),hself y v,
            show U (U v) = U v from c95_idem p k L hn v,
            omegaHaarCompletion_pair_scale_right,right_distrib,one_mul,neg_mul]
    refine ⟨hvx,hxx,?_,?_⟩
    · change R p q (ewComplementWord p (L.map (C p k)) v) = _
      rw [ff_ew_sibling_list_word p k L hn v]
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [omegaHaarCompletion_pair_reflection_right,
          omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hv,he]
      change T * B p y (D p v (S p T (S p l v))) + -B p y (D p v (S p T (U v))) = _
      rw [← hsplit]
      simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_add_right]
      let t := PE.one+PE.one
      let k := PE.var o
      let a := PE.var TreeN.one
      let b := PE.var (TreeN.succ TreeN.one)
      have c : polyCheck (t*(a+-(t*(k*a))) + -(a+-(t*(k*a+b))))
          ((PE.one + -(t*k))*a+t*b) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [l,B p y v,B p y x]) c
    · change R p q (ewComplementWord p (L.map (C p k)) x) = _
      have hp : P p q (ewComplementWord p (L.map (C p k)) x) = S p (-(T*(l+-(l*l)))) v := by
        rw [ff_ew_sibling_list_word p k L hn x,omegaHaarCompletion_reminimize_difference,
          omegaHaarCompletion_reminimize_scale,hdark]
        change D p (Z p) (S p T (P p q (U x))) = _
        rw [ax,omegaHaarCompletion_reminimize_scale,he,omegaHaarCompletion_scale_mul]
        apply omegaHaarCompletion_pair_ext p
        intro y
        simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
          omegaHaarCompletion_pair_scale_right,zero_add]
        let t := PE.var o
        let k := PE.var TreeN.one
        let a := PE.var (TreeN.succ TreeN.one)
        have hc : polyCheck (-(t*(PE.one+-k)*(k*a))) ((-(t*(k+-(k*k))))*a) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [T,l,B p y v]) hc
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [omegaHaarCompletion_pair_reflection_right,hp,
          ff_ew_sibling_list_word p k L hn x]
      change T * B p y (S p (-(T*(l+-(l*l)))) v) + - B p y (D p x (S p T (U x))) = _
      rw [ax,← hsplit]
      simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_add_right]
      let t := PE.one+PE.one
      let k := PE.var o
      let a := PE.var TreeN.one
      let b := PE.var (TreeN.succ TreeN.one)
      have c : polyCheck (t*((-(t*(k+-(k*k))))*a) + -(b+-(t*((PE.one+-k)*(k*a+b)))))
          ((-(t*(k+-(k*k))))*a+(PE.one+-(t*k))*b) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [l,B p y v,B p y x]) c


private theorem c95_reflection_scale (p : N) (q : OmegaHaarAnchorIndex) (s : F) (x : H p) :
    R p q (S p s x) = S p s (R p q x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_reflection_right]
    let t := PE.var o
    let a := PE.var TreeN.one
    let b := PE.var (TreeN.succ TreeN.one)
    let c := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (t*(a*b)+ -(a*c)) (a*(t*b+ -c)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [T,s,B p y (P p q x),B p y x]) hc

theorem ff_ew_sibling_actual_word_sign (p : N) (k : TreeN) (q : OmegaHaarAnchorIndex)
    (L : List (J k)) (x : H p) :
    p3psWord p (L.map (C p k) ++ [q]) x =
        S p (ewWordParity (L.map (C p k))) (R p q (ewComplementWord p (L.map (C p k)) x)) := by
    unfold p3psWord
    rw [List.foldl_append]
    change R p q (p3psWord p (L.map (C p k)) x) = _
    rw [ff_ew_word_complement_sign,c95_reflection_scale]

private theorem c95_chart_fixed (p : N) (k : TreeN) (L : List (J k)) (f : (J k) → QStar) :
    P p (r249Base p k) (ffMCSiblingChart p k L f) = ffMCSiblingChart p k L f := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons i L ih =>
      change P p (r249Base p k)
          (G p (S p (ofQ (f i)) (ffMCSibV p k i)) (ffMCSiblingChart p k L f)) =
          G p (S p (ofQ (f i)) (ffMCSibV p k i)) (ffMCSiblingChart p k L f)
      rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
          r249_eval_fixed p k [] i, ih]

theorem ff_ew_sibling_actual_list (p : N) (k : TreeN) (L : List (J k))
    (hn : NodupL L) (f : (J k) → QStar) (mode : Bool)
    (hc : mode = true → sumL L f = 𝟘) :
    let q := r249Base p k
    let v := ffMCSiblingChart p k L (if mode then f else fun _ => 𝟙)
    let l : F := if mode then ofQ (inv (r249P k) * inv (r249P k)) else
      ofQ (((inv (r249P k)*inv (r249P k))*inv (r249P k)) *
        (r249P k + -natCast (K := QStar) (Word.depth L)))
    let x := omegaHaarCompletion_residual p q (A p k L v)
    let s := ewWordParity (L.map (C p k))
    let u := p3psWord p (L.map (C p k) ++ [q])
    B p v x = 𝟘 ∧ B p x x = (l + -(l*l))*B p v v ∧
        u v = S p s (G p (S p (𝟙 + -(T*l)) v) (S p T x)) ∧
        u x = S p s (G p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x)) := by
    dsimp only
    rw [ff_ew_sibling_actual_word_sign,ff_ew_sibling_actual_word_sign]
    let v := ffMCSiblingChart p k L (if mode then f else fun _ => 𝟙)
    let l : F := if mode then ofQ (inv (r249P k) * inv (r249P k)) else
      ofQ (((inv (r249P k)*inv (r249P k))*inv (r249P k)) *
        (r249P k + -natCast (K := QStar) (Word.depth L)))
    have he : P p (r249Base p k) (A p k L v) = S p l v := by
      cases mode
      · simp only [v,l,Bool.false_eq_true,ite_false]
        exact ff_mc_sibling_collective_eigen p k L hn
      · simp only [v,l,ite_true]
        exact ff_mc_sibling_contrast_eigen p k L hn f (hc rfl)
    have h := ff_ew_sibling_list_defect_plane p k (r249Base p k) L hn v l
      (c95_chart_fixed p k L _) he
    exact ⟨h.1,h.2.1,congrArg (S p _) h.2.2.1,congrArg (S p _) h.2.2.2⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_word_complement_sign
#print axioms LocalStar.Rootless.ff_ew_sibling_list_word

#print axioms LocalStar.Rootless.ff_ew_sibling_list_defect_plane

#print axioms LocalStar.Rootless.ff_ew_sibling_actual_word_sign
#print axioms LocalStar.Rootless.ff_ew_sibling_actual_list
