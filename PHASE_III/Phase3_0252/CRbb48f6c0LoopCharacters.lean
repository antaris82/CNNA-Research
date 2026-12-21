import ConsolidatedRun2.B04MarkedHolonomy

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.LoopCharacters

local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
local notation "Z" => ((𝟘,𝟘) : C)
local notation "h2" => (TreeR.ofQ omegaHalfQ)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev Plane := C × C

def channels (z : Plane) : Plane :=
    ((z.1.1 + -z.2.2,z.2.1 + z.1.2),(z.1.1 + z.2.2,z.2.1 + -z.1.2))

def restore (w : Plane) : Plane :=
    ((h2*(w.1.1+w.2.1),h2*(w.1.2 + -w.2.2)),
     (h2*(w.1.2+w.2.2),h2*(w.2.1 + -w.1.1)))

def rotate (q : C) (z : Plane) : Plane := (P q z.1,P q z.2)
def diagonal (q : C) (w : Plane) : Plane := (P q w.1,P (bar q) w.2)
def mirror (z : Plane) : Plane := (bar z.1,bar z.2)
def times (q : C) (z : Plane) : Plane :=
    ((q.1*z.1.1 + -(q.2*z.2.1),q.1*z.1.2 + -(q.2*z.2.2)),
     (q.2*z.1.1 + q.1*z.2.1,q.2*z.1.2 + q.1*z.2.2))

theorem half_double (x : K) : h2 * (x+x) = x := by
    have hh := omegaRealHalf_two_mul x
    unfold omegaRealTwo at hh
    rw [right_distrib,one_mul] at hh
    exact hh

theorem avg (x y : K) : h2 * ((x+y)+(x+ -y)) = x := by
    rw [add_add_add_comm,add_neg_cancel,add_zero,half_double]

theorem diff (x y : K) : h2 * ((x+y) + -(x+ -y)) = y := by
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,half_double]

theorem restore_channels (z : Plane) : restore (channels z) = z := by
    apply Prod.ext <;> apply Prod.ext
    · dsimp only [restore,channels]
      rw [add_comm,avg]
    · exact diff _ _
    · exact avg _ _
    · exact diff _ _

theorem channels_restore (w : Plane) : channels (restore w) = w := by
    apply Prod.ext <;> apply Prod.ext <;> dsimp only [restore,channels]
    · rw [← mul_neg,← left_distrib,add_comm w.1.1 w.2.1,diff]
    · rw [← left_distrib,avg]
    · rw [← left_distrib,add_comm w.1.1 w.2.1,avg]
    · rw [← mul_neg,← left_distrib,diff]

theorem channels_injective (z w : Plane) (e : channels z = channels w) : z = w :=
    (restore_channels z).symm.trans ((congrArg restore e).trans (restore_channels w))

theorem mirror_interchanges (z : Plane) :
    channels (mirror z) = ((channels z).2,(channels z).1) := by
    simp only [mirror,channels,r173RotationInv,neg_neg]

theorem conjugate_product (q r : C) : bar (P q r) = P (bar q) (bar r) := by
    simp only [r173RotationInv,r173RotationMul,neg_add,neg_mul,mul_neg,neg_neg]

theorem compose (q r : C) (w : Plane) :
    diagonal q (diagonal r w) = diagonal (P q r) w := by
    simp only [diagonal,conjugate_product,r173Rotation_mul_assoc]

theorem inverse (q : C) (hq : r173RotationUnit q) (w : Plane) :
    diagonal (bar q) (diagonal q w) = w := by
    rw [compose,r173Rotation_mul_comm,r173Rotation_mul_inv q hq]
    have h : bar r173RotationOne = r173RotationOne := by
        simp only [r173RotationInv,r173RotationOne,neg_zero]
    unfold diagonal
    rw [h,r173Rotation_mul_comm,r173Rotation_mul_comm r173RotationOne,
        r173Rotation_mul_one,r173Rotation_mul_one]

theorem intertwines (q : C) (z : Plane) :
    channels (rotate q z) = diagonal q (channels z) := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [channels,rotate,diagonal,r173RotationMul,r173RotationInv,left_distrib,
        neg_add,neg_mul,mul_neg,neg_neg]
    · rw [add_add_add_comm,add_comm (-(q.2*z.1.2)),add_add_add_comm]
    · rw [add_add_add_comm,add_comm _ (q.1*z.1.2),add_add_add_comm,add_comm]
    · rw [add_add_add_comm,add_comm (-(q.2*z.1.2)),add_add_add_comm]
    · rw [add_add_add_comm,add_comm _ (-(q.1*z.1.2)),add_add_add_comm,add_comm]

theorem channels_times (q : C) (z : Plane) :
    channels (times q z) = (P q (channels z).1,P q (channels z).2) := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [channels,times,r173RotationMul,left_distrib,neg_add,mul_neg,neg_neg]
    · rw [add_comm _ (-(q.1*z.2.2)),add_add_add_comm]
    · rw [add_comm _ (-(q.2*z.2.2)),add_add_add_comm]
    · rw [add_comm _ (q.1*z.2.2),add_add_add_comm]
    · rw [add_comm _ (q.2*z.2.2),add_add_add_comm]

theorem plus_eigen (q : C) (z : Plane) (e : (channels z).2 = Z) :
    rotate q z = times q z := by
    apply channels_injective
    rw [intertwines,channels_times]
    simp only [diagonal,e,r173RotationMul,mul_zero,neg_zero,add_zero]

theorem minus_eigen (q : C) (z : Plane) (e : (channels z).1 = Z) :
    rotate q z = times (bar q) z := by
    apply channels_injective
    rw [intertwines,channels_times]
    simp only [diagonal,e,r173RotationMul,mul_zero,neg_zero,add_zero]

theorem plus_realization (q w : C) :
    channels (restore (w,Z)) = (w,Z) ∧
    rotate q (restore (w,Z)) = times q (restore (w,Z)) := by
    refine ⟨channels_restore _,plus_eigen q _ ?_⟩
    rw [channels_restore]

theorem minus_realization (q w : C) :
    channels (restore (Z,w)) = (Z,w) ∧
    rotate q (restore (Z,w)) = times (bar q) (restore (Z,w)) := by
    refine ⟨channels_restore _,minus_eigen q _ ?_⟩
    rw [channels_restore]

theorem real_pair (v : C) : channels (v,Z) = (v,bar v) := by
    simp only [channels,r173RotationInv,neg_zero,zero_add,add_zero]

theorem real_equal_weight (v : C) :
    r173RotationNorm (channels (v,Z)).1 = r173RotationNorm (channels (v,Z)).2 := by
    rw [real_pair]
    simp only [r173RotationInv,r173RotationNorm,neg_mul,mul_neg,neg_neg]

theorem real_no_pure (v : C)
    (e : (channels (v,Z)).1 = Z ∨ (channels (v,Z)).2 = Z) : v = Z := by
    rw [real_pair] at e
    rcases e with h | h
    · exact h
    · change bar v = Z at h
      have hh := congrArg bar h
      simp only [r173RotationInv,neg_neg,neg_zero] at hh
      exact hh

theorem nonreal_iff (q : C) : q ≠ bar q ↔ q.2 ≠ 𝟘 := by
    constructor
    · intro h e
      apply h
      rw [show bar q = (q.1,-q.2) from rfl,e,neg_zero,← e]
    · intro h e
      have hh : q.2 = -q.2 := congrArg Prod.snd e
      apply h
      rw [← half_double q.2,hh,← hh]
      have hzero : q.2 + q.2 = 𝟘 := by
          exact (congrArg (fun x => q.2 + x) hh).trans (add_neg_cancel q.2)
      rw [hzero,mul_zero]

def act (p : N) (A B : V p) (z : Plane) : V p × V p :=
    (r169Frame p A B z.1.1 z.1.2,r169Frame p A B z.2.1 z.2.2)
def twice (p : N) (H : R165Endo p) (u : V p × V p) : V p × V p := (H u.1,H u.2)
def Implements (p : N) (A B : V p) (H : R165Endo p) (q : C) : Prop :=
    ∀ z : Plane, twice p H (act p A B z) = act p A B (rotate q z)

theorem implements_unique (p : N) (A B : V p) (h : r170OrthonormalFrame p A B)
    (H : R165Endo p) (q r : C) (hq : Implements p A B H q) (hr : Implements p A B H r) :
    q = r := by
    have e := congrArg Prod.fst ((hq (r173RotationOne,Z)).symm.trans (hr (r173RotationOne,Z)))
    change r169Frame p A B (P q r173RotationOne).1 (P q r173RotationOne).2 =
        r169Frame p A B (P r r173RotationOne).1 (P r r173RotationOne).2 at e
    rw [r173Rotation_mul_one,r173Rotation_mul_one] at e
    have hn : (𝟙 : K) ≠ 𝟘 := r171Positive_ne_zero _ TreeR.zero_lt_one
    obtain ⟨e1,e2⟩ := r169Frame_injective p A B 𝟙 𝟙 hn hn h.1 h.2.1 h.2.2 _ _ _ _ e
    exact Prod.ext e1 e2

theorem implements_compose (p : N) (A B : V p)
    (H G : R165Endo p) (q r : C) (hq : Implements p A B H q) (hr : Implements p A B G r) :
    Implements p A B (fun u => H (G u)) (P q r) := by
    intro z
    change twice p H (twice p G (act p A B z)) = _
    rw [hr z,hq (rotate r z)]
    simp only [rotate,r173Rotation_mul_assoc]

theorem loop_frame (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ A B : V p, r170OrthonormalFrame p A B ∧
        (∀ U, r171FrameMember p A B U ↔ r173MarkingMember p v c M U) ∧
        ∀ H : R165Endo p, r173Holonomy p v c M H →
        ∃ q : C, r173RotationUnit q ∧ Implements p A B H q := by
    obtain ⟨A,B,hF,hmem,hall⟩ := r176Marked_holonomy_rotation p v c M
    refine ⟨A,B,hF,hmem,?_⟩
    intro H hH
    obtain ⟨q,hq,hrot⟩ := hall H hH
    refine ⟨q,hq,?_⟩
    intro z
    dsimp only [twice,act]
    rw [hrot,hrot,r173RotationAction_coordinates p A B q hF,
        r173RotationAction_coordinates p A B q hF]
    rfl

theorem loop_channels (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ A B : V p, r170OrthonormalFrame p A B ∧
        (∀ U, r171FrameMember p A B U ↔ r173MarkingMember p v c M U) ∧
        ∀ H : R165Endo p, r173Holonomy p v c M H →
        ∃ q : C, r173RotationUnit q ∧ r173RotationUnit (bar q) ∧
        (∀ w : Plane, twice p H (act p A B (restore w)) =
            act p A B (restore (diagonal q w))) ∧
        (∀ w : C, twice p H (act p A B (restore (w,Z))) =
            act p A B (times q (restore (w,Z)))) ∧
        (∀ w : C, twice p H (act p A B (restore (Z,w))) =
            act p A B (times (bar q) (restore (Z,w)))) := by
    obtain ⟨A,B,hF,hmem,hall⟩ := loop_frame p v c M
    refine ⟨A,B,hF,hmem,?_⟩
    intro H hH
    obtain ⟨q,hq,h⟩ := hall H hH
    refine ⟨q,hq,r173Rotation_inv_unit q hq,?_,?_,?_⟩
    · intro w
      rw [h (restore w)]
      apply congrArg (act p A B)
      apply channels_injective
      rw [intertwines,channels_restore,channels_restore]
    · intro w
      rw [h (restore (w,Z)),(plus_realization q w).2]
    · intro w
      rw [h (restore (Z,w)),(minus_realization q w).2]

open ListOps

theorem fixed_comp (p : N) (A X Y W : V p) (L R : R165Endo p)
    (lf : r172FixedPairIsometry p A X Y L) (rf : r172FixedPairIsometry p A Y W R) :
    r172FixedPairIsometry p A X W (fun u => R (L u)) := by
    refine ⟨?_,?_,?_⟩
    · intro x y
      dsimp only
      obtain ⟨a,b,e⟩ := lf.1 x y
      rw [e]
      exact rf.1 a b
    · dsimp only
      rw [lf.2.1,rf.2.1]
    · intro x y a b
      dsimp only
      rw [← lf.2.2 x y a b]
      obtain ⟨i,j,e⟩ := lf.1 x y
      obtain ⟨k,l,d⟩ := lf.1 a b
      rw [e,d]
      exact rf.2.2 i j k l

theorem double_rectangle (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ H G : R165Endo p, r173Holonomy p v c M H ∧ r173Holonomy p v c M G ∧
        H (r173MarkingA p v c M) ≠ r173MarkingA p v c M ∧
        G (r173MarkingA p v c M) ≠ r173MarkingA p v c M ∧
        H (r173MarkingA p v c M) ≠ G (r173MarkingA p v c M) := by
    cases M with
    | mk cs ds hc hd hv ha hm =>
      let es := omegaFreshChildLabel cs :: cs
      let fs := omegaFreshChildLabel ds :: ds
      let gs := omegaFreshChildLabel fs :: fs
      have he : NodupL es := ⟨omegaFreshChildLabel_not_mem cs,hc⟩
      have hf : NodupL fs := ⟨omegaFreshChildLabel_not_mem ds,hd⟩
      have hg : NodupL gs := ⟨omegaFreshChildLabel_not_mem fs,hf⟩
      have hl : ∀ j, InL j cs → InL j es := fun _ h => Or.inr h
      have hr : ∀ j, InL j ds → InL j fs := fun _ h => Or.inr h
      have hs : ∀ j, InL j fs → InL j gs := fun _ h => Or.inr h
      have hz := hl c hv
      have hb : TreeN.PathLT TreeN.zero (countL es) := TreeN.zero_lt_succ _
      have hn : TreeN.PathLT TreeN.zero (countL fs) := TreeN.zero_lt_succ _
      have ht : TreeN.PathLT TreeN.zero (countL gs) := TreeN.zero_lt_succ _
      have x : countL cs ≠ countL es := TreeN.ne_of_lt (TreeN.lt_succ_self _)
      have y : countL ds ≠ countL fs := TreeN.ne_of_lt (TreeN.lt_succ_self _)
      have z : countL fs ≠ countL gs := TreeN.ne_of_lt (TreeN.lt_succ_self _)
      have yz : countL ds ≠ countL gs := TreeN.ne_of_lt
        (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))
      let D : r173Marking c := ⟨cs,ds,hc,hd,hv,ha,hm⟩
      let E : r173Marking c := ⟨es,ds,he,hd,hz,hb,hm⟩
      let F : r173Marking c := ⟨cs,fs,hc,hf,hv,ha,hn⟩
      let G : r173Marking c := ⟨es,fs,he,hf,hz,hb,hn⟩
      let I : r173Marking c := ⟨cs,gs,hc,hg,hv,ha,ht⟩
      let J : r173Marking c := ⟨es,gs,he,hg,hz,hb,ht⟩
      obtain ⟨L,hL⟩ := r173MarkedLeft_reversible p v c cs ds es hc hd he hv hl x ha hm hb
      obtain ⟨L',hL'⟩ := r173MarkedLeft_reversible p v c cs fs es hc hf he hv hl x ha hn hb
      obtain ⟨L'',hL''⟩ := r173MarkedLeft_reversible p v c cs gs es hc hg he hv hl x ha ht hb
      obtain ⟨R,hR⟩ := r173MarkedRight_reversible p v c cs ds fs hc hd hf hv hr y ha hm hn
      obtain ⟨R',hR'⟩ := r173MarkedRight_reversible p v c es ds fs he hd hf hz hr y hb hm hn
      obtain ⟨S,hS⟩ := r173MarkedRight_reversible p v c cs fs gs hc hf hg hv hs z ha hn ht
      obtain ⟨S',hS'⟩ := r173MarkedRight_reversible p v c es fs gs he hf hg hz hs z hb hn ht
      have pL : r173MarkingPath p v c D E L := .left D E L rfl hl x hL
      have pL' : r173MarkingPath p v c F G L' := .left F G L' rfl hl x hL'
      have pL'' : r173MarkingPath p v c I J L'' := .left I J L'' rfl hl x hL''
      have pR : r173MarkingPath p v c D F R := .right D F R rfl hr y hR
      have pR' : r173MarkingPath p v c E G R' := .right E G R' rfl hr y hR'
      have pS : r173MarkingPath p v c F I S := .right F I S rfl hs z hS
      have pS' : r173MarkingPath p v c G J S' := .right G J S' rfl hs z hS'
      let U : r173MarkingIso p v c D J := r173PlaneIso_comp p _ _ _ _ _ _
        (r173PlaneIso_comp p _ _ _ _ _ _ L R') S'
      let W : r173MarkingIso p v c D J := r173PlaneIso_comp p _ _ _ _ _ _
        (r173PlaneIso_comp p _ _ _ _ _ _ R L') S'
      let T : r173MarkingIso p v c D J := r173PlaneIso_comp p _ _ _ _ _ _
        (r173PlaneIso_comp p _ _ _ _ _ _ R S) L''
      have pU : r173MarkingPath p v c D J U := .join (.join pL pR') pS'
      have pW : r173MarkingPath p v c D J W := .join (.join pR pL') pS'
      have pT : r173MarkingPath p v c D J T := .join (.join pR pS) pL''
      have l := r172LeftOriented_fixed p v c cs ds es _ hL
      have l' := r172LeftOriented_fixed p v c cs fs es _ hL'
      have l'' := r172LeftOriented_fixed p v c cs gs es _ hL''
      have r := r172RightOriented_fixed p v c cs ds fs _ hR
      have r' := r172RightOriented_fixed p v c es ds fs _ hR'
      have s := r172RightOriented_fixed p v c cs fs gs _ hS
      have s' := r172RightOriented_fixed p v c es fs gs _ hS'
      let A := r173MarkingA p v c D
      have a := r173MarkingA_mem p v c D
      have uw : U.forward A ≠ W.forward A := by
        intro e
        apply r172MarkedRectangle_nonflat p v c cs es ds fs hc he hd hf hv hz x y ha hb hm hn _ _ _ _ l r r' l'
        exact r173PlaneIso_injective p _ _ _ _ S' _ _ (R'.forward_mem _ (L.forward_mem _ a))
            (L'.forward_mem _ (R.forward_mem _ a)) e
      have wt : W.forward A ≠ T.forward A := by
        change S'.forward (L'.forward (R.forward A)) ≠ L''.forward (S.forward (R.forward A))
        have ra : R.forward A = A := r.2.1
        rw [ra]
        exact r172MarkedRectangle_nonflat p v c cs es fs gs hc he hf hg hv hz x z ha hb hn ht _ _ _ _ l' s s' l''
      have ut : U.forward A ≠ T.forward A :=
        r172MarkedRectangle_nonflat p v c cs es ds gs hc he hd hg hv hz x yz ha hb hm ht
          L.forward (fun u => S.forward (R.forward u)) (fun u => S'.forward (R'.forward u))
          L''.forward l (fixed_comp p _ _ _ _ _ _ r s) (fixed_comp p _ _ _ _ _ _ r' s') l''
      refine ⟨fun u => T.backward (U.forward u),fun u => T.backward (W.forward u),
        ⟨_,.join pU (.reverse pT),fun _ _ => rfl⟩,⟨_,.join pW (.reverse pT),fun _ _ => rfl⟩,?_,?_,?_⟩
      · intro e
        have h := congrArg T.forward e
        rw [T.right_inverse _ (U.forward_mem _ a)] at h
        exact ut h
      · intro e
        have h := congrArg T.forward e
        rw [T.right_inverse _ (W.forward_mem _ a)] at h
        exact wt h
      · intro e
        have h := congrArg T.forward e
        rw [T.right_inverse _ (U.forward_mem _ a),T.right_inverse _ (W.forward_mem _ a)] at h
        exact uw h

theorem real_unit_moving (q : C) (hq : r173RotationUnit q)
    (hne : q ≠ r173RotationOne) (he : q = bar q) :
    q = (-𝟙,𝟘) := by
    have hh : q.2 = -q.2 := congrArg Prod.snd he
    have hzero : q.2 + q.2 = 𝟘 :=
        (congrArg (fun x => q.2 + x) hh).trans (add_neg_cancel q.2)
    have hz : q.2 = 𝟘 := by rw [← half_double q.2,hzero,mul_zero]
    have hn : q.1 + -𝟙 ≠ 𝟘 := fun h =>
        hne (Prod.ext (CRing.eq_of_add_neg_eq_zero h) hz)
    change q.1*q.1 + q.2*q.2 = 𝟙 at hq
    rw [hz,mul_zero,add_zero] at hq
    have e : (q.1 + -𝟙)*(q.1+𝟙) = 𝟘 := by
        rw [right_distrib,neg_mul,one_mul,left_distrib,mul_one,hq,add_comm 𝟙,add_neg_cancel]
    exact Prod.ext (CRing.add_eq_zero_iff_eq_neg (TreeR.eq_zero_of_mul_eq_zero_of_ne hn e)) hz

theorem distinguished_characters (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ (A B : V p) (H G : R165Endo p) (q r : C),
        r170OrthonormalFrame p A B ∧
        (∀ U, r171FrameMember p A B U ↔ r173MarkingMember p v c M U) ∧
        r173Holonomy p v c M H ∧ r173Holonomy p v c M G ∧
        r173RotationUnit q ∧ r173RotationUnit r ∧
        Implements p A B H q ∧ Implements p A B G r ∧
        q ≠ r173RotationOne ∧ r ≠ r173RotationOne ∧ q ≠ r ∧
        (q,r) ≠ (bar q,bar r) := by
    obtain ⟨H,G,hH,hG,hm,hn,hd⟩ := double_rectangle p v c M
    obtain ⟨A,B,hF,hmem,hall⟩ := r176Marked_holonomy_rotation p v c M
    obtain ⟨q,hq,hrot⟩ := hall H hH
    obtain ⟨r,hr,hrot'⟩ := hall G hG
    obtain ⟨x,y,hxy⟩ := (hmem _).mpr (r173MarkingA_mem p v c M)
    have h1 : q ≠ r173RotationOne := by
        intro e
        apply hm
        rw [hxy,hrot,e,r173RotationAction_one p A B hF]
    have hsecond : r ≠ r173RotationOne := by
        intro e
        apply hn
        rw [hxy,hrot',e,r173RotationAction_one p A B hF]
    have h3 : q ≠ r := by
        intro e
        apply hd
        rw [hxy,hrot,hrot',e]
    refine ⟨A,B,H,G,q,r,hF,hmem,hH,hG,hq,hr,?_,?_,h1,hsecond,h3,?_⟩
    · intro z
      dsimp only [twice,act]
      rw [hrot,hrot,r173RotationAction_coordinates p A B q hF,
          r173RotationAction_coordinates p A B q hF]
      rfl
    · intro z
      dsimp only [twice,act]
      rw [hrot',hrot',r173RotationAction_coordinates p A B r hF,
          r173RotationAction_coordinates p A B r hF]
      rfl
    · intro he
      exact h3 ((real_unit_moving q hq h1 (congrArg Prod.fst he)).trans
        (real_unit_moving r hr hsecond (congrArg Prod.snd he)).symm)

theorem nonzero_norm (x : C) (hx : x ≠ Z) : r173RotationNorm x ≠ 𝟘 := by
    intro e
    apply hx
    have hz (a b : K) (h : a*a+b*b = 𝟘) : a = 𝟘 := by
        have hh := TreeR.add_le_add_left (a*a) (omegaReal_square_nonneg b)
        rw [h,add_zero] at hh
        exact TreeR.eq_of_not_not_eq (fun hn =>
            TreeR.mul_ne_zero' hn hn (TreeR.le_antisymm hh (omegaReal_square_nonneg a)))
    unfold r173RotationNorm at e
    exact Prod.ext (hz _ _ e) (hz _ _ ((add_comm _ _).trans e))

theorem cancel_sample (q r x : C) (hx : x ≠ Z) (e : P q x = P r x) : q = r := by
    have m : P x (bar x) = (r173RotationNorm x,𝟘) := by
        apply Prod.ext
        · simp only [r173RotationMul,r173RotationInv,r173RotationNorm,mul_neg,neg_neg]
        · simp only [r173RotationMul,r173RotationInv,mul_neg]
          rw [mul_comm,add_neg_cancel]
    have h := congrArg (fun y => P y (bar x)) e
    rw [r173Rotation_mul_assoc,r173Rotation_mul_assoc,m] at h
    simp only [r173RotationMul,mul_zero,neg_zero,add_zero] at h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    dsimp only at a b
    rw [mul_comm,mul_comm r.1] at a
    rw [mul_comm,mul_comm r.2] at b
    exact Prod.ext (TreeR.mul_left_cancel_of_ne (nonzero_norm x hx) a)
        (TreeR.mul_left_cancel_of_ne (nonzero_norm x hx) b)

theorem eigen_constraint (q u : C) (z : Plane) (e : rotate q z = times u z) :
    ((channels z).1 ≠ Z → q = u) ∧ ((channels z).2 ≠ Z → bar q = u) := by
    have h := congrArg channels e
    rw [intertwines,channels_times] at h
    exact ⟨fun h1 => cancel_sample _ _ _ h1 (congrArg Prod.fst h),
        fun h2' => cancel_sample _ _ _ h2' (congrArg Prod.snd h)⟩

theorem no_mixed_common_eigen (q r u w : C) (z : Plane)
    (hd : (q,r) ≠ (bar q,bar r)) (hq : rotate q z = times u z)
    (hr : rotate r z = times w z) :
    ¬ ((channels z).1 ≠ Z ∧ (channels z).2 ≠ Z) := by
    rintro ⟨a,b⟩
    obtain ⟨eq₁,eq₂⟩ := eigen_constraint _ _ _ hq
    obtain ⟨er₁,er₂⟩ := eigen_constraint _ _ _ hr
    exact hd (Prod.ext ((eq₁ a).trans (eq₂ b).symm) ((er₁ a).trans (er₂ b).symm))

theorem no_real_common_eigen (q r u w x : C) (hx : x ≠ Z)
    (hd : (q,r) ≠ (bar q,bar r)) (hq : rotate q (x,Z) = times u (x,Z))
    (hr : rotate r (x,Z) = times w (x,Z)) : False := by
    apply no_mixed_common_eigen q r u w (x,Z) hd hq hr
    exact ⟨fun h => hx (real_no_pure x (Or.inl h)),fun h => hx (real_no_pure x (Or.inr h))⟩

end CNNA.LoopCharacters
