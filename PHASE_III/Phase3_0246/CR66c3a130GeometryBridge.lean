import Phase3_0246.CR66c3a130HSpinClock
import Phase3_0244.CL205HLorentzClock
import Phase3_0246.CR66c3a130DynamicsCore

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ResponseDynamics
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "C" => r175Coords
local notation "E" => r175Embed
local notation "S" => omegaHaarCompletion_scale
local notation "g" => r177LorentzSigns
local notation "e" => (Cliff.V4.mk (𝟙 : R175Scalar) 𝟘 𝟘 𝟘)

private theorem symmetric_linear (p : N) (T : R165Endo p) (ht : R165SelfAdjoint p T) :
    HLieLinear p T := by
    exact ⟨r176SelfAdjoint_add p T ht,r165SelfAdjoint_scale p T ht⟩

private theorem symmetric_scalar_rows (p : N) (F : R175Frame p) (T : R165Endo p)
    (ht : R165SelfAdjoint p T) (k : R175Scalar)
    (hs : ∀ x : R175Coordinates, T (E p F x) = S p k (E p F x)) (u : H p) :
    C p F (T u) = Cliff.smulV4 k (C p F u) := by
    have test (x : R175Coordinates) :
        r175Dot x (C p F (T u)) = k * r175Dot x (C p F u) := by
        rw [← r175Embed_dot,ht,hs,omegaHaarCompletion_pair_scale_right,r175Embed_dot]
    have h1 := test e
    have h2 := test ⟨𝟘,𝟙,𝟘,𝟘⟩
    have h3 := test ⟨𝟘,𝟘,𝟙,𝟘⟩
    have h4 := test ⟨𝟘,𝟘,𝟘,𝟙⟩
    simp only [r175Dot,one_mul,zero_mul,zero_add,add_zero] at h1 h2 h3 h4
    exact Cliff.v4_ext h1 h2 h3 h4

theorem symmetric_spin_iff_signed (p : N) (F : R175Frame p) (T : R165Endo p)
    (ht : R165SelfAdjoint p T) (L M : r175Biv) (hg : ∀ Y, r177Generated g L M Y) :
    PaperH.spinCommutes F T ↔ HLieCommutes p F T L ∧ HLieCommutes p F T M := by
    rw [PaperH.spin_commutes_iff F T ht,
        h_lie_commutant_iff p F T (symmetric_linear p T ht) L M hg]
    constructor
    · rintro ⟨k,h⟩
      have hs (x : R175Coordinates) : T (E p F x) = S p k (E p F x) :=
          h (r175ToHamilton x)
      exact ⟨k,hs,symmetric_scalar_rows p F T ht k hs⟩
    · rintro ⟨k,h,_⟩
      exact ⟨k,fun x => h (r175FromHamilton x)⟩

theorem stiffness_spin_iff_signed (p : N) (F : R175Frame p) (K : R165Endo p)
    (hk : OmegaHaarSkewOperator p K) (L M : r175Biv) (hg : ∀ Y, r177Generated g L M Y) :
    PaperH.spinCommutes F (stiffness p K) ↔
      HLieCommutes p F (stiffness p K) L ∧ HLieCommutes p F (stiffness p K) M :=
    symmetric_spin_iff_signed p F _ (stiffness_self p K hk) L M hg

theorem spin_frequency (p : N) (F : R175Frame p) (K : R165Endo p)
    (hk : OmegaHaarSkewOperator p K) (hc : PaperH.spinCommutes F (stiffness p K)) :
    ∃ k : R175Scalar, 𝟘 ≤ k ∧
      (∀ x : R175Coordinates, stiffness p K (E p F x) = S p k (E p F x)) ∧
      ∀ x y : R175Coordinates, B p (K (E p F x)) (K (E p F y)) = k * r175Dot x y := by
    obtain ⟨k,h⟩ := (PaperH.spin_commutes_iff F _ (stiffness_self p K hk)).mp hc
    have hs (x : R175Coordinates) : stiffness p K (E p F x) = S p k (E p F x) :=
        h (r175ToHamilton x)
    have pair (x y : R175Coordinates) :
        B p (K (E p F x)) (K (E p F y)) = k * r175Dot x y := by
        rw [← stiffness_pair p K hk,hs,omegaHaarCompletion_pair_scale_left,
            r175Embed_dot,r175Coords_embed,r175Dot_comm y x]
    have hn := omegaHaarCompletion_pair_nonneg p (K (E p F e))
    rw [pair e e] at hn
    simp only [r175Dot,zero_mul,add_zero,mul_one] at hn
    exact ⟨k,hn,hs,pair⟩

theorem signed_axis_lock (p : N) (F : R175Frame p) (K : R165Endo p)
    (hk : OmegaHaarSkewOperator p K) (L M : r175Biv) (hg : ∀ Y, r177Generated g L M Y)
    (hl : HLieCommutes p F (stiffness p K) L) (hm : HLieCommutes p F (stiffness p K) M)
    (hz : K (E p F e) = Z p) (x : R175Coordinates) : K (E p F x) = Z p := by
    have hc := (stiffness_spin_iff_signed p F K hk L M hg).mpr ⟨hl,hm⟩
    have h0 := (stiffness_zero_iff p K hk (E p F e)).mpr hz
    exact (stiffness_zero_iff p K hk (E p F x)).mp
        (PaperH.spin_zero_lock F _ (stiffness_self p K hk) hc h0 (r175ToHamilton x))

theorem active_generator_obstruction (p : N) (F : R175Frame p) (K : R165Endo p)
    (hk : OmegaHaarSkewOperator p K) (L M : r175Biv) (hg : ∀ Y, r177Generated g L M Y)
    (x : R175Coordinates) (hx : stiffness p K (E p F x) ≠ Z p) :
    ¬ (HLieCommutes p F K L ∧ HLieCommutes p F K M) := by
    rintro ⟨hl,hm⟩
    exact hx ((stiffness_zero_iff p K hk _).mpr
        ((h_lie_skew_commutant p F K hk L M hg hl hm).1 x))

def frameRotation (p : N) (F : R175Frame p) : R165Endo p :=
    r175BivAction p F (Cliff.addB r175E12 r175E34)

theorem frameRotation_skew (p : N) (F : R175Frame p) :
    OmegaHaarSkewOperator p (frameRotation p F) :=
    r175BivAction_skew p F _

theorem frameRotation_stiffness (p : N) (F : R175Frame p) (u : H p) :
    stiffness p (frameRotation p F) u = E p F (C p F u) := by
    unfold stiffness frameRotation r175BivAction
    rw [r175Coords_embed]
    apply omegaHaarCompletion_pair_ext p
    intro v
    rw [omegaHaarCompletion_pair_scale_right,r175Embed_dot,r175Embed_dot]
    simp only [r175Dot,Cliff.actG,Cliff.addB,r175E12,r175E34,neg_mul,neg_add,
        one_mul,zero_mul,neg_zero,zero_add,add_zero,neg_neg]

theorem frameRotation_lift (p : N) (F : R175Frame p) (u : H p) :
    frameRotation p F u = p3ea_leftH p F (p3ebHamiltonLift (true,false,true)) u := by
    unfold frameRotation r175BivAction p3ea_leftH p3ea_writeH p3ea_readH
    apply congrArg (E p F)
    simp only [Cliff.actG,Cliff.addB,r175E12,r175E34,r175FromHamilton,
        Quat.hmulS,p3ebHamiltonLift,r175ToHamilton,Zorn.dot3,Zorn.crs,
        mul_neg,neg_mul,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,neg_zero,neg_neg]

theorem frameRotation_square_lift (p : N) (F : R175Frame p) (u : H p) :
    frameRotation p F (frameRotation p F u) =
      p3ea_leftH p F (p3ebHamiltonLift ResponseSpinFixture.minusOne) u := by
    rw [frameRotation_lift,frameRotation_lift,p3ea_leftH_mul,← p3eb_hamilton_lift_mul]
    rfl

theorem unit_stiffness_step (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (u : H p) (hu : stiffness p K u = u) : midpoint p K 𝟙 u (K u) := by
    have hh : K (K u) = omegaHaarCompletion_neg p u := by
        apply omegaHaarCompletion_pair_ext p
        intro v
        rw [omegaHaarCompletion_pair_neg_right]
        conv => rhs; rw [← hu,stiffness,r177Scale_negOne,omegaHaarCompletion_pair_neg_right,neg_neg]
    unfold midpoint omegaHaarCompletion_difference
    rw [omegaHaarCompletion_scale_one,omegaHaarSkewOperator_add p K hk,hh,omegaHaarCompletion_add_comm]

theorem frameRotation_two_steps (p : N) (F : R175Frame p) (x : R175Coordinates) :
    let K := frameRotation p F
    let u := E p F x
    midpoint p K 𝟙 u (K u) ∧ midpoint p K 𝟙 (K u)
        (p3ea_leftH p F (p3ebHamiltonLift ResponseSpinFixture.minusOne) u) := by
    have hk := frameRotation_skew p F
    have hs := unit_stiffness_step p _ hk (E p F x)
        (by rw [frameRotation_stiffness,r175Coords_embed])
    refine ⟨hs,?_⟩
    rw [← frameRotation_square_lift]
    exact midpoint_velocity p _ hk _ _ _ hs

theorem marked_two_step_sign (p : N) (b : TreeN) (c : Child (r248Arity b)) (w : R248Word b) :
    let F := p3fFrame4 p b c w
    let K := frameRotation p F
    let u := p3ea_writeH p F p3ea_oneH
    midpoint p K 𝟙 u (K u) ∧ midpoint p K 𝟙 (K u) (K (K u)) ∧ K (K u) ≠ u := by
    let F := p3fFrame4 p b c w
    let K := frameRotation p F
    let u := p3ea_writeH p F p3ea_oneH
    have hs : midpoint p K 𝟙 u (K u) := (frameRotation_two_steps p F e).1
    refine ⟨hs,midpoint_velocity p _ (frameRotation_skew p F) _ _ _ hs,?_⟩
    change frameRotation p F (frameRotation p F u) ≠ u
    rw [frameRotation_square_lift]
    have h := p3ed_left_distinguishes_center p b c w
    change p3ea_leftH p F (p3ebHamiltonLift ResponseSpinFixture.minusOne) u ≠
        p3ea_leftH p F p3ea_oneH (p3ea_writeH p F p3ea_oneH) at h
    rw [p3ea_leftH_unit,p3ea_read_writeH] at h
    exact h

theorem frameRotation_separates (p : N) (F : R175Frame p)
    (L M : r175Biv) (hg : ∀ Y, r177Generated g L M Y) :
    let K := frameRotation p F
    PaperH.spinCommutes F (stiffness p K) ∧
      (HLieCommutes p F (stiffness p K) L ∧ HLieCommutes p F (stiffness p K) M) ∧
      ¬ (HLieCommutes p F K L ∧ HLieCommutes p F K M) := by
    have hk := frameRotation_skew p F
    have hs : PaperH.spinCommutes F (stiffness p (frameRotation p F)) := by
        apply (PaperH.spin_commutes_iff F _ (stiffness_self p _ hk)).mpr
        refine ⟨𝟙,?_⟩
        intro x
        rw [frameRotation_stiffness,omegaHaarCompletion_scale_one]
        unfold p3ea_writeH
        rw [r175Coords_embed]
    refine ⟨hs,(stiffness_spin_iff_signed p F _ hk L M hg).mp hs,
        active_generator_obstruction p F _ hk L M hg e ?_⟩
    rw [frameRotation_stiffness,r175Coords_embed]
    intro hz
    have he := congrArg (fun y => B p y (E p F e)) hz
    change B p (E p F e) (E p F e) = B p (Z p) (E p F e) at he
    rw [r175Embed_dot,r175Coords_embed,omegaHaarCompletion_pair_zero_left] at he
    simp only [r175Dot,one_mul,zero_mul,add_zero] at he
    exact r171Positive_ne_zero (𝟙 : R175Scalar)
        (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)) he

theorem marked_separation (p v : N) :
    ∃ F : R175Frame p, ∃ M : r175Biv,
      HLieMarked p v TreeN.zero TreeN.zero [TreeN.zero] [TreeN.zero,TreeN.one] [TreeN.zero] F M ∧
      (∀ Y, r177Generated g (r177SignBiv g r175E12) M Y) ∧
      let K := frameRotation p F
      PaperH.spinCommutes F (stiffness p K) ∧
        (HLieCommutes p F (stiffness p K) (r177SignBiv g r175E12) ∧
          HLieCommutes p F (stiffness p K) M) ∧
        ¬ (HLieCommutes p F K (r177SignBiv g r175E12) ∧ HLieCommutes p F K M) := by
    obtain ⟨F,M,hf,hg,_⟩ := h_lie_marked_example p v
    exact ⟨F,M,hf,hg,frameRotation_separates p F _ M hg⟩

theorem plane_stiffness (p : N) (A D : H p) (h : r170OrthonormalFrame p A D)
    (u : H p) : stiffness p (r175SimpleAction p A D) u = r174PlaneProjection p A D u := by
    unfold stiffness
    rw [r176Simple_square p A D h,r177Scale_negOne]
    apply omegaHaarCompletion_pair_ext p
    intro v
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem plane_stiffness_fixed (p : N) (A D : H p) (h : r170OrthonormalFrame p A D)
    (u : H p) (hu : r171FrameMember p A D u) :
    stiffness p (r175SimpleAction p A D) u = u := by
    obtain ⟨x,y,rfl⟩ := hu
    obtain ⟨hx,hy⟩ := r174Frame_coord p A D h x y
    rw [plane_stiffness p A D h]
    unfold r174PlaneProjection
    rw [hx,hy]

theorem marked_holonomy_oscillator (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ A D : H p, r170OrthonormalFrame p A D ∧
      (∀ u, r171FrameMember p A D u ↔ r173MarkingMember p v c M u) ∧
      let K := r175SimpleAction p A D
      OmegaHaarSkewOperator p K ∧
      (∀ u, stiffness p K u = r174PlaneProjection p A D u) ∧
      ∀ T : R165Endo p, r173Holonomy p v c M T →
        ∃ q : r173RotationCoord, r173RotationUnit q ∧
        ∀ u, r173MarkingMember p v c M u →
          T u = r176RotationPolynomial p K q u ∧ stiffness p K (T u) = T u := by
    obtain ⟨A,D,h,hmem,hrot⟩ := r176Marked_holonomy_rotation p v c M
    refine ⟨A,D,h,hmem,r175SimpleAction_skew p A D,plane_stiffness p A D h,?_⟩
    intro T ht
    obtain ⟨q,hq,hact⟩ := hrot T ht
    refine ⟨q,hq,?_⟩
    intro u hu
    obtain ⟨x,y,rfl⟩ := (hmem u).mpr hu
    rw [hact x y]
    constructor
    · rw [← r176AmbientRotation_polynomial p A D _ h,r174AmbientRotation_onFrame p A D h]
    · apply plane_stiffness_fixed p A D h
      unfold r173RotationAction
      exact ⟨_,_,rfl⟩

section
open PolyId Zorn

private theorem rotation_residual_poly (a b t x y s r : R175Scalar) :
    (((a*x + -(b*y))*s + (b*x + a*y)*r) + -(x*s + y*r)) +
        -(t * (((b*x + a*y) + y)*s + -((a*x + -(b*y)) + x)*r)) =
    ((a + -𝟙) + -(t*b))*(x*s + y*r) + (b + t*(a+𝟙))*(x*r + -(y*s)) := by
    exact polyCheck_sound (lookup [a,b,t,x,y,s,r])
        (show polyCheck
            ((((vv i0*vv i3 + -(vv i1*vv i4))*vv i5 + (vv i1*vv i3 + vv i0*vv i4)*vv i6) +
                -(vv i3*vv i5 + vv i4*vv i6)) +
                -(vv i2 * (((vv i1*vv i3 + vv i0*vv i4) + vv i4)*vv i5 +
                    -((vv i0*vv i3 + -(vv i1*vv i4)) + vv i3)*vv i6)))
            (((vv i0 + -PE.one) + -(vv i2*vv i1))*(vv i3*vv i5 + vv i4*vv i6) +
              (vv i1 + vv i2*(vv i0+PE.one))*(vv i3*vv i6 + -(vv i4*vv i5))) = true
         by decide +kernel)

end

private theorem plane_midpoint_test (p : N) (A D : H p) (h : r170OrthonormalFrame p A D)
    (q : r173RotationCoord) (t x y : R175Scalar) :
    let u := r169Frame p A D x y
    midpoint p (r175SimpleAction p A D) t u (r173RotationAction p A D q u) ↔
      ∀ v, ((q.1 + -𝟙) + -(t*q.2))*(x*B p v A + y*B p v D) +
        (q.2 + t*(q.1+𝟙))*(x*B p v D + -(y*B p v A)) = 𝟘 := by
    dsimp only
    rw [r173RotationAction_coordinates p A D q h]
    obtain ⟨hx,hy⟩ := r174Frame_coord p A D h x y
    obtain ⟨h1,h2⟩ := r174Frame_coord p A D h (q.1*x + -(q.2*y)) (q.2*x + q.1*y)
    have test (u z : H p) : u = z ↔ ∀ v, B p v u + -B p v z = 𝟘 := by
        constructor
        · rintro rfl v
          exact add_neg_cancel _
        · intro hh
          exact omegaHaarCompletion_pair_ext p _ _ (fun v => (LocalStar.sub_eq_zero_iff _ _).mp (hh v))
    unfold midpoint r175SimpleAction
    rw [test,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,h1,h2,hx,hy]
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        r169Frame_pair_right,rotation_residual_poly]

theorem plane_midpoint_iff (p : N) (A D : H p) (h : r170OrthonormalFrame p A D)
    (q : r173RotationCoord) (t : R175Scalar) :
    (∀ u, r171FrameMember p A D u →
      midpoint p (r175SimpleAction p A D) t u (r173RotationAction p A D q u)) ↔
      q.1 + -𝟙 = t*q.2 ∧ q.2 = -(t*(q.1+𝟙)) := by
    constructor
    · intro hm
      have hh := (plane_midpoint_test p A D h q t 𝟙 𝟘).mp
          (hm (r169Frame p A D 𝟙 𝟘) ⟨𝟙,𝟘,rfl⟩)
      have ha := hh A
      have hd := hh D
      have had := (omegaHaarCompletion_pair_comm p A D).trans h.2.2
      simp only [h.1,h.2.1,h.2.2,had,mul_zero,mul_one,
          add_zero,zero_add,neg_zero] at ha hd
      refine ⟨(LocalStar.sub_eq_zero_iff _ _).mp ha,?_⟩
      apply (LocalStar.sub_eq_zero_iff _ _).mp
      rw [neg_neg]
      exact hd
    · rintro ⟨ha,hb⟩ u ⟨x,y,rfl⟩
      apply (plane_midpoint_test p A D h q t x y).mpr
      intro v
      rw [ha,add_neg_cancel,hb,neg_add_cancel,zero_mul,zero_mul,zero_add]

theorem rotation_step_exists_iff (q : r173RotationCoord) (hq : r173RotationUnit q) :
    (∃ t : R175Scalar, q.1 + -𝟙 = t*q.2 ∧ q.2 = -(t*(q.1+𝟙))) ↔
      TreeR.RApart (q.1+𝟙) 𝟘 := by
    constructor
    · rintro ⟨t,ha,hb⟩
      have hh : t*(q.1+𝟙) = -q.2 := by rw [hb,neg_neg]
      have hi : (q.1+𝟙)*(𝟙+t*t) = omegaRealTwo := by
          rw [left_distrib,mul_one,mul_comm (q.1+𝟙) (t*t),mul_assoc,hh,
              mul_neg,← ha,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
          rfl
      exact TreeR.apart_of_mul_eq_one
          (y := (𝟙+t*t)*TreeR.ofQ (eps (K := QStar) TreeN.one))
          (by rw [← mul_assoc,hi,r165Two_half])
    · intro hd
      obtain ⟨z,hz⟩ := TreeR.exists_inv_of_apart hd
      change q.1*q.1 + q.2*q.2 = 𝟙 at hq
      have hd' : (q.1 + -𝟙)*(q.1+𝟙) = -(q.2*q.2) := by
          rw [right_distrib,left_distrib,mul_one,neg_mul,one_mul,neg_add,
               add_assoc,← add_assoc q.1 (-q.1),add_neg_cancel,zero_add,← hq,neg_add,
              ← add_assoc,add_neg_cancel,zero_add]
      refine ⟨-(q.2*z),?_,?_⟩
      · calc
          _ = ((q.1 + -𝟙)*(q.1+𝟙))*z := by rw [mul_assoc,hz,mul_one]
          _ = _ := by rw [hd',neg_mul,neg_mul,mul_assoc q.2 q.2 z,mul_comm q.2 (q.2*z)]
      · rw [neg_mul,neg_neg,mul_assoc,mul_comm z (q.1+𝟙),hz,mul_one]

theorem marked_holonomy_midpoint (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ A D : H p, r170OrthonormalFrame p A D ∧
      (∀ u, r171FrameMember p A D u ↔ r173MarkingMember p v c M u) ∧
      let K := r175SimpleAction p A D
      ∀ T : R165Endo p, r173Holonomy p v c M T →
        ∃ q : r173RotationCoord, r173RotationUnit q ∧
          (∀ u, r173MarkingMember p v c M u → T u = r173RotationAction p A D q u) ∧
          ((∃ t : R175Scalar, ∀ u, r173MarkingMember p v c M u → midpoint p K t u (T u)) ↔
            TreeR.RApart (q.1+𝟙) 𝟘) ∧
          ∀ t : R175Scalar, (∀ u, r173MarkingMember p v c M u → midpoint p K t u (T u)) ↔
            q.1 + -𝟙 = t*q.2 ∧ q.2 = -(t*(q.1+𝟙)) := by
    obtain ⟨A,D,h,hmem,hrot⟩ := r176Marked_holonomy_rotation p v c M
    refine ⟨A,D,h,hmem,?_⟩
    dsimp only
    intro T ht
    obtain ⟨q,hq,hact⟩ := hrot T ht
    have hh (u : H p) (hu : r173MarkingMember p v c M u) :
        T u = r173RotationAction p A D q u := by
        obtain ⟨x,y,rfl⟩ := (hmem u).mpr hu
        exact hact x y
    have step (t : R175Scalar) :
        (∀ u, r173MarkingMember p v c M u → midpoint p (r175SimpleAction p A D) t u (T u)) ↔
          q.1 + -𝟙 = t*q.2 ∧ q.2 = -(t*(q.1+𝟙)) := by
        rw [← plane_midpoint_iff p A D h q t]
        constructor
        · intro hm u hu
          have hu' := (hmem u).mp hu
          rw [← hh u hu']
          exact hm u hu'
        · intro hm u hu
          rw [hh u hu]
          exact hm u ((hmem u).mpr hu)
    refine ⟨q,hq,hh,?_,step⟩
    rw [← rotation_step_exists_iff q hq]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,(step t).mp ht⟩
    · rintro ⟨t,ht⟩
      exact ⟨t,(step t).mpr ht⟩

def markedBoost (p : N) (F : R175Frame p) : R165Endo p :=
    r177SignedAction p F g (r177SignBiv g r175E12)

theorem markedBoost_self (p : N) (F : R175Frame p) :
    R165SelfAdjoint p (markedBoost p F) := by
    intro x y
    rw [omegaHaarCompletion_pair_comm p _ y]
    unfold markedBoost r177SignedAction
    rw [r175Embed_dot,r175Embed_dot,r177Lorentz_signFirst]
    simp only [Cliff.actG,r175Dot,r177LorentzSigns,Cliff.negB,r175E12,neg_zero,
        mul_neg,neg_mul,one_mul,mul_one,neg_neg,zero_mul,add_zero]
    rw [mul_comm (C p F x).y2 (C p F y).y1,
        mul_comm (C p F x).y1 (C p F y).y2,add_comm]

theorem symmetric_skew_bracket (p : N) (D K : R165Endo p) (hd : R165SelfAdjoint p D)
    (hk : OmegaHaarSkewOperator p K) :
    R165SelfAdjoint p (omegaHaarOperatorBracket p D K) := by
    intro x y
    unfold omegaHaarOperatorBracket
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        hd (K x) y,hk x (D y),hk (D x) y,hd x (K y),neg_neg,add_comm]

theorem mixed_translation_zero (p : N) (D K P : R165Endo p) (hd : R165SelfAdjoint p D)
    (hk : OmegaHaarSkewOperator p K) (hp : OmegaHaarSkewOperator p P)
    (h : ∀ x, omegaHaarOperatorBracket p D K x = P x) (u : H p) :
    P u = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro v
    have hs := symmetric_skew_bracket p D K hd hk v u
    rw [h,h,hp] at hs
    rw [omegaHaarCompletion_pair_zero_right]
    exact r166Real_eq_neg_zero _ hs.symm

theorem marked_boost_translation_obstruction (p : N) (F : R175Frame p) (K P : R165Endo p)
    (hk : OmegaHaarSkewOperator p K) (hp : OmegaHaarSkewOperator p P)
    (h1 : ∀ x, omegaHaarOperatorBracket p (markedBoost p F) K x = P x)
    (h2 : ∀ x, omegaHaarOperatorBracket p (markedBoost p F) P x = K x) :
    (∀ x, K x = Z p) ∧ (∀ x, P x = Z p) :=
    ⟨mixed_translation_zero p _ P K (markedBoost_self p F) hp hk h2,
      mixed_translation_zero p _ K P (markedBoost_self p F) hk hp h1⟩

end LocalStar.Rootless.ResponseDynamics
