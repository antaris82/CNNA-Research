import Rootless_Global.G666HaarMarkedLorentzLieClassification
import Rootless_Global.G717HaarRegionalDynamics

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "K" => R175Scalar
local notation "V" => R175Coordinates
local notation "J" => r175Biv
local notation "H" => R174Vector
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_add
local notation "E" => r175Embed
local notation "C" => r175Coords
local notation "A" => r177SignedAction
local notation "g" => r177LorentzSigns
local notation "O" => (Cliff.V4.mk (𝟘 : R175Scalar) 𝟘 𝟘 𝟘)
local notation "e" => (Cliff.V4.mk (𝟙 : R175Scalar) 𝟘 𝟘 𝟘)
local notation "b" => (Cliff.V4.mk (𝟘 : R175Scalar) 𝟙 𝟘 𝟘)
local notation "c" => (Cliff.V4.mk (𝟘 : R175Scalar) 𝟘 𝟙 𝟘)
local notation "d" => (Cliff.V4.mk (𝟘 : R175Scalar) 𝟘 𝟘 𝟙)
local notation "W" => (Cliff.actG (𝟙 : R175Scalar) (-𝟙) (-𝟙) (-𝟙))

private theorem h_lie_zero_of_eq_neg (r : K) (h : r = -r) : r = 𝟘 := by
    have hh : omegaRealTwo * r = 𝟘 := by
        rw [omegaRealTwo_mul_eq_add,← add_neg_cancel r]
        exact congrArg (fun s => r + s) h
    rw [← omegaRealHalf_two_mul r,hh,mul_zero]

private theorem h_lie_neq_one : (𝟙 : K) ≠ 𝟘 :=
    r171Positive_ne_zero (𝟙 : K) (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one))

private theorem h_lie_skew_coords (p : N) (F : R175Frame p) (L : J)
    (h : OmegaHaarSkewOperator p (A p F g L)) (x y : V) :
    r175Dot (W L x) y = -r175Dot (W L y) x := by
    have hh := h (E p F x) (E p F y)
    rw [omegaHaarCompletion_pair_comm p _ (E p F y)] at hh
    simp only [r177SignedAction,r175Embed_dot,r175Coords_embed] at hh
    exact hh

theorem h_lie_energy_skew_iff (p : N) (F : R175Frame p) (L : J) :
    OmegaHaarSkewOperator p (A p F g L) ↔ L.b12 = 𝟘 ∧ L.b13 = 𝟘 ∧ L.b14 = 𝟘 := by
    constructor
    · intro h
      have h2 := h_lie_skew_coords p F L h e b
      have h3 := h_lie_skew_coords p F L h e c
      have h4 := h_lie_skew_coords p F L h e d
      simp only [r175Dot,Cliff.actG,mul_neg,mul_zero,mul_one,neg_zero,add_zero,zero_add,neg_neg] at h2 h3 h4
      exact ⟨h_lie_zero_of_eq_neg _ h2.symm,h_lie_zero_of_eq_neg _ h3.symm,h_lie_zero_of_eq_neg _ h4.symm⟩
    · rintro ⟨h2,h3,h4⟩
      have he : A p F g L = r175BivAction p F (Cliff.negB L) := by
          funext u
          apply congrArg (E p F)
          apply Cliff.v4_ext <;> simp only [Cliff.actG,r177LorentzSigns,Cliff.negB,h2,h3,h4,
              mul_neg,neg_mul,zero_mul,mul_one,neg_zero,neg_neg]
      rw [he]
      exact r175BivAction_skew _ _ _

theorem h_lie_time_fixed_iff (p : N) (F : R175Frame p) (L : J) :
    A p F g L (E p F e) = Z p ↔ OmegaHaarSkewOperator p (A p F g L) := by
    rw [h_lie_energy_skew_iff]
    have hz : E p F O = Z p := by
        apply omegaHaarCompletion_pair_ext p
        intro u
        rw [r175Embed_dot,omegaHaarCompletion_pair_zero_right]
        simp only [r175Dot,zero_mul,add_zero]
    unfold r177SignedAction
    rw [r175Coords_embed,← hz]
    constructor
    · intro h
      have he := r175Embed_injective p F _ _ h
      have h2 := congrArg Cliff.V4.y2 he
      have h3 := congrArg Cliff.V4.y3 he
      have h4 := congrArg Cliff.V4.y4 he
      simp only [Cliff.actG,r177LorentzSigns,mul_one,mul_zero,add_zero,neg_zero] at h2 h3 h4
      have hn (s : K) (h : -s = 𝟘) : s = 𝟘 := by rw [← neg_neg s,h,neg_zero]
      exact ⟨hn _ h2,hn _ h3,hn _ h4⟩
    · rintro ⟨h2,h3,h4⟩
      apply congrArg (E p F)
      apply Cliff.v4_ext <;> simp only [Cliff.actG,r177LorentzSigns,h2,h3,h4,
          zero_mul,mul_zero,add_zero,neg_zero]

private theorem h_lie_shuffle (u v w x y z : K) :
    u+v+(w+x)+(y+z) = u+w+y+(v+x+z) := by
    rw [add_add_add_comm u v w x,add_add_add_comm]

private theorem h_lie_embed_add (p : N) (F : R175Frame p) (x y : V) :
    E p F (Cliff.addV4 x y) = P p (E p F x) (E p F y) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_add_right,r175Embed_dot,r175Embed_dot,r175Embed_dot]
    simp only [r175Dot,Cliff.addV4,right_distrib]
    rw [add_add_add_comm (x.y1 * _) (y.y1 * _),add_add_add_comm (x.y3 * _) (y.y3 * _),
        add_add_add_comm]

private theorem h_lie_embed_scale (p : N) (F : R175Frame p) (k : K) (x : V) :
    E p F (Cliff.smulV4 k x) = S p k (E p F x) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_scale_right,r175Embed_dot,r175Embed_dot]
    simp only [r175Dot,Cliff.smulV4,left_distrib,mul_assoc]

private theorem h_lie_add (p : N) (F : R175Frame p) (L M : J) (u : H p) :
    A p F g (Cliff.addB L M) u = P p (A p F g L u) (A p F g M u) := by
    unfold r177SignedAction
    rw [← h_lie_embed_add]
    apply congrArg (E p F)
    apply Cliff.v4_ext <;> simp only [Cliff.actG,Cliff.addB,Cliff.addV4,right_distrib,neg_add] <;>
        exact h_lie_shuffle _ _ _ _ _ _

private theorem h_lie_scale (p : N) (F : R175Frame p) (k : K) (L : J) (u : H p) :
    A p F g (Cliff.smulB k L) u = S p k (A p F g L u) := by
    unfold r177SignedAction
    rw [← h_lie_embed_scale]
    apply congrArg (E p F)
    apply Cliff.v4_ext <;> simp only [Cliff.actG,Cliff.smulB,Cliff.smulV4,left_distrib,mul_assoc,mul_neg]

structure HLieLinear (p : N) (T : R165Endo p) : Prop where
    add : ∀ u v, T (P p u v) = P p (T u) (T v)
    scale : ∀ k u, T (S p k u) = S p k (T u)

def HLieCommutes (p : N) (F : R175Frame p) (T : R165Endo p) (L : J) : Prop :=
    ∀ u, T (A p F g L u) = A p F g L (T u)

private theorem h_lie_linear_difference (p : N) (T : R165Endo p) (ht : HLieLinear p T) (u v : H p) :
    T (D p u v) = D p (T u) (T v) := by
    unfold omegaHaarCompletion_difference
    rw [ht.add,← r177Scale_negOne,ht.scale,r177Scale_negOne]

theorem h_lie_commutes_generated (p : N) (F : R175Frame p) (T : R165Endo p) (ht : HLieLinear p T)
    (L M : J) (hg : ∀ Y, r177Generated g L M Y) (hl : HLieCommutes p F T L)
    (hm : HLieCommutes p F T M) : ∀ Y, HLieCommutes p F T Y := by
    intro Y
    apply hg Y (HLieCommutes p F T) _ hl hm
    constructor
    · intro X Y hx hy u
      rw [h_lie_add,h_lie_add,ht.add,hx u,hy u]
    · intro k X hx u
      rw [h_lie_scale,h_lie_scale,ht.scale,hx u]
    · intro X hx u
      have hh : Cliff.negB X = Cliff.smulB (-𝟙) X := by
          apply Cliff.biv_ext <;> simp only [Cliff.negB,Cliff.smulB,neg_mul,one_mul]
      rw [hh,h_lie_scale,h_lie_scale,ht.scale,hx u]
    · intro X Y hx hy u
      rw [r177SignedAction_bracket,r177SignedAction_bracket]
      unfold omegaHaarOperatorBracket
      rw [h_lie_linear_difference p T ht,hx _,hy u,hy _,hx u]

private theorem h_lie_axis_projector (p : N) (F : R175Frame p) (u : H p) :
    A p F g r175E12 (A p F g r175E12 (A p F g r175E13 (A p F g r175E13 u))) =
        S p (C p F u).y1 (E p F e) := by
    unfold r177SignedAction
    rw [r175Coords_embed,r175Coords_embed,r175Coords_embed,← h_lie_embed_scale]
    apply congrArg (E p F)
    apply Cliff.v4_ext <;> simp only [Cliff.actG,r175E12,r175E13,r177LorentzSigns,Cliff.smulV4,
        mul_neg,neg_mul,mul_one,one_mul,zero_mul,mul_zero,neg_zero,add_zero,zero_add,neg_neg]

private theorem h_lie_axis (p : N) (F : R175Frame p) (T : R165Endo p)
    (hc : ∀ Y, HLieCommutes p F T Y) :
    T (E p F e) = S p (C p F (T (E p F e))).y1 (E p F e) := by
    have hh := congrArg T (h_lie_axis_projector p F (E p F e))
    rw [hc _ _,hc _ _,hc _ _,hc _ _,h_lie_axis_projector,r175Coords_embed] at hh
    change _ = T (S p 𝟙 (E p F e)) at hh
    rw [omegaHaarCompletion_scale_one] at hh
    exact hh.symm

private def hLieSpatial (x : V) : J := ⟨-x.y2,-x.y3,𝟘,-x.y4,𝟘,𝟘⟩

private theorem h_lie_spatial (p : N) (F : R175Frame p) (k : K) (x : V) :
    P p (S p x.y1 (S p k (E p F e))) (A p F g (hLieSpatial x) (S p k (E p F e))) =
        S p k (E p F x) := by
    unfold r177SignedAction
    rw [← h_lie_embed_scale,r175Coords_embed,← h_lie_embed_scale,← h_lie_embed_add,← h_lie_embed_scale]
    apply congrArg (E p F)
    apply Cliff.v4_ext <;> simp only [Cliff.actG,hLieSpatial,Cliff.addV4,Cliff.smulV4,r177LorentzSigns,
        mul_one,neg_mul,mul_zero,zero_mul,neg_zero,neg_neg,add_zero,zero_add]
    all_goals exact mul_comm _ _

theorem h_lie_commutant_scalar (p : N) (F : R175Frame p) (T : R165Endo p)
    (ht : HLieLinear p T) (L M : J) (hg : ∀ Y, r177Generated g L M Y)
    (hl : HLieCommutes p F T L) (hm : HLieCommutes p F T M) :
    ∃ k : K, ∀ x : V, T (E p F x) = S p k (E p F x) := by
    have hc := h_lie_commutes_generated p F T ht L M hg hl hm
    have ha := h_lie_axis p F T hc
    let k := (C p F (T (E p F e))).y1
    refine ⟨k,fun x => ?_⟩
    have hx := h_lie_spatial p F 𝟙 x
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one] at hx
    rw [← congrArg T hx,ht.add,ht.scale,hc _ _,ha]
    exact h_lie_spatial p F k x

private theorem h_lie_vector_detect (x y : V)
    (h2 : W r175E12 x = W r175E12 y) (h4 : W r175E34 x = W r175E34 y) : x = y := by
    have hh2 := congrArg (W r175E12) h2
    have hh4 := congrArg (W r175E34) h4
    have h1 := congrArg Cliff.V4.y1 hh2
    have h2' := congrArg Cliff.V4.y2 hh2
    have h3 := congrArg Cliff.V4.y3 hh4
    have h4' := congrArg Cliff.V4.y4 hh4
    simp only [Cliff.actG,r175E12,r175E34,mul_neg,neg_mul,one_mul,mul_one,zero_mul,neg_zero,
        neg_neg,add_zero,zero_add] at h1 h2' h3 h4'
    apply Cliff.v4_ext
    · exact h1
    · exact h2'
    · exact neg_neg x.y3 ▸ neg_neg y.y3 ▸ congrArg Neg.neg h3
    · exact neg_neg x.y4 ▸ neg_neg y.y4 ▸ congrArg Neg.neg h4'

private theorem h_lie_vector_scale (Y : J) (k : K) (x : V) :
    W Y (Cliff.smulV4 k x) = Cliff.smulV4 k (W Y x) := by
    apply Cliff.v4_ext <;> simp only [Cliff.actG,Cliff.smulV4,left_distrib,mul_neg,
        mul_left_comm _ k]

theorem h_lie_commutant_iff (p : N) (F : R175Frame p) (T : R165Endo p)
    (ht : HLieLinear p T) (L M : J) (hg : ∀ Y, r177Generated g L M Y) :
    HLieCommutes p F T L ∧ HLieCommutes p F T M ↔
    ∃ k : K, (∀ x : V, T (E p F x) = S p k (E p F x)) ∧
        ∀ u, C p F (T u) = Cliff.smulV4 k (C p F u) := by
    constructor
    · rintro ⟨hl,hm⟩
      obtain ⟨k,hk⟩ := h_lie_commutant_scalar p F T ht L M hg hl hm
      refine ⟨k,hk,?_⟩
      intro u
      have hh (Y : J) : W Y (C p F (T u)) = W Y (Cliff.smulV4 k (C p F u)) := by
          apply r175Embed_injective p F
          rw [h_lie_vector_scale,h_lie_embed_scale,← hk]
          exact (h_lie_commutes_generated p F T ht L M hg hl hm Y u).symm
      exact h_lie_vector_detect _ _ (hh r175E12) (hh r175E34)
    · rintro ⟨k,hk,hc⟩
      have hh (Y : J) : HLieCommutes p F T Y := by
          intro u
          change T (E p F (W Y (C p F u))) = E p F (W Y (C p F (T u)))
          rw [hc,h_lie_vector_scale,h_lie_embed_scale,hk]
      exact ⟨hh L,hh M⟩

private theorem h_lie_axis_unit (p : N) (F : R175Frame p) : B p (E p F e) (E p F e) = 𝟙 := by
    rw [r175Embed_dot,r175Coords_embed]
    simp only [r175Dot,one_mul,zero_mul,add_zero]

theorem h_lie_skew_commutant (p : N) (F : R175Frame p) (T : R165Endo p)
    (ht : OmegaHaarSkewOperator p T) (L M : J) (hg : ∀ Y, r177Generated g L M Y)
    (hl : HLieCommutes p F T L) (hm : HLieCommutes p F T M) :
    (∀ x : V, T (E p F x) = Z p) ∧ (∀ u, C p F (T u) = O) := by
    have ht' : HLieLinear p T := ⟨omegaHaarSkewOperator_add p T ht,
        fun k u => omegaHaarSkewOperator_scale p T ht u k⟩
    obtain ⟨k,hk,hc⟩ := (h_lie_commutant_iff p F T ht' L M hg).mp ⟨hl,hm⟩
    have hh := ht (E p F e) (E p F e)
    rw [hk,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        h_lie_axis_unit,mul_one] at hh
    have hz := h_lie_zero_of_eq_neg _ hh
    constructor
    · intro x
      rw [hk,hz,omegaHaarCompletion_scale_zero]
    · intro u
      rw [hc,hz]
      apply Cliff.v4_ext <;> simp only [Cliff.smulV4,zero_mul]

def hLieHistory (p : N) (w : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) : R165Endo p :=
    r181ResponseEval p (r186HistoryExpr w)

theorem h_lie_history_commutant (p : N) (F : R175Frame p) (L M : J)
    (hg : ∀ Y, r177Generated g L M Y) (w : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (hl : HLieCommutes p F (hLieHistory p w) L) (hm : HLieCommutes p F (hLieHistory p w) M) :
    ∃ k : K, k * k = 𝟙 ∧ (∀ x : V, hLieHistory p w (E p F x) = S p k (E p F x)) ∧
        (∀ x : V, hLieHistory p w (hLieHistory p w (E p F x)) = E p F x) ∧
        ∀ u, C p F (hLieHistory p w u) = Cliff.smulV4 k (C p F u) := by
    have ht : HLieLinear p (hLieHistory p w) :=
        ⟨r181ResponseEval_add p _,r181ResponseEval_scale p _⟩
    obtain ⟨k,hk,hc⟩ := (h_lie_commutant_iff p F _ ht L M hg).mp ⟨hl,hm⟩
    have hh : B p (hLieHistory p w (E p F e)) (hLieHistory p w (E p F e)) =
        B p (E p F e) (E p F e) := r186History_pair p w _ _
    rw [hk,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        h_lie_axis_unit,mul_one] at hh
    refine ⟨k,hh,hk,?_,hc⟩
    intro x
    rw [hk,ht.scale,hk,omegaHaarCompletion_scale_mul,hh,omegaHaarCompletion_scale_one]

private theorem h_lie_embed_zero (p : N) (F : R175Frame p) : E p F O = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [r175Embed_dot,omegaHaarCompletion_pair_zero_right]
    simp only [r175Dot,zero_mul,add_zero]

private theorem h_lie_zero_coords (p : N) (F : R175Frame p) (L : J) (u : H p)
    (hu : C p F u = O) : A p F g L u = Z p := by
    unfold r177SignedAction
    rw [hu,← h_lie_embed_zero p F]
    apply congrArg (E p F)
    apply Cliff.v4_ext <;> simp only [Cliff.actG,mul_zero,neg_zero,add_zero]

theorem h_lie_joint_kernel (p : N) (F : R175Frame p) (L M : J) (hg : ∀ Y, r177Generated g L M Y)
    (u : H p) : A p F g L u = Z p ∧ A p F g M u = Z p ↔ C p F u = O := by
    constructor
    · rintro ⟨hl,hm⟩
      have hh (Y : J) : A p F g Y u = Z p := by
          apply hg Y (fun X => A p F g X u = Z p) _ hl hm
          constructor
          · intro X Y hx hy
            rw [h_lie_add,hx,hy,omegaHaarCompletion_add_zero]
          · intro k X hx
            rw [h_lie_scale,hx,omegaHaarCompletion_scale_zeroVector]
          · intro X hx
            have he : Cliff.negB X = Cliff.smulB (-𝟙) X := by
                apply Cliff.biv_ext <;> simp only [Cliff.negB,Cliff.smulB,neg_mul,one_mul]
            rw [he,h_lie_scale,hx,omegaHaarCompletion_scale_zeroVector]
          · intro X Y hx hy
            have hz : C p F (Z p) = O := by
                rw [← h_lie_embed_zero p F,r175Coords_embed]
            rw [r177SignedAction_bracket]
            unfold omegaHaarOperatorBracket
            rw [hx,hy,h_lie_zero_coords p F _ _ hz,h_lie_zero_coords p F _ _ hz]
            exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
      have he (Y : J) : W Y (C p F u) = W Y O := by
          apply r175Embed_injective p F
          have hz := h_lie_zero_coords p F Y (E p F O) (r175Coords_embed p F O)
          unfold r177SignedAction at hz
          rw [r175Coords_embed] at hz
          exact (hh Y).trans hz.symm
      exact h_lie_vector_detect _ _ (he _) (he _)
    · intro h
      exact ⟨h_lie_zero_coords _ _ _ _ h,h_lie_zero_coords _ _ _ _ h⟩

theorem h_lie_marked_boost (p : N) (F : R175Frame p) :
    ¬ OmegaHaarSkewOperator p (A p F g (r177SignBiv g r175E12)) := by
    intro h
    have hh := ((h_lie_energy_skew_iff _ _ _).mp h).1
    rw [r177Lorentz_signFirst] at hh
    change -(𝟙 : K) = 𝟘 at hh
    apply h_lie_neq_one
    rw [← neg_neg (𝟙 : K),hh,neg_zero]

def HLieMarked (p v : N) (i j : TreeN) (cs ds es : List TreeN) (F : R175Frame p) (M : J) : Prop :=
    let w := omegaStep TreeN.zero v i
    let twist := r165ProjectorReflection p (r164MarkedShellProjector p v cs)
    let u := r165ShellMode p v i cs
    let y := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,i))
    let z := r165ShellMode p w j ds
    let X := r168Residual p u y (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w j) es
        (r163EdgeUnit p (w,j))) z (𝟙 + -r164MarkedShellReciprocal es)
    ∃ r s t : K,
        (∀ a, A p F g (r177SignBiv g r175E12) a = twist (r175SimpleAction p (S p r y) (S p s X) a)) ∧
        (∀ a, A p F g M a = twist (r175SimpleAction p (S p r z) (omegaHaarCompletion_neg p (S p t Y)) a))

theorem h_lie_marked_realization (p v : N) (i j : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL i cs) (hm : InL j ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es)) (hmore : TreeN.PathLT TreeN.one (countL ds)) :
    ∃ F : R175Frame p, ∃ M : J, HLieMarked p v i j cs ds es F M ∧
        (∀ Y, r177Generated g (r177SignBiv g r175E12) M Y) ∧
        ¬ OmegaHaarSkewOperator p (A p F g (r177SignBiv g r175E12)) := by
    obtain ⟨r,s,t,F,j',k,l,n,u,v',hL,hM,hg⟩ := r177MarkedLeftLorentz_classification p v i j cs ds es
        hc hd he hv hm hb hmid hlast hmore
    exact ⟨F,_,⟨r,s,t,hL,hM⟩,hg,h_lie_marked_boost p F⟩

theorem h_lie_marked_example (p v : N) :
    ∃ F : R175Frame p, ∃ M : J,
        HLieMarked p v TreeN.zero TreeN.zero [TreeN.zero] [TreeN.zero,TreeN.one] [TreeN.zero] F M ∧
        (∀ Y, r177Generated g (r177SignBiv g r175E12) M Y) ∧
        ¬ OmegaHaarSkewOperator p (A p F g (r177SignBiv g r175E12)) := by
    have h : NodupL [TreeN.zero] := ⟨(fun h => nomatch h),trivial⟩
    have hh : NodupL [TreeN.zero,TreeN.one] := by
        refine ⟨?_,⟨(fun h => nomatch h),trivial⟩⟩
        rintro (he|he)
        · exact nomatch he
        · exact nomatch he
    exact h_lie_marked_realization p v _ _ _ _ _ h hh h (Or.inl rfl) (Or.inl rfl)
        (TreeN.zero_lt_succ _) (TreeN.zero_lt_succ _) (TreeN.zero_lt_succ _)
        (TreeN.lt_succ_self _)

end LocalStar.Rootless
