import Rootless_Global.G663HaarSignedFrameReflection
import TreeAnalysis.SupremumScope

open CSR CRing TreeR
namespace LocalStar.Rootless.ResponseCone

local notation "R" => R175Scalar

private def upper (a b : TOField.CSeq QStar) : R :=
    ((SupData.singleton a).union (SupData.singleton b)).sup

private theorem upper_lub (a b : TOField.CSeq QStar) :
    IsLUB (fun x => x = mkR a ∨ x = mkR b) (upper a b) :=
    ((SupData.singleton a).union (SupData.singleton b)).isLUB

private theorem upper_congr (a b c d : TOField.CSeq QStar)
    (h : mkR a = mkR c) (k : mkR b = mkR d) : upper a b = upper c d := by
    have hu := upper_lub a b
    rw [h, k] at hu
    exact lub_unique hu (upper_lub c d)

def later : R → R → R :=
    Quot.lift (fun a => Quot.lift (upper a)
      (fun b d h => upper_congr a b a d rfl (mkR_sound h)))
      (fun a c h => funext (fun y => by
        induction y using ind_mkR with
        | h b => exact upper_congr a b c b (mkR_sound h) rfl))

theorem later_lub (a b : R) : IsLUB (fun x => x = a ∨ x = b) (later a b) := by
    obtain ⟨s,rfl⟩ := exists_rep a
    obtain ⟨t,rfl⟩ := exists_rep b
    exact upper_lub s t

theorem later_le (a b z : R) : later a b ≤ z ↔ a ≤ z ∧ b ≤ z := by
    have h := later_lub a b
    constructor
    · intro hz
      exact ⟨le_trans (h.1 _ (Or.inl rfl)) hz, le_trans (h.1 _ (Or.inr rfl)) hz⟩
    · rintro ⟨ha,hb⟩
      apply h.2
      rintro x (rfl|rfl)
      · exact ha
      · exact hb

abbrev NullPair := R × R

def reaches (a b : NullPair) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

def joint (a b : NullPair) : NullPair :=
    (later a.1 b.1, later a.2 b.2)

theorem reaches_refl (a : NullPair) : reaches a a := ⟨le_refl _, le_refl _⟩

theorem reaches_trans {a b c : NullPair} (h : reaches a b) (g : reaches b c) :
    reaches a c := ⟨le_trans h.1 g.1, le_trans h.2 g.2⟩

theorem reaches_antisymm {a b : NullPair} (h : reaches a b) (g : reaches b a) :
    a = b := Prod.ext (le_antisymm h.1 g.1) (le_antisymm h.2 g.2)

theorem joint_iff (a b z : NullPair) :
    reaches (joint a b) z ↔ reaches a z ∧ reaches b z := by
    unfold reaches joint
    dsimp only
    rw [later_le, later_le]
    constructor
    · rintro ⟨⟨u,v⟩,x,y⟩
      exact ⟨⟨u,x⟩,v,y⟩
    · rintro ⟨⟨u,x⟩,v,y⟩
      exact ⟨⟨u,v⟩,x,y⟩

theorem joint_above (a b : NullPair) :
    reaches a (joint a b) ∧ reaches b (joint a b) :=
    (joint_iff a b _).mp (reaches_refl _)

theorem joint_unique (a b j : NullPair)
    (h : ∀ z, reaches j z ↔ reaches a z ∧ reaches b z) : j = joint a b :=
    reaches_antisymm ((h _).mpr (joint_above a b))
        ((joint_iff a b j).mpr ((h j).mp (reaches_refl j)))

theorem crossed_joint (a b : NullPair) (h : a.1 ≤ b.1) (k : b.2 ≤ a.2) :
    joint a b = (b.1, a.2) := by
    symm
    apply joint_unique
    intro z
    constructor
    · intro g
      exact ⟨⟨le_trans h g.1, g.2⟩,g.1,le_trans k g.2⟩
    · rintro ⟨g,f⟩
      exact ⟨f.1, g.2⟩

structure Boost where
    u : R
    v : R
    up : 𝟘 < u
    vp : 𝟘 < v
    unit : u * v = 𝟙

def boost (k : Boost) (a : NullPair) : NullPair := (k.u*a.1, k.v*a.2)

def reverse (k : Boost) : Boost :=
    ⟨k.v, k.u, k.vp, k.up, (mul_comm _ _).trans k.unit⟩

theorem boost_cancel (k : Boost) (x : NullPair) : boost (reverse k) (boost k x) = x := by
    apply Prod.ext
    · change k.v * (k.u*x.1) = _
      rw [← mul_assoc, mul_comm k.v, k.unit, one_mul]
    · change k.u * (k.v*x.2) = _
      rw [← mul_assoc, k.unit, one_mul]

theorem boost_mono (k : Boost) {a b : NullPair} (h : reaches a b) :
    reaches (boost k a) (boost k b) :=
    ⟨mul_le_mul_of_nonneg_left (le_of_lt k.up) h.1,
     mul_le_mul_of_nonneg_left (le_of_lt k.vp) h.2⟩

theorem boost_iff (k : Boost) (a b : NullPair) :
    reaches (boost k a) (boost k b) ↔ reaches a b := by
    refine ⟨?_, boost_mono k⟩
    intro h
    have h' := boost_mono (reverse k) h
    rwa [boost_cancel, boost_cancel] at h'

theorem joint_boost (k : Boost) (a b : NullPair) :
    boost k (joint a b) = joint (boost k a) (boost k b) := by
    apply joint_unique
    intro z
    have he : boost k (boost (reverse k) z) = z := boost_cancel (reverse k) z
    rw [← he, boost_iff, boost_iff, boost_iff, joint_iff]

def interval (a b : NullPair) : R := (b.1 + -a.1)*(b.2 + -a.2)

theorem boost_interval (k : Boost) (a b : NullPair) :
    interval (boost k a) (boost k b) = interval a b := by
    unfold interval boost
    dsimp only
    rw [← mul_neg, ← mul_neg, ← left_distrib, ← left_distrib,
        mul_mul_mul_comm, k.unit, one_mul]

def window (s e x : NullPair) : Prop := reaches s x ∧ reaches x e

theorem possible_start {a b c d : NullPair} (ha : reaches a b) (hc : reaches c d)
    (z : NullPair) :
    (∃ x y, window a b x ∧ window c d y ∧ reaches x z ∧ reaches y z) ↔
      reaches (joint a c) z := by
    rw [joint_iff]
    constructor
    · rintro ⟨x,y,hx,hy,h,k⟩
      exact ⟨reaches_trans hx.1 h, reaches_trans hy.1 k⟩
    · rintro ⟨h,k⟩
      exact ⟨a,c,⟨reaches_refl _,ha⟩,⟨reaches_refl _,hc⟩,h,k⟩

theorem complete_end {a b c d : NullPair} (ha : reaches a b) (hc : reaches c d)
    (z : NullPair) :
    (∀ x y, window a b x → window c d y → reaches x z ∧ reaches y z) ↔
      reaches (joint b d) z := by
    rw [joint_iff]
    constructor
    · intro h
      exact h b d ⟨ha,reaches_refl _⟩ ⟨hc,reaches_refl _⟩
    · rintro ⟨h,k⟩ x y hx hy
      exact ⟨reaches_trans hx.2 h, reaches_trans hy.2 k⟩

theorem windows_separated {a b c d : NullPair} (ha : reaches a b) (hc : reaches c d)
    (h : a.1 ≤ c.1) (h' : c.2 ≤ a.2) (hd : c.1 < d.1) :
    ∃ z, (∃ x y, window a b x ∧ window c d y ∧ reaches x z ∧ reaches y z) ∧
      ¬ (∀ x y, window a b x → window c d y → reaches x z ∧ reaches y z) := by
    refine ⟨joint a c,(possible_start ha hc _).mpr (reaches_refl _),?_⟩
    intro hf
    have he := ((joint_iff b d _).mp ((complete_end ha hc _).mp hf)).2.1
    rw [crossed_joint a c h h'] at he
    exact not_lt_of_le he hd

abbrev Event := NullPair × NullPair

def transverse (a b : Event) : R :=
    let y := b.2.1 + -a.2.1
    let z := b.2.2 + -a.2.2
    y*y + z*z

def future (a b : Event) : Prop :=
    reaches a.1 b.1 ∧ transverse a b ≤ interval a.1 b.1

def axial (k : Boost) (a : Event) : Event := (boost k a.1, a.2)

theorem future_boost (k : Boost) (a b : Event) :
    future (axial k a) (axial k b) ↔ future a b := by
    change (reaches (boost k a.1) (boost k b.1) ∧
        transverse a b ≤ interval (boost k a.1) (boost k b.1)) ↔ _
    rw [boost_iff,boost_interval]
    rfl

theorem plane_future (a b s : NullPair) :
    future (a,s) (b,s) ↔ reaches a b := by
    refine ⟨fun h => h.1,?_⟩
    intro h
    refine ⟨h,?_⟩
    simp only [transverse,add_neg_cancel,mul_zero,add_zero]
    exact (nonneg_iff _).2 (rnonneg_mul h.1 h.2)

local notation "halfR" => TreeR.ofQ (TOField.eps (K := QStar) TreeN.one)

def coords (a : Event) : R175Coordinates :=
    ⟨halfR*(a.1.1 + a.1.2), halfR*(a.1.1 + -a.1.2), a.2.1, a.2.2⟩

theorem recover_u (a : Event) : (coords a).y1 + (coords a).y2 = a.1.1 := by
    unfold coords
    dsimp only
    rw [← left_distrib, add_add_add_comm, add_neg_cancel, add_zero, left_distrib,
        ← right_distrib, r165Half_add, one_mul]

theorem recover_v (a : Event) : (coords a).y1 + -(coords a).y2 = a.1.2 := by
    unfold coords
    dsimp only
    rw [← mul_neg, ← left_distrib, neg_add, neg_neg, add_add_add_comm, add_neg_cancel,
        zero_add, left_distrib, ← right_distrib, r165Half_add, one_mul]

theorem coords_injective {a b : Event} (h : coords a = coords b) : a = b := by
    apply Prod.ext
    · apply Prod.ext
      · rw [← recover_u a, ← recover_u b, h]
      · rw [← recover_v a, ← recover_v b, h]
    · exact Prod.ext (congrArg (fun x : R175Coordinates => x.y3) h)
          (congrArg (fun x : R175Coordinates => x.y4) h)

private theorem diff_product (t x : R) :
    (t+x)*(t + -x) = t*t + -(x*x) := by
    rw [right_distrib, left_distrib, left_distrib, mul_neg, mul_neg, mul_comm x t,
        add_assoc, ← add_assoc (-(t*x)), neg_add_cancel, zero_add]

theorem coord_interval (a b : Event) :
    let t := (coords b).y1 + -(coords a).y1
    let x := (coords b).y2 + -(coords a).y2
    t*t + -(x*x) = interval a.1 b.1 := by
    dsimp only
    rw [← diff_product,add_add_add_comm,← neg_add, recover_u, recover_u,
        neg_add, add_add_add_comm ((coords b).y1) (- (coords a).y1) (-(coords b).y2),
        ← neg_add, recover_v, recover_v]
    rfl

theorem frame_interval (p : OmegaNode TreeN.zero) (F : R175Frame p) (P : R165Endo p)
    (hp : R165SelfAdjoint p P) (ha : P F.a = F.a)
    (hb : P F.b = omegaHaarCompletion_zero p) (hc : P F.c = omegaHaarCompletion_zero p)
    (hd : P F.d = omegaHaarCompletion_zero p) (a b : Event) :
    let X := omegaHaarCompletion_difference p (r175Embed p F (coords b)) (r175Embed p F (coords a))
    r176TwistedPair p (r165ProjectorReflection p P) X X =
      interval a.1 b.1 + -(transverse a b) := by
    dsimp only
    unfold r176TwistedPair
    rw [r175Embed_difference,r177Lorentz_frame_diagonal p F P hp ha hb hc hd,
        r175Embed_dot, r175Coords_embed]
    simp only [r175Dot, r177SignVector, r177LorentzSigns, Cliff.addV4, Cliff.negV4,
        neg_mul, one_mul]
    rw [coord_interval a b, ← neg_add]
    rfl

theorem frame_future (p : OmegaNode TreeN.zero) (F : R175Frame p) (P : R165Endo p)
    (hp : R165SelfAdjoint p P) (ha : P F.a = F.a)
    (hb : P F.b = omegaHaarCompletion_zero p) (hc : P F.c = omegaHaarCompletion_zero p)
    (hd : P F.d = omegaHaarCompletion_zero p) (a b : Event) :
    let X := omegaHaarCompletion_difference p (r175Embed p F (coords b)) (r175Embed p F (coords a))
    future a b ↔ reaches a.1 b.1 ∧ 𝟘 ≤ r176TwistedPair p (r165ProjectorReflection p P) X X := by
    dsimp only
    rw [frame_interval p F P hp ha hb hc hd a b]
    exact and_congr_right (fun _ => ⟨(nonneg_iff _).2,(nonneg_iff _).1⟩)

private theorem y_bound (u v : R) : u*u ≤ u*u + v*v := by
    have h := add_le_add_left (u*u) (omegaReal_square_nonneg v)
    rwa [add_zero] at h

private theorem null_rigidity {a b : Event}
    (h : future a b) (hu : a.1.1 = b.1.1) : a.2.1 = b.2.1 := by
    have hs := le_trans (y_bound _ _) h.2
    rw [interval,hu,add_neg_cancel,zero_mul] at hs
    exact ((sub_eq_zero_iff _ _).mp
      ((omegaReal_square_eq_zero_iff _).mp (le_antisymm hs (omegaReal_square_nonneg _)))).symm

local notation "twoR" => (𝟙 + 𝟙 : R)
local notation "threeR" => (𝟙 + twoR)
local notation "fourR" => (𝟙 + threeR)

private theorem two_sq : twoR * twoR = fourR := by
    rw [right_distrib,one_mul,add_assoc]

private theorem three_pos : 𝟘 < threeR :=
    r177Positive_add _ _ zero_lt_one (r177Positive_add _ _ zero_lt_one zero_lt_one)

private theorem four_gt : (𝟙 : R) < fourR := by
    have h := add_lt_add_right 𝟙 three_pos
    rwa [zero_add,add_comm threeR] at h

private theorem three_le : threeR ≤ fourR := by
    have h := add_lt_add_right threeR (zero_lt_one (K := QStar))
    rw [zero_add] at h
    exact le_of_lt h

def leftHit : Event := ((𝟘,threeR),(𝟘,𝟘))
def rightHit : Event := ((threeR,𝟘),(𝟘,𝟘))
def meeting : Event := ((threeR,threeR),(𝟘,𝟘))
def offsetMeeting : Event := ((fourR,fourR),(twoR,𝟘))

theorem axial_meeting :
    future leftHit meeting ∧ future rightHit meeting := by
    exact ⟨(plane_future _ _ _).mpr ⟨le_of_lt three_pos,le_refl _⟩,
        (plane_future _ _ _).mpr ⟨le_refl _,le_of_lt three_pos⟩⟩

theorem offset_meeting :
    future leftHit offsetMeeting ∧ future rightHit offsetMeeting := by
    have h : 𝟘 ≤ fourR := le_of_lt (lt_trans zero_lt_one four_gt)
    have hd : fourR + -threeR = 𝟙 := by rw [add_assoc,add_neg_cancel,add_zero]
    refine ⟨⟨⟨h,three_le⟩,?_⟩,⟨⟨three_le,h⟩,?_⟩⟩ <;>
      simp only [transverse, interval, leftHit, rightHit, offsetMeeting,
        neg_zero,add_zero,zero_mul,hd,one_mul,mul_one,two_sq] <;> exact le_refl _

theorem no_least_common_future :
    ¬ ∃ m : Event, future leftHit m ∧ future rightHit m ∧
        ∀ z, future leftHit z → future rightHit z → future m z := by
    rintro ⟨m,hl,hr,hle⟩
    have h := hle meeting axial_meeting.1 axial_meeting.2
    have hu : m.1.1 = threeR := le_antisymm h.1.1 hr.1.1
    have hv : m.1.2 = threeR := le_antisymm h.1.2 hl.1.2
    have hy : m.2.1 = 𝟘 := (null_rigidity hr hu.symm).symm
    have hb := le_trans (y_bound _ _) (hle offsetMeeting offset_meeting.1 offset_meeting.2).2
    have hd : fourR + -threeR = 𝟙 := by rw [add_assoc,add_neg_cancel,add_zero]
    simp only [interval, offsetMeeting, hu, hv, hy, hd, neg_zero, add_zero, one_mul, two_sq] at hb
    exact not_lt_of_le hb four_gt

def axisProjector (p : OmegaNode TreeN.zero) (F : R175Frame p) (x : R174Vector p) : R174Vector p :=
    omegaHaarCompletion_scale p (omegaHaarCompletion_pair p x F.a) F.a

theorem axis_self (p : OmegaNode TreeN.zero) (F : R175Frame p) :
    R165SelfAdjoint p (axisProjector p F) := by
    intro x y
    unfold axisProjector
    rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p F.a y, mul_comm]

theorem axis_future (p : OmegaNode TreeN.zero) (F : R175Frame p) (a b : Event) :
    let X := omegaHaarCompletion_difference p (r175Embed p F (coords b)) (r175Embed p F (coords a))
    future a b ↔ reaches a.1 b.1 ∧
        𝟘 ≤ r176TwistedPair p (r165ProjectorReflection p (axisProjector p F)) X X := by
    apply frame_future p F _ (axis_self p F)
    · unfold axisProjector
      rw [F.ab.1,omegaHaarCompletion_scale_one]
    · unfold axisProjector
      rw [F.ab.2.2,omegaHaarCompletion_scale_zero]
    · unfold axisProjector
      rw [omegaHaarCompletion_pair_comm p F.c F.a,F.ac,omegaHaarCompletion_scale_zero]
    · unfold axisProjector
      rw [omegaHaarCompletion_pair_comm p F.d F.a,F.ad,omegaHaarCompletion_scale_zero]

private theorem half_pos : (𝟘 : R) < halfR := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.eps_pos _)

theorem lab_minimum (m : Event) (hl : future leftHit m) (hr : future rightHit m) :
    (coords meeting).y1 ≤ (coords m).y1 :=
    mul_le_mul_of_nonneg_left (le_of_lt half_pos) (add_le_add hr.1.1 hl.1.2)

private theorem eq_of_sum {u v s : R} (h : s ≤ u) (k : s ≤ v)
    (e : halfR*(u+v) = halfR*(s+s)) : u = s ∧ v = s := by
    have e' : u + v = s + s := mul_left_cancel_of_ne
      (fun hh => lt_irrefl _ (hh ▸ half_pos)) e
    have g := add_le_add_left u k
    rw [e'] at g
    have f := add_le_add_right (-s) g
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at f
    have hu := le_antisymm f h
    rw [hu] at e'
    exact ⟨hu,CRing.add_left_cancel e'⟩

theorem lab_minimum_unique (m : Event) (hl : future leftHit m) (hr : future rightHit m)
    (e : (coords m).y1 = (coords meeting).y1) : m = meeting := by
    have h := eq_of_sum hr.1.1 hl.1.2 e
    have hy : m.2.1 = 𝟘 := (null_rigidity hr h.1.symm).symm
    have hz := hr.2
    change (m.2.1 + -𝟘)*(m.2.1 + -𝟘) + (m.2.2 + -𝟘)*(m.2.2 + -𝟘) ≤
        (m.1.1 + -threeR)*(m.1.2 + -𝟘) at hz
    simp only [hy,h.1,rightHit,neg_zero,add_zero,add_neg_cancel,zero_mul,zero_add] at hz
    exact Prod.ext (Prod.ext h.1 h.2) (Prod.ext hy
        ((omegaReal_square_eq_zero_iff _).mp (le_antisymm hz (omegaReal_square_nonneg _))))

def swapAxes (a : Event) : Event :=
    let x := coords a
    ((x.y1 + x.y3,x.y1 + -x.y3),(x.y2,x.y4))

private theorem half_sum (u v : R) : halfR*((u+v)+(u + -v)) = u := by
    rw [add_add_add_comm, add_neg_cancel,add_zero,left_distrib,← right_distrib,
        r165Half_add,one_mul]

private theorem half_diff (u v : R) : halfR*((u+v)+ -(u + -v)) = v := by
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,left_distrib,
        ← right_distrib,r165Half_add,one_mul]

theorem swap_coords (a : Event) :
    coords (swapAxes a) = ⟨(coords a).y1,(coords a).y3,(coords a).y2,(coords a).y4⟩ := by
    apply Cliff.v4_ext
    · exact half_sum _ _
    · exact half_diff _ _
    · rfl
    · rfl

def square (a b : Event) : R := interval a.1 b.1 + -transverse a b

theorem swap_square (a b : Event) : square (swapAxes a) (swapAxes b) = square a b := by
    unfold square
    rw [← coord_interval (swapAxes a) (swapAxes b), ← coord_interval a b, swap_coords,swap_coords]
    change _ + -(( (coords b).y2 + -(coords a).y2)*((coords b).y2 + -(coords a).y2) +
        ((coords b).y4 + -(coords a).y4)*((coords b).y4 + -(coords a).y4)) = _ +
        -(((coords b).y3 + -(coords a).y3)*((coords b).y3 + -(coords a).y3) +
        ((coords b).y4 + -(coords a).y4)*((coords b).y4 + -(coords a).y4))
    dsimp only
    rw [neg_add,neg_add,add_assoc,add_assoc,add_left_comm (-(_ * _))]

private theorem coord_le {a b c d : R} (h : a+b ≤ c+d) (g : 𝟘 ≤ (c + -a)*(d + -b)) :
    a ≤ c := by
    apply le_of_not_lt
    intro he
    have hg : b < d := by
      have hh := lt_of_le_of_lt h (add_lt_add_right d he)
      have hh' := add_lt_add_right (-a) hh
      rwa [add_right_comm,add_neg_cancel,zero_add,add_right_comm,add_neg_cancel,zero_add] at hh'
    have h₁ : 𝟘 < d + -b := (pos_iff _).2 hg
    have h₂ : c + -a < 𝟘 := by
      have hh := add_lt_add_right (-a) he
      rwa [add_neg_cancel] at hh
    have hp := mul_lt_mul_of_pos_left h₁ h₂
    rw [mul_zero,mul_comm] at hp
    exact not_lt_of_le g hp

theorem future_iff (a b : Event) :
    future a b ↔ (coords a).y1 ≤ (coords b).y1 ∧ 𝟘 ≤ square a b := by
    constructor
    · rintro ⟨h,g⟩
      exact ⟨mul_le_mul_of_nonneg_left (le_of_lt half_pos) (add_le_add h.1 h.2),
        (nonneg_iff _).2 g⟩
    · rintro ⟨h,g⟩
      have ht : a.1.1 + a.1.2 ≤ b.1.1 + b.1.2 := by
        apply le_of_not_lt
        intro he
        exact not_lt_of_le h (mul_lt_mul_of_pos_left half_pos he)
      have hi : transverse a b ≤ interval a.1 b.1 := (nonneg_iff _).1 g
      have hp := le_trans (le_trans (omegaReal_square_nonneg _) (y_bound _ _)) hi
      refine ⟨⟨coord_le ht hp,?_⟩,hi⟩
      rw [add_comm, add_comm b.1.1] at ht
      unfold interval at hp
      rw [mul_comm] at hp
      exact coord_le ht hp

theorem swap_future (a b : Event) : future (swapAxes a) (swapAxes b) ↔ future a b := by
    rw [future_iff,swap_coords,swap_coords,swap_square,future_iff a b]

def tilt : Boost :=
    ⟨halfR,twoR,half_pos,r177Positive_add _ _ zero_lt_one zero_lt_one,r165Half_two⟩

def secondLab (a : Event) : Event := axial tilt (swapAxes a)

theorem secondLab_future (a b : Event) : future (secondLab a) (secondLab b) ↔ future a b := by
    unfold secondLab
    rw [future_boost,swap_future]

private theorem repeated (x : R) : halfR*(x+x) = x := by
    rw [left_distrib,← right_distrib,r165Half_add,one_mul]

theorem reversed_minimum :
    (coords (secondLab offsetMeeting)).y1 < (coords (secondLab meeting)).y1 := by
    apply mul_lt_mul_of_pos_left half_pos
    change halfR*(halfR*(fourR+fourR)+twoR) + twoR*(halfR*(fourR+fourR) + -twoR) <
        halfR*(halfR*(threeR+threeR)+𝟘) + twoR*(halfR*(threeR+threeR) + -𝟘)
    have h₁ : fourR + twoR = threeR + threeR := by
      rw [add_assoc 𝟙 threeR twoR,add_comm threeR twoR,← add_assoc]
    have h₂ : fourR + -twoR = twoR := by
      rw [← add_assoc 𝟙 𝟙 twoR,add_assoc,add_neg_cancel,add_zero]
    rw [repeated, repeated, h₁, repeated, h₂, two_sq, add_zero,neg_zero,add_zero,
        right_distrib,one_mul,add_comm threeR fourR,← h₁]
    have h₃ : (𝟙 : R) < halfR*threeR := by
      have hh := add_lt_add_right 𝟙 half_pos
      rw [zero_add] at hh
      rw [left_distrib,mul_one,repeated]
      exact hh
    rw [← add_assoc fourR 𝟙 twoR,add_comm fourR 𝟙,add_assoc]
    exact add_lt_add_right _ h₃

theorem no_common_clock_minimum :
    ¬ ∃ m : Event, future leftHit m ∧ future rightHit m ∧
        ∀ z, future leftHit z → future rightHit z →
          (coords m).y1 ≤ (coords z).y1 ∧
          (coords (secondLab m)).y1 ≤ (coords (secondLab z)).y1 := by
    rintro ⟨m,hl,hr,h⟩
    have hu := lab_minimum_unique m hl hr
        (le_antisymm (h meeting axial_meeting.1 axial_meeting.2).1 (lab_minimum m hl hr))
    have hg := (h offsetMeeting offset_meeting.1 offset_meeting.2).2
    rw [hu] at hg
    exact not_lt_of_le hg reversed_minimum

end LocalStar.Rootless.ResponseCone
