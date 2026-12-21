import Phase3_0253.CR5901637bMemoryLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.MemoryGeometry CNNA.MemoryLaw
open CNNA.WeightedPair CNNA.PaperFNativeSampling CNNA.EndpointTransport

namespace CNNA.BankPath

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "E" => r173RotationOne
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "U" => cl104U p c.g.first c.k
local notation "W" => spare p c
local notation "M" => ray p c b t
local notation "a" => cl104A b
local notation "q" => cl104Beta b

def readBank (u : V p) : C := (B p U u, B p W u)

theorem read_first : readBank p c (M false) = E := by
    exact Prod.ext (cl104_gUU p c.g.first c.k) (spare_bank p c)

theorem read_second : readBank p c (M true) = DirectionWalk.rotor b t false true := by
    rw [DirectionWalk.increment]
    simp only [readBank,ray,ite_true,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,spare_bank,bank_spare,spare_unit,cl104_gUU,
        mul_one,mul_zero,add_zero,zero_add]

theorem sine_ne (ht : (𝟙+a*a)*t = 𝟙) : t*(q*q) ≠ 𝟘 := by
    have hn : t ≠ 𝟘 := by
        intro he
        rw [he,mul_zero] at ht
        exact r171Positive_ne_zero _ zero_lt_one ht.symm
    exact TreeR.mul_ne_zero' hn (TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b))

theorem second_read_ne (ht : (𝟙+a*a)*t = 𝟙) : B p W (M true) ≠ 𝟘 := by
    change (readBank p c (M true)).2 ≠ 𝟘
    rw [read_second,DirectionWalk.increment]
    exact sine_ne b t ht

theorem independent (ht : (𝟙+a*a)*t = 𝟙) (l k : K)
    (he : r169Frame p (M false) (M true) l k = omegaHaarCompletion_zero p) :
    l = 𝟘 ∧ k = 𝟘 := by
    have hw := congrArg (B p W) he
    have hu := congrArg (B p U) he
    rw [r169Frame_pair_right,show B p W (M false) = 𝟘 from spare_bank p c,
        mul_zero,zero_add,omegaHaarCompletion_pair_zero_right,mul_comm] at hw
    have hz := TreeR.eq_zero_of_mul_eq_zero_of_ne (second_read_ne p c b t ht) hw
    rw [r169Frame_pair_right,show B p U (M false) = 𝟙 from cl104_gUU p c.g.first c.k,
        hz,zero_mul,add_zero,mul_one,omegaHaarCompletion_pair_zero_right] at hu
    exact ⟨hu,hz⟩

theorem exchange_fixed (u x y : C) (hx : P u x = y) (hy : P u y = x)
    (hn : cadd x y ≠ czero) : x = y := by
    have hs : P u (cadd x y) = P E (cadd x y) := by
        rw [cmul_add,hx,hy,left_unit]
        exact Prod.ext (add_comm _ _) (add_comm _ _)
    have he := LoopCharacters.cancel_sample u E _ hn hs
    rw [he,left_unit] at hx
    exact hx

theorem no_same_turn (ht : (𝟙+a*a)*t = 𝟙) (u : C) :
    ¬ ∀ d : Bool, P u (readBank p c (M d)) = readBank p c (M (!d)) := by
    intro h
    have hx : B p W (M false) = 𝟘 := spare_bank p c
    have hn := second_read_ne p c b t ht
    have he := exchange_fixed u (readBank p c (M false)) (readBank p c (M true))
        (h false) (h true) (by
            intro hz
            have hh : B p W (M false) + B p W (M true) = 𝟘 := congrArg Prod.snd hz
            rw [hx,zero_add] at hh
            exact hn hh)
    exact hn ((congrArg Prod.snd he.symm).trans hx)

theorem frame_exchange (L R : V p) (hF : r170OrthonormalFrame p L R)
    (u : C) (x y : C) (hx : r169Frame p L R (P u x).1 (P u x).2 = r169Frame p L R y.1 y.2)
    (hy : r169Frame p L R (P u y).1 (P u y).2 = r169Frame p L R x.1 x.2)
    (A : V p) (hA : B p A (r169Frame p L R x.1 x.2) = 𝟘)
    (hB : B p A (r169Frame p L R y.1 y.2) ≠ 𝟘) : False := by
    have hn : (𝟙 : K) ≠ 𝟘 := r171Positive_ne_zero _ zero_lt_one
    have hi (z w : C) (he : r169Frame p L R z.1 z.2 = r169Frame p L R w.1 w.2) : z = w := by
        obtain ⟨e,f⟩ := r169Frame_injective p L R 𝟙 𝟙 hn hn hF.1 hF.2.1 hF.2.2 _ _ _ _ he
        exact Prod.ext e f
    have hs : cadd x y ≠ czero := by
        intro he
        have h1 : x.1 + y.1 = 𝟘 := congrArg Prod.fst he
        have h2 : x.2 + y.2 = 𝟘 := congrArg Prod.snd he
        apply hB
        rw [r169Frame_pair_right] at hA ⊢
        rw [← zero_add (y.1 * _ + _),← hA,add_add_add_comm,← right_distrib,← right_distrib,
            h1,h2,zero_mul,zero_mul,add_zero,hA]
    have hd := exchange_fixed u x y (hi _ _ hx) (hi _ _ hy) hs
    rw [hd] at hA
    exact hB hA

theorem power_holonomy (v : N) (k : TreeN) (m : r173Marking k)
    (H : R165Endo p) (hH : r173Holonomy p v k m H) (n : TreeN) :
    r173Holonomy p v k m (I H n) := by
    induction n with
    | nil => exact r173Holonomy_id p v k m
    | cons hd n ih =>
      cases hd
      exact r173Holonomy_comp p v k m _ H ih hH

theorem no_loop_power (ht : (𝟙+a*a)*t = 𝟙) (v : N) (k : TreeN) (m : r173Marking k)
    (H : R165Endo p) (hH : r173Holonomy p v k m H) (n : TreeN)
    (hm : r173MarkingMember p v k m (M false)) :
    ¬ ∀ d : Bool, I H n (M d) = M (!d) := by
    intro he
    have h₀ : I H n (M false) = M true := he false
    have h₁ : I H n (M true) = M false := he true
    have hp := power_holonomy p v k m H hH n
    have hm' := r173Holonomy_member p v k m _ hp _ hm
    rw [h₀] at hm'
    obtain ⟨L,R,hF,hmem,hall⟩ := r176Marked_holonomy_rotation p v k m
    obtain ⟨u,_,hrot⟩ := hall _ hp
    obtain ⟨x,y,hx⟩ := (hmem _).mpr hm
    obtain ⟨j,l,hy⟩ := (hmem _).mpr hm'
    have hA : B p W (M false) = 𝟘 := spare_bank p c
    have hB := second_read_ne p c b t ht
    rw [hx,hy,hrot,r173RotationAction_coordinates p L R u hF] at h₀ h₁
    rw [hx] at hA
    rw [hy] at hB
    exact frame_exchange p L R hF u (x,y) (j,l) h₀ h₁ W hA hB

theorem chart_unit (ht : (𝟙+a*a)*t = 𝟙) (d : Bool) :
    r173RotationUnit (readBank p c (M d)) := by
    cases d
    · rw [read_first]
      simp only [r173RotationUnit,r173RotationNorm,r173RotationOne,one_mul,zero_mul,add_zero]
    · rw [read_second]
      exact DirectionWalk.is_turn b t ht false true

theorem normalized_closed (ht : (𝟙+a*a)*t = 𝟙)
    (d : TreeN → Bool) (step : TreeN → C)
    (h : ∀ i, P (step i) (readBank p c (M (d i))) = readBank p c (M (d (s i))))
    (n : TreeN) (he : d n = d o) : walk step n = E := by
    have hu : r173RotationNorm (readBank p c (M (d o))) = 𝟙 := chart_unit p c b t ht _
    apply (closed_iff step (fun i => readBank p c (M (d i))) h _ n).mp
    · rw [he]
    · rw [hu]
      exact zero_lt_one

theorem loop_contrast (ht : (𝟙+a*a)*t = 𝟙) (v : N) (k : TreeN) (m : r173Marking k) :
    ∃ (L R : V p) (H G : R165Endo p) (u w : C),
    r170OrthonormalFrame p L R ∧
    (∀ z, r171FrameMember p L R z ↔ r173MarkingMember p v k m z) ∧
    r173Holonomy p v k m H ∧ r173Holonomy p v k m G ∧
    LoopCharacters.Implements p L R H u ∧ LoopCharacters.Implements p L R G w ∧
    (u,w) ≠ (r173RotationInv u,r173RotationInv w) ∧
    ∀ (d : TreeN → Bool) (step : TreeN → C),
    (∀ i, P (step i) (readBank p c (M (d i))) = readBank p c (M (d (s i)))) →
    ∀ n : TreeN, d n = d o → walk step n ≠ u ∧ walk step n ≠ w := by
    obtain ⟨L,R,H,G,u,w,hF,hm,hH,hG,_,_,hU,hW,hu,hw,_,hd⟩ :=
        LoopCharacters.distinguished_characters p v k m
    refine ⟨L,R,H,G,u,w,hF,hm,hH,hG,hU,hW,hd,?_⟩
    intro d step h n he
    rw [normalized_closed p c b t ht d step h n he]
    exact ⟨Ne.symm hu,Ne.symm hw⟩

theorem fresh (ht : (𝟙+a*a)*t = 𝟙) (weak d : Bool) :
    atOut p c (drive p c b t weak (M d)) o = shape b d := by
    rw [on_ray p c b t ht]
    have hx := ray_blank p c b t (FeedbackLaw.follow weak d) o
    have h₁ := congrArg Prod.fst hx
    have h₂ := congrArg Prod.snd hx
    unfold atOut at h₁ h₂
    dsimp only at h₁ h₂
    simp only [atOut,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        h₁,h₂,mul_zero,zero_add]
    exact read_write p c o (shape b d)

theorem fresh_intertwine (ht : (𝟙+a*a)*t = 𝟙) (weak d : Bool) :
    atOut p c (drive p c b t weak (M d)) o = P (shape b false) (readBank p c (M d)) := by
    rw [fresh p c b t ht]
    cases d
    · rw [read_first,r173Rotation_mul_one]
    · rw [read_second,DirectionWalk.shape_direction,DirectionWalk.shape_direction,
          r173Rotation_mul_assoc,r173Rotation_mul_comm (DirectionWalk.direction b false),
          DirectionWalk.acts b t ht]

theorem no_oriented_output_swap (ht : (𝟙+a*a)*t = 𝟙) (weak : Bool) (u : C) :
    ¬ ∀ d : Bool, P u (atOut p c (drive p c b t weak (M d)) o) =
        atOut p c (drive p c b t weak (M (!d))) o := by
    intro h
    apply no_same_turn p c b t ht u
    intro d
    have hh := h d
    rw [fresh_intertwine p c b t ht,fresh_intertwine p c b t ht,
        r173Rotation_mul_comm (shape b false),← r173Rotation_mul_assoc,
        r173Rotation_mul_comm (shape b false)] at hh
    have hn : shape b false ≠ czero := fun e => cl104_beta_ne_zero b (congrArg Prod.fst e)
    exact LoopCharacters.cancel_sample _ _ _ hn hh

theorem fresh_distinct (ht : (𝟙+a*a)*t = 𝟙) (weak : Bool) :
    atOut p c (drive p c b t weak (M false)) o ≠
    atOut p c (drive p c b t weak (M true)) o := by
    intro he
    rw [fresh p c b t ht,fresh p c b t ht] at he
    exact IntrinsicOrder.unequal_components b q (cl104_beta_ne_zero b) (congrArg Prod.fst he)

def transition (i j : Bool) :=
    P (readBank p c (M j)) (r173RotationInv (readBank p c (M i)))

theorem transition_law (ht : (𝟙+a*a)*t = 𝟙) (i j : Bool) :
    P (transition p c b t i j) (readBank p c (M i)) = readBank p c (M j) := by
    rw [transition,r173Rotation_mul_assoc,r173Rotation_mul_comm (r173RotationInv _),
        r173Rotation_mul_inv _ (chart_unit p c b t ht i),r173Rotation_mul_one]

theorem even_cycle (ht : (𝟙+a*a)*t = 𝟙) (weak first : Bool) (n : TreeN) :
    let d := FeedbackLaw.orders weak first
    walk (fun i => transition p c b t (d i) (d (s i))) (n+n) = E := by
    intro d
    exact normalized_closed p c b t ht d _ (fun i => transition_law p c b t ht _ _)
        (n+n) (even_bit weak first n)

end CNNA.BankPath
