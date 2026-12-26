import Phase3_0264.ClockCharge
import Phase3_0246.CR66c3a130ArmCausality
import Phase3_0137.ZornQuaternion

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ClockGeometry
open Energy PaperG.Dynamics ClockCharge ResponseDynamics

local notation "o" => TreeN.zero
local notation "i" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "L" => ffLateralLimit
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => r181AlgebraRep
local notation "Q" => Quat.H4 R175Scalar

variable (p : N) (g : FFLateralSite)

theorem frame_energy (f : R175Frame p) (x : Q) :
    E p (p3ea_writeH p f x) = Quat.normH x := by
    rw [← omegaHaarCompletion_pair_self,p3ea_hpair,p3ea_read_writeH]
    unfold p3ea_dotH Quat.normH Zorn.dot3
    rw [add_assoc,add_assoc]

theorem zorn_on_arm (x y : Q) :
    let w := p3ea_writeH p (hArmFrame p g)
    Zorn.normG (Zorn.p3epEmbed x) = E p (w x) ∧
    Zorn.normG (Zorn.p3epDouble x y) = E p (w x) + -E p (w y) := by
    dsimp only
    rw [frame_energy,frame_energy,Zorn.p3ep_embed_norm,Zorn.p3ep_double_norm]
    exact ⟨rfl,rfl⟩

theorem frame_first (f : R175Frame p) :
    p3ea_writeH p f p3ea_oneH = f.a := by
    simp only [p3ea_writeH,p3ea_oneH,r175FromHamilton,r175Embed,r169Frame,
        omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero]

theorem frame_second (f : R175Frame p) :
    p3ea_writeH p f ⟨𝟘,𝟙,𝟘,𝟘⟩ = f.b := by
    simp only [p3ea_writeH,r175FromHamilton,r175Embed,r169Frame,
        omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]

theorem split_cancellation :
    let w := p3ea_writeH p (hArmFrame p g) p3ea_oneH
    E p w = 𝟙 ∧ Zorn.normG (Zorn.p3epDouble p3ea_oneH p3ea_oneH) = 𝟘 := by
    dsimp only
    rw [frame_first,← omegaHaarCompletion_pair_self,(hArmFrame p g).ab.1,
        Zorn.p3ep_double_norm,add_neg_cancel]
    exact ⟨rfl,rfl⟩

theorem first_two (k : TreeN) (hk : TreeN.PathLT i k) :
    R p (clockCut p g k) (X p g o) = Z p ∧
    R p (clockCut p g k) (X p g i) = X p g i := by
    have hz : ffO6LadderCount o = 𝟘 := ofQ_zero
    have hi : ffO6LadderCount i = 𝟙 := by
        change ofQ ((𝟙 : QStar) + 𝟘) = _
        rw [add_zero,ofQ_one]
    rw [(clockCut_mode p g k o).2 (TreeN.lt_of_le_of_lt (TreeN.zero_le i) hk),
        (clockCut_mode p g k i).2 hk,hz,hi,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_one]
    exact ⟨rfl,rfl⟩

theorem rotation_breaks_level_symmetry (k : TreeN) (hk : TreeN.PathLT i k) :
    ¬ PaperH.spinCommutes (hArmFrame p g) (R p (clockCut p g k)) ∧
    ¬ HLieCommutes p (hArmFrame p g) (R p (clockCut p g k))
        (r177SignBiv r177LorentzSigns r175E12) := by
    refine ⟨?_,h_arm_cut_boost_obstruction p g k hk⟩
    intro hs
    have ha : R165SelfAdjoint p (R p (clockCut p g k)) := by
        intro u v
        rw [r181AlgebraStar_adjoint,clockCut_star]
    have hz : R p (clockCut p g k) (p3ea_writeH p (hArmFrame p g) p3ea_oneH) = Z p := by
        rw [frame_first]
        exact (first_two p g k hk).1
    have hd := PaperH.spin_zero_lock (hArmFrame p g) _ ha hs hz ⟨𝟘,𝟙,𝟘,𝟘⟩
    rw [frame_second] at hd
    change R p (clockCut p g k) (X p g i) = Z p at hd
    rw [(first_two p g k hk).2] at hd
    have hu := ff_o6_lateral_unit p g i
    rw [hd,omegaHaarCompletion_pair_zero_left] at hu
    exact TreeR.zero_ne_one hu

def turn : R165Endo p := r175SimpleAction p (X p g i) (X p g o)

local notation "K" => turn p g

theorem turn_skew : OmegaHaarSkewOperator p K := r175SimpleAction_skew _ _ _

theorem turn_binary (hg : g.arity = o) : K = armTurn p g hg :=
    (arm_turn_eq p g hg).symm

theorem turn_from_cut (k : TreeN) (hk : TreeN.PathLT i k) :
    R p (clockBracket p g k (hArmBoost p g)) = K := by
    funext x
    let a := clockCut p g k
    have hu : B p (X p g o) (R p a x) = 𝟘 := by
        have h := r181AlgebraStar_adjoint p a (X p g o) x
        rw [show r181AlgebraStar p a = a from clockCut_star p g k,
            (first_two p g k hk).1,omegaHaarCompletion_pair_zero_left] at h
        exact h.symm
    have hv : B p (X p g i) (R p a x) = B p (X p g i) x := by
        have h := r181AlgebraStar_adjoint p a (X p g i) x
        rw [show r181AlgebraStar p a = a from clockCut_star p g k,
            (first_two p g k hk).2] at h
        exact h.symm
    rw [clockBracket,r181AlgebraAdd_rep,r181AlgebraScale_rep,r181AlgebraMul_rep,
        r181AlgebraMul_rep,hArmBoost,r181AlgebraAdd_rep,r181AlgebraAdd_rep,
        h_arm_dyad_read,h_arm_dyad_read,h_arm_dyad_read,h_arm_dyad_read,
        r181AlgebraRep_add,r181AlgebraRep_scale,r181AlgebraRep_scale,
        (first_two p g k hk).1,(first_two p g k hk).2,hu,hv,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_scale_mul,neg_mul,one_mul,turn,r175SimpleAction,r169Frame,
        omegaHaarCompletion_pair_comm p x (X p g o),
        omegaHaarCompletion_pair_comm p x (X p g i)]

theorem turn_first : K (X p g o) = X p g i := by
    rw [turn,r175SimpleAction,r169Frame,(arm_frame p g).2.1,(arm_frame p g).2.2,
        neg_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
        omegaHaarCompletion_add_zero]

theorem turn_contact : midpoint p K 𝟙 (X p g o) (X p g i) := by
    have hu : stiffness p K (X p g o) = X p g o := by
        apply plane_stiffness_fixed p _ _ (arm_frame p g)
        refine ⟨𝟘,𝟙,?_⟩
        rw [r169Frame,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
            omegaHaarCompletion_zero_add]
    have h := unit_stiffness_step p K (turn_skew p g) _ hu
    rw [turn_first] at h
    exact h

def graphEnergy (x : H p) : F := hamiltonian p K x (K x)

theorem arm_exchange (k : TreeN) (hk : TreeN.PathLT i k) :
    let x := X p g o
    let y := X p g i
    midpoint p K 𝟙 x y ∧
    E p y = E p x ∧ graphEnergy p g y = graphEnergy p g x ∧
    signedSquare p (hArmFrame p g) x = 𝟙 ∧ signedSquare p (hArmFrame p g) y = -𝟙 ∧
    levelSum p g k x = 𝟘 ∧ levelSum p g k y = 𝟙 := by
    have hh := midpoint_energy p K (turn_skew p g) 𝟙 _ _ (turn_contact p g)
    refine ⟨turn_contact p g,hh.1,hh.2,signed_first p (hArmFrame p g),
        signed_second p (hArmFrame p g),?_,?_⟩
    · rw [levelSum,(first_two p g k hk).1,omegaHaarCompletion_pair_zero_right]
    · rw [levelSum,(first_two p g k hk).2,ff_o6_lateral_unit]

theorem graph_first : graphEnergy p g (X p g o) = 𝟙 := by
    rw [graphEnergy,(energy_graph p K _).1,
        turn_first,
        ← omegaHaarCompletion_pair_self,ff_o6_lateral_unit]

theorem graph_deep (j : TreeN) (hj : TreeN.PathLT i j) :
    graphEnergy p g (X p g j) = 𝟘 := by
    have hz : B p (X p g j) (X p g o) = 𝟘 :=
        (ff_buffer_arm_gram p g.node g.arity g.out).2 j o
            (TreeN.ne_of_lt (TreeN.lt_of_le_of_lt (TreeN.zero_le i) hj)).symm
    have hi : B p (X p g j) (X p g i) = 𝟘 :=
        (ff_buffer_arm_gram p g.node g.arity g.out).2 j i (TreeN.ne_of_lt hj).symm
    rw [graphEnergy,(energy_graph p K _).1,turn,r175SimpleAction,r169Frame,
        hz,hi,neg_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]

theorem outlet_charge (j : TreeN) : reserve p g (X p g j) = 𝟙 := by
    have hx : P p (ffComplexCut g) (X p g j) = X p g j :=
        ff_buffer_read_same p g.node g.arity g.out j
    rw [reserve,hx,← omegaHaarCompletion_pair_self,ff_o6_lateral_unit]

theorem inlet_charge : reserve p g (Y p g o) = 𝟘 := by
    have hx : P p (ffComplexCut g) (Y p g o) = Z p :=
        ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate o
    rw [reserve,hx,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]

def account (k : TreeN) (a b c : F) (x : H p) : F :=
    a * levelSum p g k x + b * graphEnergy p g x + c * reserve p g x

theorem invariant_iff (k : TreeN) (hk : TreeN.PathLT i k) (a b c : F) :
    (∀ x, account p g k a b c (L p g true x) = account p g k a b c x) ↔
        a = 𝟘 ∧ b = 𝟘 ∧ c = 𝟘 := by
    constructor
    · intro h
      obtain ⟨_,_,he,_,_,hz,hi⟩ := arm_exchange p g k hk
      have ha := h (X p g i)
      rw [show L p g true (X p g i) = X p g o from (ff_lateral_limit_arrows p g o).2.2.2.2.1,account,account,hz,hi,he,
          outlet_charge,outlet_charge,mul_zero,mul_one a] at ha
      have za : a = 𝟘 := (CRing.add_right_cancel (CRing.add_right_cancel ha)).symm
      have hb := h (X p g (s i))
      rw [(ff_lateral_limit_arrows p g i).2.2.2.2.1,account,account,za,zero_mul,zero_mul,
          zero_add,zero_add,he,graph_first,graph_deep p g _ (TreeN.lt_succ_self i),
          outlet_charge,outlet_charge,mul_one,mul_zero] at hb
      have zb : b = 𝟘 := CRing.add_right_cancel hb
      have hc := h (X p g o)
      rw [(ff_lateral_limit_arrows p g o).2.2.2.1,account,account,za,zb,
          zero_mul,zero_mul,zero_mul,zero_mul,zero_add,zero_add,zero_add,
          inlet_charge,outlet_charge,mul_zero,mul_one] at hc
      exact ⟨za,zb,hc.symm⟩
    · rintro ⟨rfl,rfl,rfl⟩ x
      simp only [account,zero_mul]

theorem graph_two_ticks (x : H p) :
    graphEnergy p g x = release p g x (s i) := by
    rw [graphEnergy,(energy_graph p K _).1,← omegaHaarCompletion_pair_self,
        ← stiffness_pair p K (turn_skew p g),turn,plane_stiffness p _ _ (arm_frame p g),
        omegaHaarCompletion_pair_comm p _ x,r174PlaneProjection,r169Frame_pair_right,
        omegaHaarCompletion_pair_comm p x (X p g i),
        omegaHaarCompletion_pair_comm p x (X p g o),add_comm]
    change _ = 𝟘 + occupation p g o x + occupation p g i x
    rw [zero_add]
    rfl

theorem graph_as_debit (x : H p) :
    reserve p g x = reserve p g (L p g true (L p g true x)) + graphEnergy p g x := by
    rw [graph_two_ticks]
    exact exact_release p g x (s i)

theorem second_tick (x : H p) : levelSum p g (s i) x = occupation p g i x := by
    have hz : ffO6LadderCount o = 𝟘 := ofQ_zero
    have hi : ffO6LadderCount i = 𝟙 := by
        change ofQ ((𝟙 : QStar) + 𝟘) = _
        rw [add_zero,ofQ_one]
    rw [level_step,hi,one_mul]
    change levelSum p g (s o) x + _ = _
    rw [level_step,hz,zero_mul,add_zero,levelSum,clock_zero,r181AlgebraZero_rep,
        omegaHaarCompletion_pair_zero_right,zero_add]

theorem pair_from_ledger (x : H p) :
    graphEnergy p g x = occupation p g o x + levelSum p g (s i) x := by
    rw [second_tick,graph_two_ticks]
    change 𝟘 + occupation p g o x + occupation p g i x = _
    rw [zero_add]

open ResponseCone

def twoReads (x : H p) : NullPair :=
    (omegaRealTwo * occupation p g o x,omegaRealTwo * occupation p g i x)

def signedRate (x : H p) : F :=
    omegaRealTwo * (B p (X p g o) x * B p (X p g i) x)

theorem clock_interval (x : H p) (b : Boost) :
    interval (boost b (𝟘,𝟘)) (boost b (twoReads p g x)) =
        signedRate p g x * signedRate p g x := by
    rw [boost_interval]
    unfold interval twoReads signedRate occupation
    dsimp only
    rw [neg_zero,add_zero,add_zero,mul_mul_mul_comm omegaRealTwo _ omegaRealTwo,
        mul_mul_mul_comm omegaRealTwo _ omegaRealTwo,mul_mul_mul_comm (B p (X p g o) x)]

theorem midpoint_release (t : F) (x y : H p) (h : midpoint p K t x y) (n : TreeN) :
    release p g y (s (s n)) = release p g x (s (s n)) := by
    induction n with
    | nil =>
        change release p g y (s i) = release p g x (s i)
        rw [← graph_two_ticks p g,← graph_two_ticks p g]
        exact (midpoint_energy p K (turn_skew p g) t x y h).2
    | cons u n ih =>
        cases u
        let j := s (s n)
        have hj : TreeN.PathLT i j :=
            TreeN.lt_of_le_of_lt (TreeN.PathLE.succ_le UnitChild.only UnitChild.only
                (TreeN.zero_le n)) (TreeN.lt_succ_self (s n))
        have hz : K (X p g j) = Z p := by
            apply (omegaHaarCompletion_pair_definite p _).mp
            rw [omegaHaarCompletion_pair_self,← (energy_graph p K (X p g j)).1]
            exact graph_deep p g j hj
        have hh := midpoint_protected p K (turn_skew p g) t x y (X p g j) h hz
        change release p g y (s j) = release p g x (s j)
        rw [release_step p g y j,release_step p g x j,ih,occupation,occupation,hh]

theorem timing_only :
    let x := X p g o
    let y := X p g i
    midpoint p K 𝟙 x y ∧
    release p g x i = 𝟙 ∧ release p g y i = 𝟘 ∧
    ∀ n, release p g y (s (s n)) = release p g x (s (s n)) :=
    ⟨turn_contact p g,(moving_witness p g o).2.2,(moving_witness p g i).2.1,
        midpoint_release p g 𝟙 _ _ (turn_contact p g)⟩

end LocalStar.Rootless.ClockGeometry
