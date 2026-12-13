import Phase3_0154.ExteriorCutBank
import Phase3_0154.ExteriorPackets
import Phase3_0154.ExteriorClear

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "En" => omegaHaarCompletion_energy
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "q" => fun p => r249Base p o
local notation "l" => fun p => r249Deep p o TreeN.two [c₀,c₀]
local notation "r" => fun p => r249Deep p o TreeN.two [c₀,c₁]
local notation "L" => fun p => r249Profile p o TreeN.two (TreeN.zero_le _) [c₀,c₀]
local notation "U" => fun p => r249Profile p o TreeN.two (TreeN.zero_le _) [c₀,c₁]
local notation "kQ" => (r248CEnergy o TreeN.two)
local notation "k" => (TreeR.ofQ kQ)
local notation "halfQ" => (inv (𝟙+𝟙) : QStar)
local notation "half" => (TreeR.ofQ halfQ)
local notation "m" => omegaRealTwo

def ffDRPSiblingCut (p : N) (b : Bool) : OmegaHaarAnchorIndex :=
    r249Deep p o o [if b then c₁ else c₀]

def ffDRPSiblingState (p : N) (a b : F) : H p :=
    A p (S p a (e p [c₀])) (S p b (e p [c₁]))

def ffDRPSiblingCutsTwo (p : N) : List OmegaHaarAnchorIndex := [r p,q p]
def ffDRPSiblingCutsThree (p : N) : List OmegaHaarAnchorIndex := [r p,q p,l p]

theorem ff_drp_sibling_word_counts (p : N) :
    LocalStar.countL (ffDRPSiblingCutsTwo p) = TreeN.two ∧
    LocalStar.countL (ffDRPSiblingCutsThree p) = TreeN.succ TreeN.two := ⟨rfl,rfl⟩

private theorem drp_sibling_distinct : c₀ ≠ c₁ := by
    intro he
    have hh := congrArg Child.idx he
    cases hh

theorem ff_drp_sibling_initial_cuts (p : N) (a b : F) :
    P p (ffDRPSiblingCut p false) (ffDRPSiblingState p a b) = S p a (e p [c₀]) ∧
    P p (ffDRPSiblingCut p true) (ffDRPSiblingState p a b) = S p b (e p [c₁]) := by
    constructor
    · change P p (r249Deep p o o [c₀]) (ffDRPSiblingState p a b) = _
      rw [ffDRPSiblingState,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,p3ex_binary_subcut_child_fixed,
          p3ex_binary_subcut_other_child p c₀ c₁ drp_sibling_distinct,
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
    · change P p (r249Deep p o o [c₁]) (ffDRPSiblingState p a b) = _
      rw [ffDRPSiblingState,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,p3ex_binary_subcut_child_fixed,
          p3ex_binary_subcut_other_child p c₁ c₀ (Ne.symm drp_sibling_distinct),
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem ff_drp_sibling_initial_even (p : N) (a b : F) (lane : Bool) {α : Type}
    (read : H p → α) (even : ∀ x, read (S p (-𝟙) x) = read x) :
    read (P p (ffDRPSiblingCut p lane) (ffDRPSiblingState p a b)) =
      read (P p (ffDRPSiblingCut p lane) (ffDRPSiblingState p a (-b))) := by
    cases lane
    · rw [(ff_drp_sibling_initial_cuts p a b).1,(ff_drp_sibling_initial_cuts p a (-b)).1]
    · rw [(ff_drp_sibling_initial_cuts p a b).2,(ff_drp_sibling_initial_cuts p a (-b)).2]
      have h : S p (-b) (e p [c₁]) = S p (-𝟙) (S p b (e p [c₁])) := by
          rw [omegaHaarCompletion_scale_mul,neg_mul,one_mul]
      rw [h,even]

private theorem drp_sibling_two_mul_half : m*half = 𝟙 := by
    change (TreeR.ofQ (𝟙 : QStar)+TreeR.ofQ (𝟙 : QStar))*TreeR.ofQ halfQ = TreeR.ofQ (𝟙 : QStar)
    rw [← TreeR.ofQ_add,← TreeR.ofQ_mul]
    exact congrArg TreeR.ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem drp_sibling_cross_profile (p : N) :
    P p (l p) (P p (q p) (U p)) = S p ((-k)*half*half) (L p) := by
    obtain ⟨h0,_,h1,_,_⟩ := p3ex_quat_left_rows p
    rw [(p3ex_base_rows p).2,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        h0,h1,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_scale_mul,TreeR.ofQ_mul,TreeR.ofQ_neg]
    rw [mul_neg k half,neg_mul k half]

private theorem drp_sibling_right_row (p : N) :
    P p (l p) (R p (q p) (R p (r p) (e p [c₁]))) = S p (-k) (L p) := by
    obtain ⟨_,_,hq,_,hU⟩ := p3ex_quat_left_rows p
    obtain ⟨_,_,hr,_,_⟩ := p3ex_quat_right_rows p
    have hh : m*(m*((-k)*half*half)) = -k := by
        calc
            _ = (((-k)*(m*half))*(m*half)) := by
                simp only [mul_assoc,mul_comm,mul_left_comm]
            _ = _ := by rw [drp_sibling_two_mul_half,mul_one,mul_one]
    unfold omegaHaarCompletion_reflection
    simp only [hr,omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        p3da_binary_mode_fixed,drp_sibling_cross_profile,hU,hq,
        omegaHaarCompletion_scale_zeroVector,
        p3gp_difference_zero_right,omegaHaarCompletion_scale_mul,hh]
    
private theorem drp_sibling_left_fixed_after_two (p : N) :
    R p (q p) (R p (r p) (e p [c₀])) = omegaHaarCompletion_neg p (e p [c₀]) := by
    obtain ⟨_,hd,_,_,_⟩ := p3ex_quat_right_rows p
    rw [r234_reflection_zero_mode p _ _ hd]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_neg,
        p3da_binary_mode_fixed,omegaHaarCompletion_pair_neg_right,
        neg_neg,omegaRealTwo,right_distrib,one_mul,
        add_assoc,neg_add_cancel,add_zero]

theorem ff_drp_sibling_two_cut_amplitude (p : N) (a b : F) :
    P p (l p) (p3exRunCuts p (ffDRPSiblingCutsTwo p) (ffDRPSiblingState p a b)) =
        S p ((-a)+(-(k*b))) (L p) := by
    obtain ⟨_,hl,_,_,_⟩ := p3ex_quat_left_rows p
    rw [ffDRPSiblingState,ff_run_add,ff_run_scale,ff_run_scale]
    change P p (l p) (A p (S p a (R p (q p) (R p (r p) (e p [c₀]))))
        (S p b (R p (q p) (R p (r p) (e p [c₁]))))) = _
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,drp_sibling_left_fixed_after_two,
        omegaHaarCompletion_reminimize_neg,hl,drp_sibling_right_row,omegaHaarCompletion_scale_mul]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_neg_right,right_distrib,neg_mul,mul_neg,mul_assoc,mul_left_comm b k]

private theorem drp_sibling_two_own_left (p : N) (a b : F) :
    P p (ffDRPSiblingCut p false) (p3exRunCuts p (ffDRPSiblingCutsTwo p) (ffDRPSiblingState p a b)) =
        S p (-a) (e p [c₀]) := by
    let j := ffDRPSiblingCut p false
    have hJ : OmegaHaarAnchorLE j (q p) :=
        ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[c₀],rfl⟩⟩
    have hf (x : H p) : P p j (R p (q p) x) = P p j x := by
        unfold omegaHaarCompletion_reflection
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_nested_down p _ _ hJ]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            omegaRealTwo,right_distrib,one_mul,add_assoc,add_neg_cancel,add_zero]
    have hr : P p j (R p (r p) (e p [c₁])) = Z p := by
        obtain ⟨_,_,hq,_,_⟩ := p3ex_quat_right_rows p
        have hU : P p j (U p) = Z p := (p3ex_subcut_profiles p).2.1
        have he : P p j (e p [c₁]) = Z p :=
            p3ex_binary_subcut_other_child p c₀ c₁ drp_sibling_distinct
        unfold omegaHaarCompletion_reflection
        rw [hq,omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
            hU,he,omegaHaarCompletion_scale_zeroVector,p3gp_difference_zero_right]
    rw [ffDRPSiblingState,ff_run_add,ff_run_scale,ff_run_scale]
    change P p j (A p (S p a (R p (q p) (R p (r p) (e p [c₀]))))
        (S p b (R p (q p) (R p (r p) (e p [c₁]))))) = _
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,drp_sibling_left_fixed_after_two,hf,hr,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_reminimize_neg]
    change S p a (omegaHaarCompletion_neg p (P p (r249Deep p o o [c₀]) (e p [c₀]))) = _
    rw [p3ex_binary_subcut_child_fixed]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_scale_right,mul_neg,neg_mul]

theorem ff_drp_sibling_three_home_amplitude (p : N) (a b : F) :
    let v := a + m*(((-a)+(-(k*b)))*k)
    P p (ffDRPSiblingCut p false) (p3exRunCuts p (ffDRPSiblingCutsThree p) (ffDRPSiblingState p a b)) =
      S p v (e p [c₀]) := by
    dsimp only
    let y := p3exRunCuts p (ffDRPSiblingCutsTwo p) (ffDRPSiblingState p a b)
    let j := ffDRPSiblingCut p false
    change P p j (R p (l p) y) = _
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        ff_drp_sibling_two_cut_amplitude,omegaHaarCompletion_reminimize_scale,
        show P p j (L p) = S p k (e p [c₀]) from (p3ex_subcut_profiles p).1,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,drp_sibling_two_own_left]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        neg_mul,neg_neg,right_distrib,add_comm]
    rw [← neg_mul a k,← neg_mul (k*b) k,← right_distrib (-a) (-(k*b)) k,
        mul_assoc m ((-a)+(-(k*b))) k]

private def p0 : PE := PE.var o
private def p1 : PE := PE.var (TreeN.succ o)
private def p2 : PE := PE.var TreeN.two
private def p3 : PE := PE.var (TreeN.succ TreeN.two)

private theorem drp_sibling_amp_cert : polyCheck
    (p2+p0*(((-p2)+(-(p1*p3)))*p1))
    ((PE.one + -(p0*p1))*p2 + -(p0*p1*p1*p3)) = true := by decide +kernel

theorem ff_drp_sibling_home_amplitude_closed (p : N) (a b : F) :
    P p (ffDRPSiblingCut p false) (p3exRunCuts p (ffDRPSiblingCutsThree p) (ffDRPSiblingState p a b)) =
      S p ((𝟙 + -(m*k))*a + -(m*k*k*b)) (e p [c₀]) := by
    rw [ff_drp_sibling_three_home_amplitude]
    exact congrArg (fun z => S p z (e p [c₀]))
      (polyCheck_sound (ρ := lookup [m,k,a,b]) drp_sibling_amp_cert)

theorem ff_drp_sibling_home_energy (p : N) (a b : F) :
    let v := (𝟙 + -(m*k))*a + -(m*k*k*b)
    En p (P p (ffDRPSiblingCut p false)
      (p3exRunCuts p (ffDRPSiblingCutsThree p) (ffDRPSiblingState p a b))) = v*v := by
    dsimp only
    rw [ff_drp_sibling_home_amplitude_closed,omegaHaarCompletion_energy_scale,
        ← omegaHaarCompletion_pair_self p (e p [c₀]),p3da_binary_mode_unit,mul_one]

def ffDRPSiblingMatchA : F := m*k*k
def ffDRPSiblingMatchB : F := 𝟙 + -(m*k)

theorem ff_drp_sibling_balanced_dark_bright (p : N) :
    let a := ffDRPSiblingMatchA
    let b := ffDRPSiblingMatchB
    let read := fun x => En p (P p (ffDRPSiblingCut p false) (p3exRunCuts p (ffDRPSiblingCutsThree p) x))
    read (ffDRPSiblingState p a b) = 𝟘 ∧
        read (ffDRPSiblingState p a (-b)) = (m*(b*a))*(m*(b*a)) := by
    dsimp only
    rw [ff_drp_sibling_home_energy,ff_drp_sibling_home_energy]
    change ((ffDRPSiblingMatchB*ffDRPSiblingMatchA) + -(ffDRPSiblingMatchA*ffDRPSiblingMatchB)) *
        ((ffDRPSiblingMatchB*ffDRPSiblingMatchA) + -(ffDRPSiblingMatchA*ffDRPSiblingMatchB)) = 𝟘 ∧
      ((ffDRPSiblingMatchB*ffDRPSiblingMatchA) + -(ffDRPSiblingMatchA*(-ffDRPSiblingMatchB))) *
        ((ffDRPSiblingMatchB*ffDRPSiblingMatchA) + -(ffDRPSiblingMatchA*(-ffDRPSiblingMatchB))) = _
    constructor
    · rw [mul_comm ffDRPSiblingMatchA ffDRPSiblingMatchB,add_neg_cancel,zero_mul]
    · rw [mul_neg,neg_neg,mul_comm ffDRPSiblingMatchA ffDRPSiblingMatchB,
        omegaRealTwo_mul_eq_add]

theorem ff_drp_sibling_word_reversible (p : N) (x : H p) :
    p3exRunCuts p [l p,q p,r p] (p3exRunCuts p (ffDRPSiblingCutsThree p) x) = x := by
    change R p (r p) (R p (q p) (R p (l p) (R p (l p) (R p (q p) (R p (r p) x))))) = x
    rw [omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_involution,
        omegaHaarCompletion_reflection_involution]

private theorem drp_sibling_left_root_read (p : N) (x : H p) :
    P p (ffDRPSiblingCut p false) (R p (q p) x) = P p (ffDRPSiblingCut p false) x := by
    have hJ : OmegaHaarAnchorLE (ffDRPSiblingCut p false) (q p) :=
        ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[c₀],rfl⟩⟩
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_nested_down p _ _ hJ]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

private theorem drp_sibling_left_right_cut_disjoint (p : N) :
    R251EdgeDisjoint (ffDRPSiblingCut p false) (r p) := by
    apply r188SeparatedCones_disjoint
    intro x hxy
    have h0 : OmegaInCone o (omegaStep o p (Child.idx c₀)) x := hxy.1
    have h1 : OmegaInCone o (omegaStep o p (Child.idx c₁)) x := by
        obtain ⟨w,hw⟩ := hxy.2
        refine ⟨w ++ [(Child.idx c₀)],?_⟩
        rw [← omega_descend_comp]
        exact hw
    exact omega_distinct_child_cones o p (Child.idx c₀) (Child.idx c₁) (by decide) x ⟨h0,h1⟩

private theorem drp_sibling_left_right_reflect (p : N) (x : H p) :
    P p (ffDRPSiblingCut p false) (R p (r p) x) =
        omegaHaarCompletion_neg p (P p (ffDRPSiblingCut p false) x) := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (drp_sibling_left_right_cut_disjoint p),
        omegaHaarCompletion_scale_zeroVector]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,zero_add,
        omegaHaarCompletion_pair_neg_right]

theorem ff_drp_sibling_reverse_home_amplitude (p : N) (a b : F) :
    P p (ffDRPSiblingCut p false) (p3exRunCuts p [l p,q p,r p] (ffDRPSiblingState p a b)) =
        S p ((𝟙 + -(m*k))*a) (e p [c₀]) := by
    obtain ⟨_,hl,hr,_,_⟩ := p3ex_quat_left_rows p
    have hL : P p (l p) (ffDRPSiblingState p a b) = S p a (L p) := by
        rw [ffDRPSiblingState,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale,hl,hr,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_add_zero]
    change P p (ffDRPSiblingCut p false) (R p (r p) (R p (q p) (R p (l p) (ffDRPSiblingState p a b)))) = _
    rw [drp_sibling_left_right_reflect,drp_sibling_left_root_read]
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hL,
        omegaHaarCompletion_reminimize_scale,
        show P p (ffDRPSiblingCut p false) (L p) = S p k (e p [c₀]) from (p3ex_subcut_profiles p).1,
        (ff_drp_sibling_initial_cuts p a b).1,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,neg_add,neg_neg,right_distrib,one_mul,neg_mul]
    rw [add_comm, mul_assoc m a k, mul_comm a k, ← mul_assoc]

theorem ff_drp_sibling_reverse_blind (p : N) (a b d : F) :
    P p (ffDRPSiblingCut p false) (p3exRunCuts p [l p,q p,r p] (ffDRPSiblingState p a b)) =
      P p (ffDRPSiblingCut p false) (p3exRunCuts p [l p,q p,r p] (ffDRPSiblingState p a d)) := by
    rw [ff_drp_sibling_reverse_home_amplitude,ff_drp_sibling_reverse_home_amplitude]

private theorem drp_sibling_k_six : (m+m+m)*k = 𝟙 := by
    change (TreeR.ofQ (𝟙+𝟙 : QStar)+TreeR.ofQ (𝟙+𝟙 : QStar)+TreeR.ofQ (𝟙+𝟙 : QStar))*k = _
    rw [← TreeR.ofQ_add,← TreeR.ofQ_add,← TreeR.ofQ_mul]
    have h : ((𝟙+𝟙)+(𝟙+𝟙)+(𝟙+𝟙) : QStar) = ((𝟙+𝟙+𝟙)*(𝟙+𝟙) : QStar) :=
        of_decide_eq_true (inst := decEqK _ _) rfl
    rw [h,ff_six_k,TreeR.ofQ_one]

theorem ff_drp_sibling_match_nonzero :
    ffDRPSiblingMatchA ≠ 𝟘 ∧ ffDRPSiblingMatchB ≠ 𝟘 := by
    have hone : (𝟙 : F) ≠ 𝟘 := by
        intro h
        apply (one_ne_zero' (K := QStar))
        apply TreeR.ofQ_injective
        rw [TreeR.ofQ_one,TreeR.ofQ_zero]
        exact h
    have hm : m ≠ 𝟘 := by
        intro h
        have h' := drp_sibling_two_mul_half
        rw [h,zero_mul] at h'
        exact hone h'.symm
    have hk : k ≠ 𝟘 := by
        intro h
        have h' := drp_sibling_k_six
        rw [h,mul_zero] at h'
        exact hone h'.symm
    have hb : ffDRPSiblingMatchB = (m+m)*k := by
        unfold ffDRPSiblingMatchB
        rw [← drp_sibling_k_six,right_distrib,add_assoc,add_neg_cancel,add_zero]
    constructor
    · exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hm hk) hk
    · rw [hb]
      apply TreeR.mul_ne_zero' _ hk
      intro hz
      have hh := congrArg (fun v : F => v*half) hz
      rw [right_distrib,drp_sibling_two_mul_half,zero_mul] at hh
      exact hm hh

theorem ff_drp_sibling_same_state_order_changes_result (p : N) :
    let x := ffDRPSiblingState p ffDRPSiblingMatchA ffDRPSiblingMatchB
    let j := ffDRPSiblingCut p false
    En p (P p j (p3exRunCuts p (ffDRPSiblingCutsThree p) x)) = 𝟘 ∧
      En p (P p j (p3exRunCuts p [l p,q p,r p] x)) ≠ 𝟘 := by
    dsimp only
    refine ⟨(ff_drp_sibling_balanced_dark_bright p).1,?_⟩
    rw [ff_drp_sibling_reverse_home_amplitude,omegaHaarCompletion_energy_scale,
        ← omegaHaarCompletion_pair_self p (e p [c₀]),p3da_binary_mode_unit,mul_one]
    have hp : ffDRPSiblingMatchB * ffDRPSiblingMatchA ≠ 𝟘 :=
        TreeR.mul_ne_zero' ff_drp_sibling_match_nonzero.2 ff_drp_sibling_match_nonzero.1
    exact TreeR.mul_ne_zero' hp hp

theorem ff_drp_sibling_no_local_outcome_factor (p : N) {α β : Type}
    (read₀ : H p → α) (read₁ : H p → β)
    (even₀ : ∀ x, read₀ (S p (-𝟙) x) = read₀ x)
    (even₁ : ∀ x, read₁ (S p (-𝟙) x) = read₁ x) (combine : α → β → F) :
    ¬ (∀ b : F,
        combine
          (read₀ (P p (ffDRPSiblingCut p false) (ffDRPSiblingState p ffDRPSiblingMatchA b)))
          (read₁ (P p (ffDRPSiblingCut p true) (ffDRPSiblingState p ffDRPSiblingMatchA b))) =
          En p (P p (ffDRPSiblingCut p false)
            (p3exRunCuts p (ffDRPSiblingCutsThree p) (ffDRPSiblingState p ffDRPSiblingMatchA b)))) := by
    intro hc
    let a := ffDRPSiblingMatchA
    let b := ffDRPSiblingMatchB
    have h₀ := hc b
    rw [ff_drp_sibling_initial_even p a b false read₀ even₀,
        ff_drp_sibling_initial_even p a b true read₁ even₁,hc (-b)] at h₀
    obtain ⟨hl,hr⟩ := ff_drp_sibling_balanced_dark_bright p
    have hh : (m*(b*a))*(m*(b*a)) = 𝟘 := hr.symm.trans (h₀.trans hl)
    have hm : m ≠ 𝟘 := by
        intro hn
        have h0 := drp_sibling_two_mul_half
        rw [hn,zero_mul] at h0
        have he : TreeR.ofQ (𝟙 : QStar) = TreeR.ofQ (𝟘 : QStar) := by
            rw [TreeR.ofQ_one,TreeR.ofQ_zero]
            exact h0.symm
        exact one_ne_zero' (TreeR.ofQ_injective he)
    have hp : m*(b*a) ≠ 𝟘 := TreeR.mul_ne_zero' hm
        (TreeR.mul_ne_zero' ff_drp_sibling_match_nonzero.2 ff_drp_sibling_match_nonzero.1)
    exact TreeR.mul_ne_zero' hp hp hh

theorem ff_drp_sibling_cuts_disjoint (p : N) :
    R251EdgeDisjoint (ffDRPSiblingCut p false) (ffDRPSiblingCut p true) := by
    apply r188SeparatedCones_disjoint
    exact omega_distinct_child_cones o p (Child.idx c₀) (Child.idx c₁) (by decide)

theorem ff_drp_sibling_proper_prefix_blind (p : N) (a b d : F) :
    let j := ffDRPSiblingCut p false
    let x := ffDRPSiblingState p a b
    let y := ffDRPSiblingState p a d
    P p j x = P p j y ∧
      P p j (p3exRunCuts p [r p] x) = P p j (p3exRunCuts p [r p] y) ∧
      P p j (p3exRunCuts p (ffDRPSiblingCutsTwo p) x) =
        P p j (p3exRunCuts p (ffDRPSiblingCutsTwo p) y) := by
    dsimp only
    have hh : P p (ffDRPSiblingCut p false) (ffDRPSiblingState p a b) =
        P p (ffDRPSiblingCut p false) (ffDRPSiblingState p a d) := by
        rw [(ff_drp_sibling_initial_cuts p a b).1,(ff_drp_sibling_initial_cuts p a d).1]
    refine ⟨hh,?_,?_⟩
    · change P p (ffDRPSiblingCut p false) (R p (r p) (ffDRPSiblingState p a b)) =
        P p (ffDRPSiblingCut p false) (R p (r p) (ffDRPSiblingState p a d))
      rw [drp_sibling_left_right_reflect,drp_sibling_left_right_reflect,hh]
    · rw [drp_sibling_two_own_left,drp_sibling_two_own_left]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_sibling_word_counts
#print axioms LocalStar.Rootless.ff_drp_sibling_initial_cuts
#print axioms LocalStar.Rootless.ff_drp_sibling_initial_even
#print axioms LocalStar.Rootless.ff_drp_sibling_two_cut_amplitude
#print axioms LocalStar.Rootless.ff_drp_sibling_three_home_amplitude
#print axioms LocalStar.Rootless.ff_drp_sibling_home_amplitude_closed
#print axioms LocalStar.Rootless.ff_drp_sibling_home_energy
#print axioms LocalStar.Rootless.ff_drp_sibling_balanced_dark_bright
#print axioms LocalStar.Rootless.ff_drp_sibling_word_reversible
#print axioms LocalStar.Rootless.ff_drp_sibling_reverse_home_amplitude
#print axioms LocalStar.Rootless.ff_drp_sibling_reverse_blind
#print axioms LocalStar.Rootless.ff_drp_sibling_match_nonzero
#print axioms LocalStar.Rootless.ff_drp_sibling_same_state_order_changes_result
#print axioms LocalStar.Rootless.ff_drp_sibling_no_local_outcome_factor
#print axioms LocalStar.Rootless.ff_drp_sibling_cuts_disjoint
#print axioms LocalStar.Rootless.ff_drp_sibling_proper_prefix_blind
