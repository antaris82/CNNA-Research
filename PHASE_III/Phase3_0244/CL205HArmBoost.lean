import Phase3_0244.CL205HLorentzClock
import Phase3_0244.CL205GGlobalClock

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "i" => TreeN.one
local notation "j" => TreeN.succ TreeN.one
local notation "k" => TreeN.succ (TreeN.succ TreeN.one)
local notation "N" => OmegaNode TreeN.zero
local notation "V" => R175Coordinates
local notation "H" => R174Vector
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_add
local notation "E" => r175Embed
local notation "C" => r175Coords
local notation "A" => R181ResponseAlgebra
local notation "R" => r181AlgebraRep
local notation "X" => ffLateralOut
local notation "g" => r177LorentzSigns
local notation "O" => (Cliff.V4.mk (𝟘 : R175Scalar) 𝟘 𝟘 𝟘)
local notation "L" => (r177SignBiv r177LorentzSigns r175E12)

theorem h_lie_clock_compression (p : N) (F : R175Frame p) (site : FFLateralSite) (hs : site.arity = o)
    (Y M : r175Biv) (hg : ∀ T, r177Generated g Y M T)
    (h : ∀ n : TreeN, ∃ l, TreeN.PathLE n l ∧
        HLieCommutes p F (R p (clockCut p site l)) Y ∧ HLieCommutes p F (R p (clockCut p site l)) M)
    (a : A p) (x : V) : C p F (R p (globalClock p site hs a) (E p F x)) = O := by
    obtain ⟨n,hn⟩ := globalClock_eventually p site hs a
    obtain ⟨l,hl,hY,hM⟩ := h n
    let T := clockCut p site l
    have ht : HLieLinear p (R p T) := ⟨r181AlgebraRep_add p T,r181AlgebraRep_scale p T⟩
    obtain ⟨q,hq,hc⟩ := (h_lie_commutant_iff p F _ ht Y M hg).mp ⟨hY,hM⟩
    rw [hn l hl,clockBracket,r181AlgebraAdd_rep,r181AlgebraScale_rep,r181AlgebraMul_rep,
        r181AlgebraMul_rep]
    let u := E p F x
    change C p F (P p (R p T (R p a u)) (S p (-𝟙) (R p a (R p T (E p F x))))) = O
    rw [hq,r181AlgebraRep_scale]
    have hV : C p F (S p q (R p a u)) = Cliff.smulV4 q (C p F (R p a u)) := by
        apply Cliff.v4_ext <;> simp only [r175Coords,Cliff.smulV4,omegaHaarCompletion_pair_scale_left]
    have he := (hc (R p a u)).trans hV.symm
    have hz (v w : H p) (hh : C p F v = C p F w) : C p F (P p v (S p (-𝟙) w)) = O := by
        have h1 := congrArg Cliff.V4.y1 hh
        have h2 := congrArg Cliff.V4.y2 hh
        have h3 := congrArg Cliff.V4.y3 hh
        have h4 := congrArg Cliff.V4.y4 hh
        simp only [r175Coords] at h1 h2 h3 h4
        apply Cliff.v4_ext <;> simp only [r175Coords,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_scale_left,neg_mul,one_mul,h1,h2,h3,h4,add_neg_cancel]
    exact hz _ _ he

def hArmFrame (p : N) (site : FFLateralSite) : R175Frame p := by
    have hh (m n : TreeN) (hne : m ≠ n) : B p (X p site m) (X p site n) = 𝟘 :=
        (ff_buffer_arm_gram p site.node site.arity site.out).2 m n hne
    exact ⟨X p site o,X p site i,X p site j,X p site k,
        ⟨ff_o6_lateral_unit p site _,ff_o6_lateral_unit p site _,hh i o (fun h => nomatch h)⟩,
        ⟨ff_o6_lateral_unit p site _,ff_o6_lateral_unit p site _,hh k j (fun h => nomatch h)⟩,
        hh o j (fun h => nomatch h),hh o k (fun h => nomatch h),
        hh i j (fun h => nomatch h),hh i k (fun h => nomatch h)⟩

def hArmDyad (p : N) (site : FFLateralSite) (m n : TreeN) : A p :=
    r181AlgebraClass p (p3jbBlockDyad p ⟨site.node,site.arity⟩
        (ffBufferWord site.arity site.out m) (ffBufferWord site.arity site.out n))

theorem h_arm_dyad_read (p : N) (site : FFLateralSite) (m n : TreeN) (u : H p) :
    R p (hArmDyad p site m n) u = S p (B p (X p site n) u) (X p site m) :=
    p3jb_block_dyad p ⟨site.node,site.arity⟩
        (ffBufferWord site.arity site.out m) (ffBufferWord site.arity site.out n) u

def hArmBoost (p : N) (site : FFLateralSite) : A p :=
    r181AlgebraAdd p (hArmDyad p site o i) (hArmDyad p site i o)

theorem h_arm_boost_action (p : N) (site : FFLateralSite) :
    R p (hArmBoost p site) = r177SignedAction p (hArmFrame p site) g L := by
    funext u
    rw [hArmBoost,r181AlgebraAdd_rep,h_arm_dyad_read,h_arm_dyad_read,
        omegaHaarCompletion_pair_comm p _ u,omegaHaarCompletion_pair_comm p _ u,r177Lorentz_signFirst]
    simp only [r177SignedAction,r175Embed,r169Frame,Cliff.actG,r175Coords,r177LorentzSigns,
        Cliff.negB,r175E12,neg_zero,mul_neg,neg_mul,one_mul,mul_one,neg_neg,zero_mul,add_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    rfl

theorem h_arm_boost_clock (p : N) (site : FFLateralSite) (hs : site.arity = o) :
    R p (globalClock p site hs (hArmBoost p site)) (X p site o) = X p site i := by
    have hb : R p (hArmBoost p site) (X p site o) = X p site i := by
        have hz : B p (X p site i) (X p site o) = 𝟘 :=
            (ff_buffer_arm_gram p site.node site.arity site.out).2 i o (fun h => nomatch h)
        rw [hArmBoost,r181AlgebraAdd_rep,h_arm_dyad_read,h_arm_dyad_read,hz,ff_o6_lateral_unit,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add]
    obtain ⟨n,hn⟩ := globalClock_eventually p site hs (hArmBoost p site)
    let l := TreeN.succ (TreeN.maxN i n)
    have hl := TreeN.le_trans (TreeN.le_maxN_right i n) (TreeN.le_succ _)
    have hi : TreeN.PathLT i l := TreeN.lt_of_le_of_lt (TreeN.le_maxN_left _ _) (TreeN.lt_succ_self _)
    have h1 : ffO6LadderCount i = 𝟙 := by
        change ofQ ((𝟙 : QStar) + 𝟘) = _
        rw [add_zero,ofQ_one]
    rw [globalClock_first p site hs _ l (TreeN.zero_lt_succ _) (hn l hl),hb,
        (clockCut_mode p site l i).2 hi,h1,omegaHaarCompletion_scale_one]

theorem h_arm_boost_not_invariant (p : N) (site : FFLateralSite) (hs : site.arity = o) :
    globalClock p site hs (hArmBoost p site) ≠ r181AlgebraZero p := by
    intro he
    have hh := h_arm_boost_clock p site hs
    rw [he,r181AlgebraZero_rep] at hh
    have hu := ff_o6_lateral_unit p site i
    rw [← hh,omegaHaarCompletion_pair_zero_left] at hu
    exact TreeR.zero_ne_one hu

theorem h_arm_cut_boost_obstruction (p : N) (site : FFLateralSite) (n : TreeN) (hn : TreeN.PathLT i n) :
    ¬ HLieCommutes p (hArmFrame p site) (R p (clockCut p site n)) L := by
    intro h
    have hh := h (X p site o)
    have h1 : ffO6LadderCount i = 𝟙 := by
        change ofQ ((𝟙 : QStar) + 𝟘) = _
        rw [add_zero,ofQ_one]
    have h0 : ffO6LadderCount o = 𝟘 := ofQ_zero
    have hb : R p (hArmBoost p site) (X p site o) = X p site i := by
        have hz : B p (X p site i) (X p site o) = 𝟘 :=
            (ff_buffer_arm_gram p site.node site.arity site.out).2 i o (fun h => nomatch h)
        rw [hArmBoost,r181AlgebraAdd_rep,h_arm_dyad_read,h_arm_dyad_read,hz,ff_o6_lateral_unit,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add]
    rw [← h_arm_boost_action,hb,(clockCut_mode p site n i).2 hn,
        (clockCut_mode p site n o).2 (TreeN.lt_of_le_of_lt (TreeN.zero_le _) hn),
        h1,h0,omegaHaarCompletion_scale_one,r181AlgebraRep_scale,omegaHaarCompletion_scale_zero] at hh
    have hu := ff_o6_lateral_unit p site i
    rw [hh,omegaHaarCompletion_pair_zero_left] at hu
    exact TreeR.zero_ne_one hu

end LocalStar.Rootless
