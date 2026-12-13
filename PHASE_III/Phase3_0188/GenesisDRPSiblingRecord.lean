import Phase3_0188.GenesisDRPSiblingBoxes
import Phase3_0175.GenesisExteriorOutlet
import Phase3_0173.GenesisLateralCaptureLaws

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "Rf" => omegaHaarCompletion_reflection
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "En" => omegaHaarCompletion_energy
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "L" => ffLateralLimit
local notation "u" => fun p => p3daBinaryMode p [p3daBinaryChild]
local notation "q" => fun p => r249Base p o
local notation "l" => fun p => r249Deep p o TreeN.two [p3daBinaryChild,p3daBinaryChild]
local notation "r" => fun p => r249Deep p o TreeN.two [p3daBinaryChild,cnnaBinaryOne]
local notation "U" => fun p => p3exRunCuts p (ffDRPSiblingCutsThree p)

def ffDRPSiblingSideSite (p : N) : FFLateralSite :=
    let k := s (omegaIncoming o p)
    let c : Child (r248Arity o) := ⟨o,TreeN.zero_lt_succ _⟩
    let d : Child (r248Arity o) := ⟨TreeN.one,TreeN.lt_succ_self _⟩
    let hn : k ≠ o := by change s (omegaIncoming o p) ≠ o; intro he; cases he
    let hd : c.idx ≠ d.idx := by intro he; cases he
    match omegaParent o p with
    | .spine z => ⟨z,k,hn,[],o,c,d,hd⟩
    | .side z t ht v => ⟨z,t,ht,k::v,o,c,d,hd⟩

private theorem lateral_site_root (p : N) :
    (ffDRPSiblingSideSite p).node = omegaStep o (omegaParent o p) (s (omegaIncoming o p)) := by
    have hk : s (omegaIncoming o p) ≠ o := by intro he; cases he
    unfold ffDRPSiblingSideSite
    cases he : omegaParent o p with
    | spine z => simp only [FFLateralSite.node,omegaStep,dite_eq_right hk]
    | side z t ht v => rfl

local notation "g" => ffDRPSiblingSideSite

def ffDRPSiblingPrecursor (p : N) : H p :=
    Rf p (r p) (Rf p (q p) (Rf p (l p) (u p)))

def ffDRPSiblingRecordCut (p : N) : OmegaHaarAnchorIndex :=
    ffBufferRead (g p).node (g p).arity (g p).out

private theorem next_ne (i : TreeN) : i ≠ s i :=
    fun h => TreeN.lt_irrefl (s i) (h ▸ TreeN.lt_succ_self i)

private theorem side_separated (p : N) (j : OmegaHaarAnchorIndex)
    (hj : OmegaInCone o p j.root) (c : Child (r248Arity (g p).arity)) :
    R251EdgeDisjoint j (ffBufferRead (g p).node (g p).arity c) := by
    apply cnna111_disjoint_descendant_anchors _ _ (omegaParent o p) (omegaIncoming o p)
        (s (omegaIncoming o p)) (next_ne _)
    · obtain ⟨w,hw⟩ := hj
      rw [omegaStep_parent]
      exact ⟨w,hw⟩
    · refine ⟨[c.idx],?_⟩
      change omegaStep o (omegaStep o (omegaParent o p) (s (omegaIncoming o p))) c.idx =
        omegaStep o (g p).node c.idx
      rw [lateral_site_root]

private theorem left_cone (p : N) : OmegaInCone o p (l p).root := ⟨[o,o],rfl⟩
private theorem right_cone (p : N) : OmegaInCone o p (r p).root := ⟨[o,TreeN.one],rfl⟩
private theorem home_cone (p : N) (b : Bool) : OmegaInCone o p (ffDRPSiblingCut p b).root := by
    cases b
    · exact ⟨[o],rfl⟩
    · exact ⟨[TreeN.one],rfl⟩

private theorem other_dark (p : N) (j : OmegaHaarAnchorIndex)
    (hj : OmegaInCone o p j.root) (c : Child (r248Arity (g p).arity)) (x : H p)
    (hx : P p (ffBufferRead (g p).node (g p).arity c) x = x) : P p j x = Z p :=
    (congrArg (P p j) hx).symm.trans
      (omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (side_separated p j hj c))

private theorem side_dark (p : N) (j : OmegaHaarAnchorIndex)
    (hj : OmegaInCone o p j.root) (c : Child (r248Arity (g p).arity)) (x : H p)
    (hx : P p j x = x) : P p (ffBufferRead (g p).node (g p).arity c) x = Z p :=
    (congrArg (P p (ffBufferRead (g p).node (g p).arity c)) hx).symm.trans
      (omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
        (r185AnchorDisjoint_symm _ _ (side_separated p j hj c)))

private theorem mode_fixed (p : N) : P p (ffDRPSiblingCut p false) (u p) = u p :=
    p3ex_binary_subcut_child_fixed p p3daBinaryChild

theorem ff_drp_sibling_precursor_unit (p : N) :
    B p (ffDRPSiblingPrecursor p) (ffDRPSiblingPrecursor p) = 𝟙 := by
    unfold ffDRPSiblingPrecursor
    rw [omegaHaarCompletion_reflection_pair,omegaHaarCompletion_reflection_pair,
        omegaHaarCompletion_reflection_pair,p3da_binary_mode_unit]

private theorem adj_dark (p : N) (j : OmegaHaarAnchorIndex) (v x : H p)
    (hv : P p j v = Z p) : B p v (Rf p j x) = -(B p v x) := by
    rw [omegaHaarCompletion_pair_reflection_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      hv,omegaHaarCompletion_pair_zero_left,mul_zero,zero_add]

private theorem precursor_off (p : N) (c : Child (r248Arity (g p).arity)) (v : H p)
    (hv : P p (ffBufferRead (g p).node (g p).arity c) v = v) :
    B p v (ffDRPSiblingPrecursor p) = 𝟘 := by
    unfold ffDRPSiblingPrecursor
    rw [adj_dark p _ _ _ (other_dark p _ (right_cone p) c v hv),
        adj_dark p _ _ _ (other_dark p _ ⟨[],rfl⟩ c v hv),
        adj_dark p _ _ _ (other_dark p _ (left_cone p) c v hv)]
    have hz : B p v (u p) = 𝟘 := by
        calc
            B p v (u p) = B p v (P p (ffDRPSiblingCut p false) (u p)) := by rw [mode_fixed]
            _ = 𝟘 := by rw [← omegaHaarCompletion_reminimize_selfAdjoint,
                other_dark p _ (home_cone p false) c v hv,omegaHaarCompletion_pair_zero_left]
    rw [hz,neg_zero,neg_zero,neg_zero]

private theorem out_fixed (p : N) (j : TreeN) :
    P p (ffDRPSiblingRecordCut p) (X p (g p) j) = X p (g p) j :=
    ff_buffer_read_same p (g p).node (g p).arity (g p).out j

private theorem in_fixed (p : N) (j : TreeN) :
    P p (ffBufferRead (g p).node (g p).arity (g p).inlet) (Y p (g p) j) = Y p (g p) j :=
    ff_buffer_read_same p (g p).node (g p).arity (g p).inlet j

private theorem prec_out (p : N) (j : TreeN) :
    B p (X p (g p) j) (ffDRPSiblingPrecursor p) = 𝟘 :=
    precursor_off p (g p).out _ (out_fixed p j)

private theorem prec_in (p : N) (j : TreeN) :
    B p (Y p (g p) j) (ffDRPSiblingPrecursor p) = 𝟘 :=
    precursor_off p (g p).inlet _ (in_fixed p j)

theorem ff_drp_sibling_precursor_amplitude (p : N) (a b : F) :
    B p (ffDRPSiblingPrecursor p) (ffDRPSiblingState p a b) =
      (𝟙 + -(omegaRealTwo * TreeR.ofQ (r248CEnergy o TreeN.two))) * a +
        -(omegaRealTwo * TreeR.ofQ (r248CEnergy o TreeN.two) *
          TreeR.ofQ (r248CEnergy o TreeN.two) * b) := by
    unfold ffDRPSiblingPrecursor
    rw [omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_reflection_selfAdjoint,
        omegaHaarCompletion_reflection_selfAdjoint]
    change B p (u p) (U p (ffDRPSiblingState p a b)) = _
    conv => lhs; lhs; rw [← mode_fixed p]
    rw [omegaHaarCompletion_reminimize_selfAdjoint,ff_drp_sibling_home_amplitude_closed,
        omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,mul_one]

theorem ff_drp_sibling_source_record_dark (p : N) (a b : F) :
    P p (ffDRPSiblingRecordCut p) (ffDRPSiblingState p a b) = Z p := by
    have hl := p3da_binary_mode_fixed p [p3daBinaryChild]
    have hr := p3da_binary_mode_fixed p [cnnaBinaryOne]
    unfold ffDRPSiblingState ffDRPSiblingRecordCut
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        side_dark p (q p) ⟨[],rfl⟩ _ _ hl,side_dark p (q p) ⟨[],rfl⟩ _ _ hr,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

private theorem source_off (p : N) (a b : F) (c : Child (r248Arity (g p).arity)) (v : H p)
    (hv : P p (ffBufferRead (g p).node (g p).arity c) v = v) :
    B p v (ffDRPSiblingState p a b) = 𝟘 := by
    calc
        B p v (ffDRPSiblingState p a b) = B p v (P p (q p) (ffDRPSiblingState p a b)) := by
            unfold ffDRPSiblingState
            rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
                omegaHaarCompletion_reminimize_scale,p3da_binary_mode_fixed,p3da_binary_mode_fixed]
        _ = 𝟘 := by
            rw [← omegaHaarCompletion_reminimize_selfAdjoint,
                other_dark p (q p) ⟨[],rfl⟩ c v hv,omegaHaarCompletion_pair_zero_left]

local notation "w" => ffDRPSiblingPrecursor

def ffDRPSiblingWrite (p : N) (x : H p) : H p :=
    ffOutletRankReflection p 𝟙 (D p (w p) (X p (g p) o)) x

def ffDRPSiblingRecordRound (p : N) (x : H p) : H p :=
    L p (g p) false (ffDRPSiblingWrite p x)

private theorem out_unit (p : N) (j : TreeN) :
    B p (X p (g p) j) (X p (g p) j) = 𝟙 :=
    (ff_buffer_arm_gram p (g p).node (g p).arity (g p).out).1 j

private theorem out_orth (p : N) (i j : TreeN) (hn : i ≠ j) :
    B p (X p (g p) i) (X p (g p) j) = 𝟘 :=
    (ff_buffer_arm_gram p (g p).node (g p).arity (g p).out).2 i j hn

private theorem writer_norm (p : N) :
    (𝟙 : F) * B p (D p (w p) (X p (g p) o)) (D p (w p) (X p (g p) o)) = 𝟙+𝟙 :=
    ff_outlet_matched_reflection p 𝟙 _ _ (by rw [ff_drp_sibling_precursor_unit,one_mul])
      (by rw [ff_drp_sibling_precursor_unit,out_unit]) (prec_out p o)

theorem ff_drp_sibling_record_round_reversible (p : N) (x : H p) :
    ffDRPSiblingWrite p (L p (g p) true (ffDRPSiblingRecordRound p x)) = x ∧
    ffDRPSiblingRecordRound p (ffDRPSiblingWrite p (L p (g p) true x)) = x := by
    unfold ffDRPSiblingRecordRound
    constructor
    · have hi : L p (g p) true (L p (g p) false (ffDRPSiblingWrite p x)) = ffDRPSiblingWrite p x :=
          ff_lateral_limit_inverse p (g p) false (ffDRPSiblingWrite p x)
      rw [hi]
      exact ff_outlet_rank_involutive p _ _ _ (writer_norm p)
    · unfold ffDRPSiblingWrite
      rw [ff_outlet_rank_involutive p _ _ _ (writer_norm p)]
      exact ff_lateral_limit_inverse p (g p) true x

theorem ff_drp_sibling_record_round_energy (p : N) (x : H p) :
    En p (ffDRPSiblingRecordRound p x) = En p x := by
    unfold ffDRPSiblingRecordRound ffDRPSiblingWrite
    rw [ff_lateral_limit_energy,← omegaHaarCompletion_pair_self,ff_outlet_rank_pair p _ _ _ _ (writer_norm p),
        omegaHaarCompletion_pair_self]

def ffDRPSiblingRemainder (p : N) (x : H p) : H p := D p x (S p (B p (w p) x) (w p))

private theorem rest_pair (p : N) (x : H p) :
    B p (w p) (ffDRPSiblingRemainder p x) = 𝟘 := by
    unfold ffDRPSiblingRemainder
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        ff_drp_sibling_precursor_unit,mul_one,add_neg_cancel]

private theorem rest_off (p : N) (a b : F) (c : Child (r248Arity (g p).arity)) (v : H p)
    (hv : P p (ffBufferRead (g p).node (g p).arity c) v = v) :
    B p v (ffDRPSiblingRemainder p (ffDRPSiblingState p a b)) = 𝟘 := by
    unfold ffDRPSiblingRemainder
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        precursor_off p c v hv,source_off p a b c v hv,mul_zero,neg_zero,zero_add]

private theorem rest_fixed (p : N) (a b : F) :
    ffDRPSiblingRecordRound p (ffDRPSiblingRemainder p (ffDRPSiblingState p a b)) =
      ffDRPSiblingRemainder p (ffDRPSiblingState p a b) := by
    let x := ffDRPSiblingRemainder p (ffDRPSiblingState p a b)
    unfold ffDRPSiblingRecordRound ffDRPSiblingWrite
    rw [ff_outlet_rank_pass p _ _ _
        (by rw [omegaHaarCompletion_pair_difference_left,rest_pair,
          rest_off p a b (g p).out _ (out_fixed p o),neg_zero,zero_add])]
    exact ff_lateral_limit_off_bank p (g p) false x (fun j => ⟨
        rest_off p a b (g p).out _ (out_fixed p j),rest_off p a b (g p).inlet _ (in_fixed p j)⟩)

private theorem swap_first (p : N) :
    ffDRPSiblingRecordRound p (w p) = X p (g p) (s o) := by
    unfold ffDRPSiblingRecordRound ffDRPSiblingWrite
    rw [ff_outlet_matched_swap p _ _ _ (by rw [ff_drp_sibling_precursor_unit,one_mul]) (prec_out p o)]
    exact (ff_lateral_limit_arrows p (g p) o).2.1

theorem ff_drp_sibling_record_wanders (p : N) (j : TreeN) :
    ffDRPSiblingRecordRound p (X p (g p) (s j)) = X p (g p) (s (s j)) := by
    unfold ffDRPSiblingRecordRound ffDRPSiblingWrite
    have hn : o ≠ s j := by intro h; cases h
    rw [ff_outlet_rank_pass p _ _ _ (by
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm p (w p) (X p (g p) (s j)),
        prec_out,out_orth p _ _ hn,neg_zero,zero_add])]
    exact (ff_lateral_limit_arrows p (g p) (s j)).2.1

private theorem round_add (p : N) (x y : H p) :
    ffDRPSiblingRecordRound p (A p x y) = A p (ffDRPSiblingRecordRound p x) (ffDRPSiblingRecordRound p y) := by
    unfold ffDRPSiblingRecordRound ffDRPSiblingWrite
    rw [ff_outlet_rank_add,ff_lateral_limit_add]

private theorem round_scale (p : N) (c : F) (x : H p) :
    ffDRPSiblingRecordRound p (S p c x) = S p c (ffDRPSiblingRecordRound p x) := by
    unfold ffDRPSiblingRecordRound ffDRPSiblingWrite
    rw [ff_outlet_rank_scale,ff_lateral_limit_scale]

theorem ff_drp_sibling_record_orbit (p : N) (a b : F) (n : TreeN) :
    let x := ffDRPSiblingState p a b
    cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n) x =
      A p (ffDRPSiblingRemainder p x) (S p (B p (w p) x) (X p (g p) (s n))) := by
    dsimp only
    induction n with
    | nil =>
        let x := ffDRPSiblingState p a b
        have h : A p (ffDRPSiblingRemainder p x) (S p (B p (w p) x) (w p)) = x := by
            apply omegaHaarCompletion_pair_ext p
            intro z
            rw [omegaHaarCompletion_pair_add_right,ffDRPSiblingRemainder,
                omegaHaarCompletion_pair_difference_right,add_assoc,neg_add_cancel,add_zero]
        change ffDRPSiblingRecordRound p x = _
        conv => lhs; rw [← h]
        rw [round_add,round_scale,rest_fixed,swap_first]
        rfl
    | cons hd n ih =>
        cases hd
        change ffDRPSiblingRecordRound p (cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n)
            (ffDRPSiblingState p a b)) = _
        rw [ih,round_add,round_scale,rest_fixed,ff_drp_sibling_record_wanders]
        rfl

private theorem rest_dark (p : N) (a b : F) :
    P p (ffDRPSiblingRecordCut p) (ffDRPSiblingRemainder p (ffDRPSiblingState p a b)) = Z p := by
    have hp : P p (ffDRPSiblingRecordCut p) (w p) = Z p := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_zero_right,← omegaHaarCompletion_reminimize_selfAdjoint]
        exact precursor_off p (g p).out _ (omegaHaarCompletion_reminimize_idem p _ z)
    unfold ffDRPSiblingRemainder
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        ff_drp_sibling_source_record_dark,hp,omegaHaarCompletion_scale_zeroVector,p3gp_difference_zero_right]

theorem ff_drp_sibling_fixed_record (p : N) (a b : F) (n : TreeN) :
    let x := ffDRPSiblingState p a b
    let c := B p (w p) x
    P p (ffDRPSiblingRecordCut p) (cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n) x) =
      S p c (X p (g p) (s n)) := by
    dsimp only
    rw [ff_drp_sibling_record_orbit,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        rest_dark,out_fixed,omegaHaarCompletion_zero_add]

theorem ff_drp_sibling_record_never_returns (p : N) (b : Bool) (n : TreeN) :
    P p (ffDRPSiblingCut p b) (X p (g p) (s n)) = Z p :=
    other_dark p _ (home_cone p b) (g p).out _ (out_fixed p (s n))

theorem ff_drp_sibling_fixed_record_energy (p : N) (a b : F) (n : TreeN) :
    let x := ffDRPSiblingState p a b
    let c := B p (w p) x
    En p (P p (ffDRPSiblingRecordCut p) (cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n) x)) = c*c := by
    dsimp only
    rw [ff_drp_sibling_fixed_record,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,
        out_unit,mul_one]

theorem ff_drp_sibling_no_later_write (p : N) (a b : F) (n : TreeN) :
    let x := ffDRPSiblingState p a b
    ffDRPSiblingWrite p (cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n) x) =
        cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n) x := by
    dsimp only
    rw [ff_drp_sibling_record_orbit]
    unfold ffDRPSiblingWrite
    apply ff_outlet_rank_pass
    have hn : o ≠ s n := by intro h; cases h
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_left,rest_pair,
        rest_off p a b (g p).out _ (out_fixed p o),neg_zero,zero_add,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm p (w p) (X p (g p) (s n)),
        prec_out,out_orth p _ _ hn,
        neg_zero,zero_add,zero_add,mul_zero]

theorem ff_drp_sibling_first_bin_later_dark (p : N) (a b : F) (n : TreeN) :
    B p (X p (g p) (s o))
        (cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s (s n)) (ffDRPSiblingState p a b)) = 𝟘 := by
    have hn : s o ≠ s (s n) := fun h => (by cases TreeN.succ_injective h)
    rw [ff_drp_sibling_record_orbit,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,rest_off p a b (g p).out _ (out_fixed p (s o)),
        out_orth p _ _ hn,mul_zero,zero_add]

theorem ff_drp_sibling_persistent_dark_bright (p : N) (n : TreeN) :
    let a := ffDRPSiblingMatchA
    let b := ffDRPSiblingMatchB
    let read := fun x => En p (P p (ffDRPSiblingRecordCut p)
        (cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n) x))
    read (ffDRPSiblingState p a b) = 𝟘 ∧
      read (ffDRPSiblingState p a (-b)) = (omegaRealTwo*(b*a))*(omegaRealTwo*(b*a)) ∧
      (omegaRealTwo*(b*a))*(omegaRealTwo*(b*a)) ≠ 𝟘 := by
    dsimp only
    rw [ff_drp_sibling_fixed_record_energy,ff_drp_sibling_fixed_record_energy,
        ff_drp_sibling_precursor_amplitude,ff_drp_sibling_precursor_amplitude]
    have hd := ff_drp_sibling_balanced_dark_bright p
    dsimp only at hd
    rw [ff_drp_sibling_home_energy,ff_drp_sibling_home_energy] at hd
    refine ⟨hd.1,hd.2,?_⟩
    have h : ffDRPSiblingMatchB*ffDRPSiblingMatchA ≠ 𝟘 :=
       TreeR.mul_ne_zero' ff_drp_sibling_match_nonzero.2 ff_drp_sibling_match_nonzero.1
    have hm : omegaRealTwo ≠ (𝟘 : F) := by
        intro hz
        have he : (((𝟙 : QStar)+(𝟙 : QStar))) = 𝟘 := by
            apply TreeR.ofQ_injective
            rw [TreeR.ofQ_zero,TreeR.ofQ_add,TreeR.ofQ_one]
            exact hz
        exact two_ne_zero' he
    have hn := TreeR.mul_ne_zero' hm h
    exact TreeR.mul_ne_zero' hn hn

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_sibling_precursor_unit
#print axioms LocalStar.Rootless.ff_drp_sibling_precursor_amplitude
#print axioms LocalStar.Rootless.ff_drp_sibling_source_record_dark
#print axioms LocalStar.Rootless.ff_drp_sibling_record_round_reversible
#print axioms LocalStar.Rootless.ff_drp_sibling_record_round_energy
#print axioms LocalStar.Rootless.ff_drp_sibling_record_wanders
#print axioms LocalStar.Rootless.ff_drp_sibling_record_orbit
#print axioms LocalStar.Rootless.ff_drp_sibling_fixed_record
#print axioms LocalStar.Rootless.ff_drp_sibling_record_never_returns
#print axioms LocalStar.Rootless.ff_drp_sibling_fixed_record_energy
#print axioms LocalStar.Rootless.ff_drp_sibling_persistent_dark_bright
#print axioms LocalStar.Rootless.ff_drp_sibling_no_later_write
#print axioms LocalStar.Rootless.ff_drp_sibling_first_bin_later_dark
