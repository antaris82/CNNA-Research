import Phase3_0104.MixedWitness
import Phase3_0104.BinaryAtoms
import Rootless_Global.G705HaarRegionalAlgebraNet

set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "P" => omegaHaarCompletion_reminimize
local notation "H" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_reflection
local notation "M" => p3daBinaryMode
local notation "A" => omegaHaarAngle
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "q" => (fun o j => r249Deep o TreeN.zero TreeN.one [c₀,j])
local notation "b" => (fun o => r249Base o TreeN.zero)
local notation "C" => omegaRealTwo

private theorem lateralChildNe : c₀ ≠ c₁ := by
    intro he
    have hh := congrArg Child.idx he
    exact TreeN.succ_ne_zero _ hh.symm

private theorem lateralBelow (o : OmegaNode TreeN.zero) (j : Child (r248Arity TreeN.zero)) :
    OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o [j]) (q o j).root := by
    exact (omegaSelectedCone_iff_suffix TreeN.zero o [j] [c₀,j]).mpr ⟨[c₀],rfl⟩

private theorem lateralDisjoint (o : OmegaNode TreeN.zero) :
    r185AnchorDisjoint (q o c₀) (q o c₁) := by
    intro e
    have hc (j : Child (r248Arity TreeN.zero)) (n : TreeN)
        (h : InL e (omegaSectorEdgeCut TreeN.zero (q o j).root (TreeN.succ (TreeN.succ (q o j).b)) n)) :
        OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o [j]) e.1 := by
        obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero _ _ _ e h
        exact omegaConfluentCone_trans _ _ _ (lateralBelow o j) ⟨ArityEmbedding.wordOmega w,(congrArg Prod.fst hw).symm⟩
    letI : Decidable (OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o [c₀]) e.1) :=
        omegaConeDecidable _ _
    by_cases h : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o [c₀]) e.1
    · exact Or.inr (fun n hn => r249C_sibling_disjoint o TreeN.zero c₀ c₁ [] lateralChildNe e.1 h (hc c₁ n hn))
    · exact Or.inl (fun n hn => h (hc c₀ n hn))

private theorem lateralZero (o : OmegaNode TreeN.zero) (x y : Child (r248Arity TreeN.zero)) (hn : x ≠ y) :
    P o (q o x) (M o [y]) = Z o := by
    apply r249_block_disjoint_zero o TreeN.zero TreeN.one [c₀,x] [y] _ (r249_amp_balanced _ _)
    intro v hv
    exact r249C_sibling_disjoint o TreeN.zero x y [] hn v
        (omegaConfluentCone_trans _ _ _ (lateralBelow o x) hv)

theorem cnnaLateralThreePair (o : OmegaNode TreeN.zero) :
    H o (M o [c₁]) (R o (q o c₁) (R o (b o) (R o (q o c₀) (M o [c₀])))) =
      C * (C * (C * H o (M o [c₁]) (A o (b o) (q o c₁) (A o (b o) (q o c₀) (M o [c₀]))))) := by
    let X := M o [c₀]
    let Y := M o [c₁]
    let u := q o c₀
    let v := q o c₁
    let p := b o
    have hx : P o v X = Z o := lateralZero o c₁ c₀ lateralChildNe.symm
    have hy : P o u Y = Z o := lateralZero o c₀ c₁ lateralChildNe
    have hX : P o p X = X := p3da_binary_mode_fixed o _
    have hY : P o p Y = Y := p3da_binary_mode_fixed o _
    have hXY : H o Y X = 𝟘 := p3da_binary_mode_orth o _ _ (by intro h; exact lateralChildNe.symm (List.cons.inj h).1)
    have h0 : H o Y (P o u X) = 𝟘 := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint o u Y X,hy,omegaHaarCompletion_pair_zero_left]
    have h1 : H o (P o v Y) X = 𝟘 := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint,hx,omegaHaarCompletion_pair_zero_right]
    have h2 : H o (P o v Y) (P o u X) = 𝟘 := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint,
            omegaHaarCompletion_reminimize_disjoint_zero o v u _ (r185AnchorDisjoint_symm _ _ (lateralDisjoint o)),
            omegaHaarCompletion_pair_zero_right]
    have h3 : H o (P o p (P o v Y)) X = 𝟘 := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint,hX,h1]
    have hc : H o Y (A o p v (A o p u X)) = H o (P o p (P o v Y)) (P o u X) := by
        unfold omegaHaarAngle
        rw [hX,omegaHaarCompletion_reminimize_idem,← omegaHaarCompletion_reminimize_selfAdjoint o p Y,
            hY,← omegaHaarCompletion_reminimize_selfAdjoint o v Y,
            ← omegaHaarCompletion_reminimize_selfAdjoint o p (P o v Y)]
    have hR : H o Y (R o p (R o u X)) = 𝟘 := by
        rw [omegaHaarCompletion_pair_reflection_right o p Y,
            ← omegaHaarCompletion_reminimize_selfAdjoint o p Y,hY,
            omegaHaarCompletion_pair_reflection_right o u Y,h0,hXY,mul_zero,neg_zero,add_zero]
        rw [mul_zero,neg_zero,add_zero]
    have hD : H o (P o v Y) (R o p (R o u X)) =
        C * (C * H o (P o p (P o v Y)) (P o u X)) := by
        rw [omegaHaarCompletion_pair_reflection_right o p (P o v Y),
            ← omegaHaarCompletion_reminimize_selfAdjoint o p (P o v Y)]
        rw [omegaHaarCompletion_pair_reflection_right o u (P o p (P o v Y)),
            omegaHaarCompletion_pair_reflection_right o u (P o v Y),h3,h2,h1,
            mul_zero,neg_zero,add_zero,add_zero]
        rw [neg_zero,add_zero]
    change H o Y (R o v (R o p (R o u X))) =
        C * (C * (C * H o Y (A o p v (A o p u X))))
    rw [omegaHaarCompletion_pair_reflection_right o v Y,
        ← omegaHaarCompletion_reminimize_selfAdjoint o v Y,hR,hD,hc,neg_zero,add_zero]

private theorem lateralNegativeEdge (o : OmegaNode TreeN.zero) :
    H o (M o [c₁]) (A o (b o) (q o c₁) (M o [])) =
      -TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) := by
    rw [cnnaMixedBinaryEdgeEntry o TreeN.one [] c₁, ← TreeR.ofQ_neg]
    apply congrArg TreeR.ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

private theorem lateralTwiceEps (n : TreeN) :
    C * TreeR.ofQ (eps (K := QStar) (TreeN.succ n)) = TreeR.ofQ (eps (K := QStar) n) := by
    rw [omegaRealTwo_mul_eq_add,← TreeR.ofQ_add,eps_succ_add]

theorem cnnaLateralThreeAmplitude (o : OmegaNode TreeN.zero) :
    H o (M o [c₁]) (R o (q o c₁) (R o (b o) (R o (q o c₀) (M o [c₀])))) =
      -TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) := by
    rw [cnnaLateralThreePair]
    let h := TreeR.ofQ (inv (𝟙+𝟙) : QStar)
    let e := TreeR.ofQ (r248CEnergy TreeN.zero TreeN.one)
    have hη : r249Eta o TreeN.zero [c₀,c₀] =
        omegaHaarCompletion_add o (S o h (M o [])) (M o [c₀]) := by
        rw [r249_eta_cons o TreeN.zero c₀ [c₀],r249_eta_cons o TreeN.zero c₀ []]
        change omegaHaarCompletion_add o
          (S o h (omegaHaarCompletion_add o (S o h (Z o)) (M o []))) (M o [c₀]) = _
        rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    have hA := r249_ancestor_action o TreeN.zero TreeN.one (TreeN.zero_le _) [] c₀ [c₀] _
        (r249_amp_balanced TreeN.zero c₀)
    change A o (b o) (q o c₀) (M o [c₀]) =
        S o (TreeR.ofQ (r249Coeff TreeN.zero (r249Amplitude TreeN.zero c₀) c₀ []) * e)
          (r249Eta o TreeN.zero [c₀,c₀]) at hA
    rw [r249_coeff_nil,r249_amp_selected,TreeR.ofQ_one,one_mul,hη,
        omegaHaarCompletion_scale_add] at hA
    have hz : A o (b o) (q o c₁) (M o [c₀]) = Z o := by
        unfold omegaHaarAngle
        rw [p3da_binary_mode_fixed, lateralZero o c₁ c₀ lateralChildNe.symm,omegaHaarCompletion_reminimize_zero]
    have hread :
        H o (M o [c₁]) (A o (b o) (q o c₁) (A o (b o) (q o c₀) (M o [c₀]))) =
          e * (h * H o (M o [c₁]) (A o (b o) (q o c₁) (M o []))) := by
        rw [hA]
        unfold omegaHaarAngle at hz ⊢
        simp only [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
          hz, omegaHaarCompletion_pair_zero_right,mul_zero,add_zero]
    rw [hread,lateralNegativeEdge]
    have he : e = TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one))) := by
        apply congrArg TreeR.ofQ
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    have hh : h = TreeR.ofQ (eps (K := QStar) TreeN.one) := by
        apply congrArg TreeR.ofQ
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    rw [he,hh,mul_neg,mul_neg,mul_neg,mul_neg,mul_neg]
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_mul,← eps_add,← eps_add]
    change -(C * (C * (C * TreeR.ofQ (eps (K := QStar)
        (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))) = _
    rw [lateralTwiceEps,lateralTwiceEps,lateralTwiceEps]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.cnnaLateralThreePair
#print axioms LocalStar.Rootless.cnnaLateralThreeAmplitude
