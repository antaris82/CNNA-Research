import Phase3_0201.FoilR249Crossing

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarAngle
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "C" => omegaHaarCompletion_residual
local notation "M" => r247Emid

theorem ff_r249_exterior_defect_pair (p : N) (q a : OmegaHaarAnchorIndex)
    (x : H p) (h : P p q x = x) :
    B p (C p q (P p a x)) (C p q (P p a x)) =
        B p x (D p (A p q a x) (A p q a (A p q a x))) := by
    let z := P p a x
    let c := C p q z
    have hc : B p z c = B p c c := by
        calc
            B p z c = B p (omegaHaarCompletion_add p (P p q z) c) c := by
                rw [omegaHaarCompletion_residual_decompose]
            _ = B p c c := by
                rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_reminimize_residual_pair_zero,zero_add]
    calc
        B p c c = B p z c := hc.symm
        _ = B p x (P p a c) := omegaHaarCompletion_reminimize_selfAdjoint p a x c
        _ = B p x (P p q (P p a c)) := by
            rw [← omegaHaarCompletion_reminimize_selfAdjoint p q x (P p a c),h]
        _ = _ := by
            have he : c = D p z (P p q z) := rfl
            rw [he,omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference]
            unfold omegaHaarAngle
            rw [h,omegaHaarCompletion_reminimize_idem p a x,
                omegaHaarCompletion_reminimize_idem p q z]

theorem ff_r249_exterior_defect_mid (p : N) (q a : OmegaHaarAnchorIndex)
    (l n : F) (x : H p) (h : P p q x = x) :
    B p x (M p q a l n x) = n * B p (C p q (P p a x)) (C p q (P p a x)) := by
    rw [ff_r249_exterior_defect_pair p q a x h]
    unfold r247Emid r247Quad
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
        zero_mul,zero_add,neg_mul]
    rw [left_distrib,mul_neg]

theorem ff_r249_middle_contains_crossing (p : N) (q a : OmegaHaarAnchorIndex) (l n : F)
    (hp : ∀ X : R174Vector p, r228AnglePoly p q a l X = Z p)
    (hn : n*((𝟙 + -l)*l) = 𝟙)
    (x : H p) (hx : P p q x = Z p) :
    M p q a l n (P p q (P p a x)) = P p q (P p a x) := by
    let y := P p q (P p a x)
    let e := M p q a l n y
    let v := D p y e
    have hv : P p q v = v := by
        unfold v
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
            r247C_Emid_fixed p q a l n y]
    have hm : M p q a l n v = Z p := by
        have hDiff : M p q a l n v = D p e (M p q a l n e) := by
            apply omegaHaarCompletion_pair_ext p
            intro t
            rw [← r247C_Emid_selfAdjoint p q a l n t v,
                omegaHaarCompletion_pair_difference_right]
            change B p (M p q a l n t) y + -B p (M p q a l n t) e = _
            rw [r247C_Emid_selfAdjoint p q a l n t y,
                r247C_Emid_selfAdjoint p q a l n t e,omegaHaarCompletion_pair_difference_right]
        rw [hDiff,r247C_Emid_idem p q a l n hp hn y]
        exact (omegaHaarCompletion_difference_zero_iff p e e).mpr rfl
    have hne : n ≠ 𝟘 := by
        intro he
        rw [he,zero_mul] at hn
        exact TreeR.zero_ne_one hn
    have hB := ff_r249_exterior_defect_mid p q a l n v hv
    rw [hm,omegaHaarCompletion_pair_zero_right] at hB
    have hc : C p q (P p a v) = Z p := by
        apply (omegaHaarCompletion_pair_definite p _).mp
        exact TreeR.eq_of_not_not_eq (fun h => TreeR.mul_ne_zero' hne h hB.symm)
    have hfix : P p a v = P p q (P p a v) := (omegaHaarCompletion_difference_zero_iff p _ _).mp hc
    have hyv : B p y v = 𝟘 := by
        calc
            B p y v = B p (P p a x) (P p q v) := omegaHaarCompletion_reminimize_selfAdjoint p q _ _
            _ = B p x (P p a v) := by rw [hv,omegaHaarCompletion_reminimize_selfAdjoint]
            _ = B p (P p q x) (P p a v) := (congrArg (B p x) hfix).trans
                (omegaHaarCompletion_reminimize_selfAdjoint p q x (P p a v)).symm
            _ = 𝟘 := by rw [hx,omegaHaarCompletion_pair_zero_left]
    have hev : B p e v = 𝟘 := by
        rw [r247C_Emid_selfAdjoint p q a l n y v,hm,omegaHaarCompletion_pair_zero_right]
    have hz : v = Z p := (omegaHaarCompletion_pair_definite p v).mp (by
        change B p (D p y e) v = 𝟘
        rw [omegaHaarCompletion_pair_difference_left,hyv,hev,neg_zero,add_zero])
    exact ((omegaHaarCompletion_difference_zero_iff p y e).mp hz).symm

theorem ff_r249_descendant_crossing_line (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (j : Child (r248Arity b)) (w : R248Word b) :
    ffFoilCrossingOneLine p (r249Base p b) (r249Deep p b d (j :: w)) := by
    let q := r249Base p b
    let a := r249Deep p b d (j :: w)
    let l := r249CL b d (j :: w)
    let n := r249CN b d (j :: w)
    let z := r249Eta p b (j :: w)
    refine ⟨z,?_⟩
    intro x hx
    let y := P p q (P p a x)
    have hy := ff_r249_middle_contains_crossing p q a l n
        (r249C_path_poly p b d (TreeN.le_of_lt hlt) j w) (r249C_normalizes b d hlt j w) x hx
    have hline : y = S p (r249CK b (j :: w) * B p y z) z :=
        hy.symm.trans (r249C_path_rank_one p b d hlt j w y)
    refine ⟨omegaRealTwo * (r249CK b (j :: w) * B p y z),?_⟩
    have hproj : P p q (R p a x) = S p omegaRealTwo y := by
        unfold omegaHaarCompletion_reflection
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hx]
        apply omegaHaarCompletion_pair_ext p
        intro t
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    rw [hproj,← omegaHaarCompletion_scale_mul]
    exact congrArg (S p omegaRealTwo) hline

theorem ff_r249_descendant_crossing_line_rebase (p t : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (j : Child (r248Arity b)) (w : R248Word b) :
    ffFoilCrossingOneLine p (r249Base t b) (r249Deep t b d (j :: w)) := by
    let q := r249Base t b
    let a := r249Deep t b d (j :: w)
    obtain ⟨z,hz⟩ := ff_r249_descendant_crossing_line t b d hlt j w
    refine ⟨omegaHaarCompletion_rebase t p z,?_⟩
    intro x hx
    let y := omegaHaarCompletion_rebase p t x
    have hy : P t q y = Z t := by
        rw [← omegaHaarCompletion_reminimize_rebase p t q x,hx,r252_rebase_zero]
    obtain ⟨c,hc⟩ := hz y hy
    have hh := congrArg (omegaHaarCompletion_rebase t p) hc
    rw [omegaHaarCompletion_rebase_scale,omegaHaarCompletion_reminimize_rebase t p q,
        omegaHaarCompletion_reflection_rebase t p a,omegaHaarCompletion_rebase_comp,
        omegaHaarCompletion_rebase_id] at hh
    exact ⟨c,hh⟩

local notation "W" => p3psWord

theorem ff_r249_descendant_feeder_visible_line (g : FFLateralSite) (b d : TreeN)
    (hlt : TreeN.PathLT g.arity d) (c : Child (r248Arity b))
    (j : Child (r248Arity g.arity)) (w : R248Word g.arity) (u v : List OmegaHaarAnchorIndex)
    (hu : ∀ a, InL a u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a)
    (hv : ∀ a, InL a v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    let q := ffPhaseOutput g
    let a := r249Deep q.root g.arity d (j :: w)
    ∃ z : H p, ∀ side : Bool, ∃ t : F,
        P p q (W p v (R p a (W p u (ffFoilFeederMirror g b c side)))) = S p t z :=
    ff_foil_feeder_single_crossing_line g b c u v
        (r249Deep (ffPhaseOutput g).root g.arity d (j :: w)) hu hv
        (ff_r249_descendant_crossing_line_rebase (ffFoilFeederAnchor g)
            (ffPhaseOutput g).root g.arity d hlt j w)

theorem ff_r249_line_readout_determinant (p : N) (z x0 x1 e0 e1 : H p) (t0 t1 : F)
    (h0 : x0 = S p t0 z) (h1 : x1 = S p t1 z) :
    B p e0 x0 * B p e1 x1 = B p e0 x1 * B p e1 x0 := by
    rw [h0,h1,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
    let a := PE.var o
    let b := PE.var TreeN.one
    let c := PE.var (TreeN.succ TreeN.one)
    let d := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have cert : polyCheck ((a*c)*(b*d)) ((b*c)*(a*d)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [t0,t1,B p e0 z,B p e1 z]) cert

theorem ff_r249_descendant_feeder_readout_determinant (g : FFLateralSite) (b d : TreeN)
    (hlt : TreeN.PathLT g.arity d) (c : Child (r248Arity b))
    (j : Child (r248Arity g.arity)) (w : R248Word g.arity) (u v : List OmegaHaarAnchorIndex)
    (hu : ∀ a, InL a u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a)
    (hv : ∀ a, InL a v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    let q := ffPhaseOutput g
    let a := r249Deep q.root g.arity d (j :: w)
    let x := fun side => P p q (W p v (R p a (W p u (ffFoilFeederMirror g b c side))))
    let e := fun side => ffDRPPacket p g o side
    B p (e false) (x false) * B p (e true) (x true) =
        B p (e false) (x true) * B p (e true) (x false) := by
    dsimp only
    obtain ⟨z,hz⟩ := ff_r249_descendant_feeder_visible_line g b d hlt c j w u v hu hv
    obtain ⟨t0,h0⟩ := hz false
    obtain ⟨t1,h1⟩ := hz true
    exact ff_r249_line_readout_determinant (ffFoilFeederAnchor g) z _ _ _ _ t0 t1 h0 h1

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_r249_exterior_defect_pair
#print axioms LocalStar.Rootless.ff_r249_exterior_defect_mid
#print axioms LocalStar.Rootless.ff_r249_middle_contains_crossing
#print axioms LocalStar.Rootless.ff_r249_descendant_crossing_line

#print axioms LocalStar.Rootless.ff_r249_descendant_crossing_line_rebase
#print axioms LocalStar.Rootless.ff_r249_descendant_feeder_visible_line

#print axioms LocalStar.Rootless.ff_r249_line_readout_determinant
#print axioms LocalStar.Rootless.ff_r249_descendant_feeder_readout_determinant
