import Phase3_0201.FoilFeederCrossingRank
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import Phase3_0178.GenesisMixedRecord
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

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
local notation "m" => (ofQ (eps (K := QStar) TreeN.one))
local notation "D" => omegaRealTwo

private theorem ff_r249_half_two : m * D = 𝟙 := by
    change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
    rw [← ofQ_add, ← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem ff_r249_half_ne_zero : m ≠ 𝟘 := by
    intro e
    have h := ff_r249_half_two
    rw [e, zero_mul] at h
    exact TreeR.zero_ne_one h

private theorem ff_r249_half_complement : 𝟙 + -m = m := by
    change ofQ (𝟙 : QStar) + -(ofQ (eps (K := QStar) TreeN.one)) = ofQ (eps (K := QStar) TreeN.one)
    rw [← ofQ_neg, ← ofQ_add]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem ff_r249_middle_coefficient (n x : F) :
    𝟘 + (n*x + (-n)*(x*x)) = n*((𝟙 + -x)*x) := by
    have cert : polyCheck
        (PE.zero + (PE.var o * PE.var TreeN.one + (-(PE.var o)) * (PE.var TreeN.one * PE.var TreeN.one)))
        (PE.var o * ((PE.one + -(PE.var TreeN.one)) * PE.var TreeN.one)) = true := by
        decide +kernel
    exact polyCheck_sound (ρ := lookup [n,x]) cert

theorem ff_r249_doubled_eigen (p : N) (q a : OmegaHaarAnchorIndex) (x : H p)
    (hq : P p q x = x) (h : S p D (P p q (P p a x)) = x) : A p q a x = S p m x := by
    have he := congrArg (S p m) h
    rw [omegaHaarCompletion_scale_mul, ff_r249_half_two, omegaHaarCompletion_scale_one] at he
    unfold omegaHaarAngle
    rw [hq]
    exact he

theorem ff_r249_half_pair_obstruction (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x y : H p)
    (hx : A p (r249Base p b) (r249Deep p b d (c :: w)) x = S p m x)
    (hy : A p (r249Base p b) (r249Deep p b d (c :: w)) y = S p m y)
    (hxy : B p x y = 𝟘) (hxx : B p x x ≠ 𝟘) (hyy : B p y y ≠ 𝟘) : False := by
    let l := r249CL b d (c :: w)
    let n := r249CN b d (c :: w)
    let q := r249Base p b
    let a := r249Deep p b d (c :: w)
    let z := r249Eta p b (c :: w)
    let k := n*((𝟙 + -m)*m)
    have hn : n ≠ 𝟘 := by
        intro e
        have h : n*((𝟙 + -l)*l) = 𝟙 := r249C_normalizes b d hlt c w
        rw [e, zero_mul] at h
        exact TreeR.zero_ne_one h
    have hk : k ≠ 𝟘 := by
        dsimp only [k]
        rw [ff_r249_half_complement]
        exact TreeR.mul_ne_zero' hn (TreeR.mul_ne_zero' ff_r249_half_ne_zero ff_r249_half_ne_zero)
    have line : ∀ u : H p, A p q a u = S p m u → ∃ t : F, S p k u = S p t z := by
        intro u hu
        refine ⟨r249CK b (c :: w) * B p u z,?_⟩
        calc
            S p k u = r247Emid p q a l n u := by
                unfold r247Emid
                rw [r247_quad_on_eigen p q a 𝟘 n (-n) m u hu,ff_r249_middle_coefficient]
            _ = _ := r249C_path_rank_one p b d hlt c w u
    obtain ⟨t,ht⟩ := line x hx
    obtain ⟨r,hr⟩ := line y hy
    have htx := congrArg (B p x) ht
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at htx
    have hty := congrArg (B p y) ht
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p y x,hxy,mul_zero] at hty
    have hry := congrArg (B p y) hr
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at hry
    have htne : t ≠ 𝟘 := by
        intro e
        rw [e,zero_mul] at htx
        exact TreeR.mul_ne_zero' hk hxx htx
    have hzy : B p y z = 𝟘 :=
        TreeR.eq_of_not_not_eq (fun h => TreeR.mul_ne_zero' htne h hty.symm)
    rw [hzy,mul_zero] at hry
    exact TreeR.mul_ne_zero' hk hyy hry

theorem ff_r249_half_pair_obstruction_rebased (p t : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x y : H p)
    (hx : A p (r249Base t b) (r249Deep t b d (c :: w)) x = S p m x)
    (hy : A p (r249Base t b) (r249Deep t b d (c :: w)) y = S p m y)
    (hxy : B p x y = 𝟘) (hxx : B p x x ≠ 𝟘) (hyy : B p y y ≠ 𝟘) : False := by
    let re := omegaHaarCompletion_rebase p t
    have eig (u : H p) (h : A p (r249Base t b) (r249Deep t b d (c :: w)) u = S p m u) :
        A t (r249Base t b) (r249Deep t b d (c :: w)) (re u) = S t m (re u) := by
        have h' := congrArg (omegaHaarCompletion_rebase p t) h
        rw [omegaHaarAngle_rebase,omegaHaarCompletion_rebase_scale] at h'
        exact h'
    exact ff_r249_half_pair_obstruction t b d hlt c w (re x) (re y)
        (eig x hx) (eig y hy) ((r252_rebase_pair p t x y).trans hxy)
        (fun h => hxx ((r252_rebase_pair p t x x).symm.trans h))
        (fun h => hyy ((r252_rebase_pair p t y y).symm.trans h))

local notation "R" => omegaHaarCompletion_reflection
local notation "W" => p3psWord

theorem ff_r249_feeder_single_descendant_no_exact (g : FFLateralSite) (b d : TreeN)
    (hlt : TreeN.PathLT g.arity d) (c : Child (r248Arity b))
    (j : Child (r248Arity g.arity)) (w : R248Word g.arity)
    (u v : List OmegaHaarAnchorIndex)
    (hu : ∀ a, InL a u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a)
    (hv : ∀ a, InL a v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    let a := r249Deep (ffPhaseOutput g).root g.arity d (j :: w)
    ¬ (∀ side : Bool, W p v (R p a (W p u (ffFoilFeederMirror g b c side))) =
        ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side)) := by
    dsimp only
    intro h
    let p := ffFoilFeederAnchor g
    let q := ffPhaseOutput g
    let a := r249Deep q.root g.arity d (j :: w)
    let y := fun side => R p a (W p u (ffFoilFeederMirror g b c side))
    obtain ⟨he,hg⟩ := ff_foil_feeder_single_crossing_needs_two_midpoints g b c u v a hu hv h
    have eig (side : Bool) : A p (r249Base q.root g.arity) a (y side) = S p m (y side) :=
        ff_r249_doubled_eigen p q a (y side) (he side).1 (he side).2
    have hn : D ≠ 𝟘 := by
        intro e
        have hh := ff_r249_half_two
        rw [e,mul_zero] at hh
        exact TreeR.zero_ne_one hh
    have hf : B p (y false) (y false) = D := hg false false
    have ht : B p (y true) (y true) = D := hg true true
    have ho : B p (y false) (y true) = 𝟘 := hg false true
    exact ff_r249_half_pair_obstruction_rebased p q.root g.arity d hlt j w (y false) (y true)
        (eig false) (eig true) ho (fun e => hn (hf.symm.trans e)) (fun e => hn (ht.symm.trans e))

theorem ff_r249_feeder_foreign_no_exact (g : FFLateralSite) (b d : TreeN)
    (hlt : TreeN.PathLT g.arity d) (c : Child (r248Arity b))
    (u v : List OmegaHaarAnchorIndex)
    (hu : ∀ a, InL a u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a)
    (hv : ∀ a, InL a v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    ¬ (∀ side : Bool, W p v (R p (ffRecordForeign g d) (W p u (ffFoilFeederMirror g b c side))) =
        ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side)) :=
    ff_r249_feeder_single_descendant_no_exact g b d hlt c
        (Child.first (TreeN.zero_lt_succ (TreeN.succ g.arity))) [] u v hu hv

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_r249_doubled_eigen
#print axioms LocalStar.Rootless.ff_r249_half_pair_obstruction

#print axioms LocalStar.Rootless.ff_r249_half_pair_obstruction_rebased
#print axioms LocalStar.Rootless.ff_r249_feeder_single_descendant_no_exact
#print axioms LocalStar.Rootless.ff_r249_feeder_foreign_no_exact
