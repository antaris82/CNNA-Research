import Phase3_0201.FoilR249CrossingRange

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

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
local notation "W" => p3psWord

private theorem ff_pathword_scale_sub (p : N) (z : H p) (a b : F) :
    D p (S p a z) (S p b z) = S p (a + -b) z := by
    apply omegaHaarCompletion_pair_ext p
    intro t
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

theorem ff_r249_same_path_step_line (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (j : Child (r248Arity b)) (w : R248Word b) (x : H p) (s : F)
    (hx : P p (r249Base p b) x = S p s (r249Eta p b (j :: w))) :
    ∃ t : F, P p (r249Base p b) (R p (r249Deep p b d (j :: w)) x) =
        S p t (r249Eta p b (j :: w)) := by
    let q := r249Base p b
    let a := r249Deep p b d (j :: w)
    let l := r249CL b d (j :: w)
    let n := r249CN b d (j :: w)
    let z := r249Eta p b (j :: w)
    let v := C p q x
    let y := P p q (P p a v)
    let t := r249CK b (j :: w) * B p y z
    have hv : P p q v = Z p := by
        change P p q (D p x (P p q x)) = Z p
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have hmid := ff_r249_middle_contains_crossing p q a l n
        (r249C_path_poly p b d (TreeN.le_of_lt hlt) j w) (r249C_normalizes b d hlt j w) v hv
    have hy : y = S p t z := hmid.symm.trans (r249C_path_rank_one p b d hlt j w y)
    have hAz : P p q (P p a z) = S p l z := by
        have h := r249_eta_eigen p b d (TreeN.le_of_lt hlt) (j :: w)
        unfold omegaHaarAngle at h
        rw [r249_eta_fixed p b (j :: w)] at h
        exact h
    have hP : P p q (P p a x) = S p (s*l+t) z := by
        calc
            _ = P p q (P p a (omegaHaarCompletion_add p (P p q x) v)) := by
                rw [omegaHaarCompletion_residual_decompose]
            _ = omegaHaarCompletion_add p (P p q (P p a (P p q x))) y := by
                rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add]
            _ = _ := by
                rw [hx,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
                    hAz,hy,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_add_scalar]
    refine ⟨omegaRealTwo*(s*l+t) + -s,?_⟩
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        hP,hx,omegaHaarCompletion_scale_mul,ff_pathword_scale_sub]

theorem ff_r249_same_path_word_line (p : N) (b : TreeN)
    (j : Child (r248Arity b)) (w : R248Word b) (ds : List TreeN)
    (hds : ∀ d ∈ ds, TreeN.PathLT b d)
    (x : H p) (s : F) (hx : P p (r249Base p b) x = S p s (r249Eta p b (j :: w))) :
    ∃ t : F, P p (r249Base p b) (W p (ds.map (fun d => r249Deep p b d (j :: w))) x) =
        S p t (r249Eta p b (j :: w)) := by
    induction ds generalizing x s with
    | nil => exact ⟨s,hx⟩
    | cons d ds ih =>
        have hd := hds d (List.Mem.head _)
        obtain ⟨t,ht⟩ := ff_r249_same_path_step_line p b d hd j w x s hx
        exact ih (fun a ha => hds a (List.Mem.tail d ha)) (R p (r249Deep p b d (j :: w)) x) t ht

theorem ff_r249_pathword_rebase (p t : N) (cs : List OmegaHaarAnchorIndex) (x : H p) :
    omegaHaarCompletion_rebase p t (W p cs x) = W t cs (omegaHaarCompletion_rebase p t x) := by
    induction cs generalizing x with
    | nil => rfl
    | cons a cs ih =>
        change omegaHaarCompletion_rebase p t (W p cs (R p a x)) =
            W t cs (R t a (omegaHaarCompletion_rebase p t x))
        rw [ih,omegaHaarCompletion_reflection_rebase]

theorem ff_r249_same_path_dark_word_rebased (p t : N) (b : TreeN)
    (j : Child (r248Arity b)) (w : R248Word b) (ds : List TreeN)
    (hds : ∀ d ∈ ds, TreeN.PathLT b d) (x : H p) (hx : P p (r249Base t b) x = Z p) :
    ∃ s : F, P p (r249Base t b) (W p (ds.map (fun d => r249Deep t b d (j :: w))) x) =
        S p s (omegaHaarCompletion_rebase t p (r249Eta t b (j :: w))) := by
    let y := omegaHaarCompletion_rebase p t x
    have hy : P t (r249Base t b) y = S t 𝟘 (r249Eta t b (j :: w)) := by
        rw [← omegaHaarCompletion_reminimize_rebase p t (r249Base t b) x,hx,
            r252_rebase_zero,omegaHaarCompletion_scale_zero]
    obtain ⟨s,hs⟩ := ff_r249_same_path_word_line t b j w ds hds y 𝟘 hy
    refine ⟨s,?_⟩
    have he := congrArg (omegaHaarCompletion_rebase t p) hs
    rw [omegaHaarCompletion_reminimize_rebase,ff_r249_pathword_rebase,
        omegaHaarCompletion_rebase_scale,omegaHaarCompletion_rebase_comp,
        omegaHaarCompletion_rebase_id] at he
    exact he

theorem ff_r249_same_path_feeder_line (g : FFLateralSite) (b : TreeN)
    (c : Child (r248Arity b)) (j : Child (r248Arity g.arity)) (w : R248Word g.arity)
    (ds : List TreeN) (hds : ∀ d ∈ ds, TreeN.PathLT g.arity d) (u v : List OmegaHaarAnchorIndex)
    (hu : ∀ a, InL a u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a)
    (hv : ∀ a, InL a v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    let q := ffPhaseOutput g
    let cs := ds.map (fun d => r249Deep q.root g.arity d (j :: w))
    ∃ z : H p, ∀ side : Bool, ∃ t : F,
        P p q (W p v (W p cs (W p u (ffFoilFeederMirror g b c side)))) = S p t z := by
    dsimp only
    let p := ffFoilFeederAnchor g
    let q := ffPhaseOutput g
    let cs := ds.map (fun d => r249Deep q.root g.arity d (j :: w))
    let z := omegaHaarCompletion_rebase q.root p (r249Eta q.root g.arity (j :: w))
    refine ⟨W p v z,?_⟩
    intro side
    let x := ffFoilFeederMirror g b c side
    have hx : P p q x = Z p := ff_foil_feeder_chart_dark g b c 𝟙 (if side then -𝟙 else 𝟙)
    have hxu : P p q (W p u x) = Z p := by
        rw [ff_foil_primitive_word_commutes p q u hu,hx,p3ps_word_zero]
    obtain ⟨t,ht⟩ := ff_r249_same_path_dark_word_rebased p q.root g.arity j w ds hds (W p u x) hxu
    refine ⟨t,?_⟩
    change P p q (W p cs (W p u x)) = S p t z at ht
    change P p q (W p v (W p cs (W p u x))) = S p t (W p v z)
    rw [ff_foil_primitive_word_commutes p q v hv,ht]
    exact ff_run_scale p v t z

theorem ff_r249_same_path_feeder_no_exact (g : FFLateralSite) (b : TreeN)
    (c : Child (r248Arity b)) (j : Child (r248Arity g.arity)) (w : R248Word g.arity)
    (ds : List TreeN) (hds : ∀ d ∈ ds, TreeN.PathLT g.arity d) (u v : List OmegaHaarAnchorIndex)
    (hu : ∀ a, InL a u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a)
    (hv : ∀ a, InL a v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    let cs := ds.map (fun d => r249Deep (ffPhaseOutput g).root g.arity d (j :: w))
    ¬ (∀ side : Bool, W p v (W p cs (W p u (ffFoilFeederMirror g b c side))) =
        ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side)) := by
    dsimp only
    intro h
    let p := ffFoilFeederAnchor g
    obtain ⟨z,hz⟩ := ff_r249_same_path_feeder_line g b c j w ds hds u v hu hv
    have hk (side : Bool) : ∃ t : F, S p t z = ffDRPPacket p g o side := by
        obtain ⟨t,ht⟩ := hz side
        rw [h side,ff_foil_feeder_routes,ff_foil_feeder_packet_fixed] at ht
        exact ⟨t,ht.symm⟩
    obtain ⟨t,ht⟩ := hk false
    obtain ⟨r,hr⟩ := hk true
    exact ff_foil_packet_pair_not_one_line p g z t r ht hr

theorem ff_r249_same_path_feeder_readout_determinant (g : FFLateralSite) (b : TreeN)
    (c : Child (r248Arity b)) (j : Child (r248Arity g.arity)) (w : R248Word g.arity)
    (ds : List TreeN) (hds : ∀ d ∈ ds, TreeN.PathLT g.arity d) (u v : List OmegaHaarAnchorIndex)
    (hu : ∀ a, InL a u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a)
    (hv : ∀ a, InL a v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    let q := ffPhaseOutput g
    let cs := ds.map (fun d => r249Deep q.root g.arity d (j :: w))
    let x := fun side => P p q (W p v (W p cs (W p u (ffFoilFeederMirror g b c side))))
    let e := fun side => ffDRPPacket p g o side
    B p (e false) (x false) * B p (e true) (x true) =
        B p (e false) (x true) * B p (e true) (x false) := by
    dsimp only
    obtain ⟨z,hz⟩ := ff_r249_same_path_feeder_line g b c j w ds hds u v hu hv
    obtain ⟨t0,h0⟩ := hz false
    obtain ⟨t1,h1⟩ := hz true
    exact ff_r249_line_readout_determinant (ffFoilFeederAnchor g) z _ _ _ _ t0 t1 h0 h1

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_r249_same_path_step_line
#print axioms LocalStar.Rootless.ff_r249_same_path_word_line
#print axioms LocalStar.Rootless.ff_r249_pathword_rebase
#print axioms LocalStar.Rootless.ff_r249_same_path_dark_word_rebased

#print axioms LocalStar.Rootless.ff_r249_same_path_feeder_line
#print axioms LocalStar.Rootless.ff_r249_same_path_feeder_no_exact

#print axioms LocalStar.Rootless.ff_r249_same_path_feeder_readout_determinant
