import AuxCovariance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_unit)

namespace CNNA.Radiative.DonorReload.AuxEcho

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "LE" => TreeN.PathLE

variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "hsite" => c.g.second
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "v" => c.g.first.node
local notation "L" => mode p g c.l
local notation "W" => ffLateralIn p hsite
local notation "Y" => ffLateralOut p hsite
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "U" => run p c b
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "Q" => SiblingCapture.recordCut c
local notation "X₀" => start p c b

set_option maxHeartbeats 120000
set_option maxRecDepth 4096

local notation "gE" => auxSite c
local notation "X" => ffLateralOut p gE
local notation "T" => ffLateralIn p gE
local notation "M" => mode p gE

private theorem in_out_orth (i j : TreeN) : B p (T i) (X j) = 𝟘 :=
    ff_buffer_arms_orthogonal p (gE).node (gE).arity (gE).inlet (gE).out
        (fun h => (gE).separate (congrArg Child.idx h.symm)) i j

private theorem in_unit (j : TreeN) : B p (T j) (T j) = 𝟙 :=
    (ff_buffer_arm_gram p (gE).node (gE).arity (gE).inlet).1 j

private theorem out_unit (j : TreeN) : B p (X j) (X j) = 𝟙 :=
    (ff_buffer_arm_gram p (gE).node (gE).arity (gE).out).1 j

private theorem in_ne (i j : TreeN) (h : i ≠ j) : B p (T i) (T j) = 𝟘 :=
    (ff_buffer_arm_gram p (gE).node (gE).arity (gE).inlet).2 i j h

private theorem out_ne (i j : TreeN) (h : i ≠ j) : B p (X i) (X j) = 𝟘 :=
    (ff_buffer_arm_gram p (gE).node (gE).arity (gE).out).2 i j h

def reflect (d : TreeN) (x : V p) := ffOutletRankReflection p 𝟙 (D p (X d) (T d)) x
def advance (d : TreeN) (x : V p) := ffLateralLimit p gE false (reflect p c d x)
def step (d : TreeN) (x : V p) := advance p c d (H x)
def experiment (d : TreeN) (x : V p) (t : TreeN) := UnaryPath.iterate (step p c b d) t x

theorem reflect_pair (d : TreeN) (x y : V p) : B p (reflect p c d x) (reflect p c d y) = B p x y := by
    apply ff_outlet_rank_pair
    apply ff_outlet_matched_reflection
    · rw [out_unit,one_mul]
    · rw [in_unit,out_unit]
    · exact in_out_orth p c d d

theorem advance_pair (d : TreeN) (x y : V p) : B p (advance p c d x) (advance p c d y) = B p x y := by
    rw [advance,advance,ff_lateral_limit_pair,reflect_pair]

theorem dark_fixed (d : TreeN) (x : V p) (hx : Dark p c x) : advance p c d x = x := by
    have h : reflect p c d x = x := by
        apply ff_outlet_rank_pass
        rw [omegaHaarCompletion_pair_difference_left]
        change B p (M (gE).out d) x + -B p (M (gE).inlet d) x = 𝟘
        rw [hx,hx,neg_zero,add_zero]
    rw [advance,h]
    exact ff_lateral_limit_off_bank p gE false x (fun j => ⟨hx _ _,hx _ _⟩)

theorem step_mode (d : TreeN) (x : V p) (hx : Dark p c x) (w : Child (r248Arity (gE).arity)) (j : TreeN) :
    step p c b d (A p x (M w j)) = A p (H x) (advance p c d (M w j)) := by
    unfold step
    rw [next_extra,advance,reflect,ff_outlet_rank_add,ff_lateral_limit_add]
    change A p (advance p c d (H x)) (advance p c d (M w j)) = _
    rw [dark_fixed p c d]
    intro w j
    rw [next_aux_read]
    exact hx w j

theorem step_out (d : TreeN) (x : V p) (hx : Dark p c x) (j : TreeN) :
    step p c b d (A p x (X j)) = A p (H x) (advance p c d (X j)) :=
    step_mode p c b d x hx (gE).out j

theorem step_in (d : TreeN) (x : V p) (hx : Dark p c x) (j : TreeN) :
    step p c b d (A p x (T j)) = A p (H x) (advance p c d (T j)) :=
    step_mode p c b d x hx (gE).inlet j

theorem outward_step (d j : TreeN) (h : j ≠ d) : advance p c d (X j) = X (s j) := by
    have he : reflect p c d (X j) = X j := by
        apply ff_outlet_rank_pass
        rw [omegaHaarCompletion_pair_difference_left,out_ne p c d j (Ne.symm h),in_out_orth p c d j,neg_zero,add_zero]
    rw [advance,he]
    exact (ff_lateral_limit_arrows p gE j).2.1

theorem bounce_step (d : TreeN) : advance p c (s d) (X (s d)) = T d := by
    have he : reflect p c (s d) (X (s d)) = T (s d) :=
        ff_outlet_matched_swap p 𝟙 _ _ (by rw [out_unit,one_mul]) (in_out_orth p c _ _)
    rw [advance,he]
    exact (ff_lateral_limit_arrows p gE d).2.2.1

theorem return_step (d j : TreeN) (h : s j ≠ d) : advance p c d (T (s j)) = T j := by
    have he : reflect p c d (T (s j)) = T (s j) := by
        apply ff_outlet_rank_pass
        rw [omegaHaarCompletion_pair_difference_left,
            (omegaHaarCompletion_pair_comm _ _ _).trans (in_out_orth p c _ _),
            in_ne p c d (s j) (Ne.symm h),neg_zero,add_zero]
    rw [advance,he]
    exact (ff_lateral_limit_arrows p gE j).2.2.1

theorem outward (d : TreeN) {t : TreeN} (ht : LE t d) :
    experiment p c b d (A p X₀ (X o)) t = A p (U X₀ t) (X t) := by
    induction t with
    | nil => rfl
    | cons z t ih =>
        cases z
        change step p c b d (experiment p c b d (A p X₀ (X o)) t) = _
        have hp := TreeN.lt_of_succ_le ht
        rw [ih (TreeN.le_of_lt hp),step_out p c b d _ (run_dark p c b X₀ (start_dark p c b) t),
            outward_step p c d t (fun h => TreeN.lt_irrefl _ (h ▸ hp))]
        rfl

theorem returning (d : TreeN) {t j : TreeN} (h : t+j=d) :
    experiment p c b (s d) (A p X₀ (X o)) (s (s d)+t) = A p (U X₀ (s (s d)+t)) (T j) := by
    induction t generalizing j with
    | nil =>
        change o+j=d at h
        rw [TreeN.zero_add] at h
        subst j
        change experiment p c b (s d) (A p X₀ (X o)) (s (s d)+o) = _
        rw [TreeN.add_zero]
        change step p c b (s d) (experiment p c b (s d) (A p X₀ (X o)) (s d)) = _
        rw [outward p c b (s d) (TreeN.le_refl _),
            step_out p c b (s d) _ (run_dark p c b X₀ (start_dark p c b) _),bounce_step]
        change _ = A p (U X₀ (s (s d)+o)) (T d)
        rw [TreeN.add_zero]
        rfl
    | cons z t ih =>
        cases z
        have he : t+s j=d := by rw [TreeN.add_succ,← TreeN.succ_add]; exact h
        have hn : s j ≠ s d := by
            intro e
            have e' := (List.cons.inj e).2
            have hl := TreeN.le_add (s j) t
            rw [TreeN.add_comm,he] at hl
            exact TreeN.not_lt_of_le hl (e' ▸ TreeN.lt_succ_self j)
        change experiment p c b (s d) (A p X₀ (X o)) (s (s d)+s t) = _
        rw [TreeN.add_succ]
        change step p c b (s d) (experiment p c b (s d) (A p X₀ (X o)) (s (s d)+t)) = _
        rw [ih he,step_in p c b (s d) _ (run_dark p c b X₀ (start_dark p c b) _),return_step p c _ _ hn]
        change _ = A p (U X₀ (s (s d)+s t)) (T j)
        rw [TreeN.add_succ]
        rfl

theorem no_early_echo (d : TreeN) {t : TreeN} (ht : LE t (s d)) :
    B p (T o) (experiment p c b (s d) (A p X₀ (X o)) t) = 𝟘 := by
    rw [outward p c b _ ht,omegaHaarCompletion_pair_add_right,in_out_orth p c]
    exact (add_zero _).trans (run_dark p c b X₀ (start_dark p c b) t (gE).inlet o)

theorem return_read (d : TreeN) {t j : TreeN} (h : t+j=d) :
    B p (T o) (experiment p c b (s d) (A p X₀ (X o)) (s (s d)+t)) = if j=o then 𝟙 else 𝟘 := by
    rw [returning p c b d h,omegaHaarCompletion_pair_add_right]
    have he : B p (T o) (U X₀ (s (s d)+t)) = 𝟘 := run_dark p c b X₀ (start_dark p c b) _ (gE).inlet o
    rw [he,zero_add]
    split
    · rename_i h
      rw [h,in_unit]
    · rename_i h
      exact in_ne p c o j (Ne.symm h)

theorem echo_at_roundtrip (d : TreeN) :
    B p (T o) (experiment p c b (s d) (A p X₀ (X o)) (s d+s d)) = 𝟙 := by
    have h := return_read p c b d (show d+o=d from TreeN.add_zero _)
    have eq : s (s d)+d = s d+s d := by rw [TreeN.succ_add (s d) d,TreeN.add_succ (s d) d]
    rw [show (if o=o then (𝟙 : F) else 𝟘) = 𝟙 from rfl,eq] at h
    exact h

theorem pilot_cost : E p (A p X₀ (X o)) = E p X₀+𝟙 := by
    have h : B p (X o) X₀ = 𝟘 := start_dark p c b (gE).out o
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,(omegaHaarCompletion_pair_comm p X₀ (X o)),h,out_unit,add_zero,zero_add,omegaHaarCompletion_pair_self]

theorem experiment_energy (d : TreeN) (x : V p) (t : TreeN) : E p (experiment p c b d x t) = E p x := by
    induction t with
    | nil => rfl
    | cons z t ih =>
        cases z
        change E p (advance p c d (H (experiment p c b d x t))) = _
        rw [← omegaHaarCompletion_pair_self,advance_pair,omegaHaarCompletion_pair_self,next_energy,ih]

theorem outward_source (d : TreeN) {t : TreeN} (ht : LE t d)
    (w : Child (r248Arity (g).arity)) (i : TreeN) :
    B p (mode p g w i) (experiment p c b d (A p X₀ (X o)) t) = B p (mode p g w i) (U X₀ t) := by
    have hz : B p (mode p g w i) (X t) = 𝟘 := source_orth p c w (gE).out i t
    rw [outward p c b d ht,omegaHaarCompletion_pair_add_right,hz,add_zero]

theorem return_source (d : TreeN) {t j : TreeN} (h : t+j=d)
    (w : Child (r248Arity (g).arity)) (i : TreeN) :
    B p (mode p g w i) (experiment p c b (s d) (A p X₀ (X o)) (s (s d)+t)) = B p (mode p g w i) (U X₀ (s (s d)+t)) := by
    have hz : B p (mode p g w i) (T j) = 𝟘 := source_orth p c w (gE).inlet i j
    rw [returning p c b d h,omegaHaarCompletion_pair_add_right,hz,add_zero]

theorem outward_record (d : TreeN) {t : TreeN} (ht : LE t d)
    (j : TreeN) :
    B p (R j) (P p Q (experiment p c b d (A p X₀ (X o)) t)) = B p (R j) (P p Q (U X₀ t)) := by
    have hz : B p (R j) (X t) = 𝟘 := record_orth p c (gR).out (gE).out j t
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,SiblingCapture.regional_mode,
        outward p c b d ht,omegaHaarCompletion_pair_add_right,hz,add_zero,
        ← omegaHaarCompletion_reminimize_selfAdjoint,SiblingCapture.regional_mode]

theorem return_record (d : TreeN) {t j : TreeN} (h : t+j=d) (k : TreeN) :
    B p (R k) (P p Q (experiment p c b (s d) (A p X₀ (X o)) (s (s d)+t))) = B p (R k) (P p Q (U X₀ (s (s d)+t))) := by
    have hz : B p (R k) (T j) = 𝟘 := record_orth p c (gR).out (gE).inlet k j
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,SiblingCapture.regional_mode,
        returning p c b d h,omegaHaarCompletion_pair_add_right,hz,add_zero,
        ← omegaHaarCompletion_reminimize_selfAdjoint,SiblingCapture.regional_mode]


theorem coupled_funded_tags (d : TreeN) (h : LE (s (s (s o))) (s d)) :
    let z := A p X₀ (X o)
    let K := experiment p c b (s d) z
    B p (W o) z = 𝟙 ∧ B p (W (s o)) z = -𝟙 ∧
    slot p c.toPorts (K (s o)) = 𝟙 ∧
    slot p c.toPorts (K (s (s o))) = -𝟙 ∧
    𝟘 < B p (R (s o)) (P p Q (K (s (s o)))) ∧
    B p (R (s o)) (P p Q (K (s (s (s o))))) < 𝟘 ∧
    B p (T o) (K (s d+s d)) = 𝟙 ∧
    E p (K (s d+s d)) = E p X₀+𝟙 := by
    dsimp only
    have hh := start_reads p c b
    dsimp only at hh
    have h23 : LE (s (s o)) (s (s (s o))) := TreeN.le_of_lt (TreeN.lt_succ_self _)
    have h12 : LE (s o) (s (s o)) := TreeN.le_of_lt (TreeN.lt_succ_self _)
    have h2 := TreeN.le_trans h23 h
    have h1 := TreeN.le_trans h12 h2
    have hs (i : TreeN) : B p (W i) (X o) = 𝟘 := source_orth p c c.g.secondIn (gE).out i o
    have q := ClockCoupling.two_funded_tags p c b o
    unfold ClockCoupling.receive ClockCoupling.register at q
    rw [TreeN.add_zero,TreeN.add_zero] at q
    refine ⟨?_,?_,?_,?_,?_,?_,echo_at_roundtrip p c b d,?_⟩
    · rw [omegaHaarCompletion_pair_add_right,hs,add_zero]
      exact hh.2.2.2.2.2.2.1
    · rw [omegaHaarCompletion_pair_add_right,hs,add_zero]
      exact hh.2.2.2.2.2.2.2
    · unfold slot
      change B p (mode p g c.g.secondOut o) (experiment p c b (s d) (A p X₀ (X o)) (s o)) = _
      rw [outward_source p c b (s d) h1]
      exact q.1
    · unfold slot
      change B p (mode p g c.g.secondOut o) (experiment p c b (s d) (A p X₀ (X o)) (s (s o))) = _
      rw [outward_source p c b (s d) h2]
      exact q.2.1
    · rw [outward_record p c b (s d) h2]
      exact q.2.2.1
    · rw [outward_record p c b (s d) h]
      exact q.2.2.2
    · rw [experiment_energy,pilot_cost]

end CNNA.Radiative.DonorReload.AuxEcho
