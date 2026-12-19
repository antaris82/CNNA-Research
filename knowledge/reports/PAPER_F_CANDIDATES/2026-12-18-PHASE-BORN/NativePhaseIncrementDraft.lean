import FixedPhaseReadDraft
import Phase3_0212.CL104Outlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
namespace CNNA.PaperFPhaseIncrement

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "W" => p3psWord

def AdditiveRead (p : N) (T : H p → H p) : Prop :=
    ∀ z x, T (A p z x) = A p (T z) (T x)

def gainPlus (p : N) (T : H p → H p) (z x : H p) : F :=
    E p (T (A p z x)) + -E p (T z)

def gainMinus (p : N) (T : H p → H p) (z x : H p) : F :=
    E p (T (D p z x)) + -E p (T z)

theorem incremental_vector (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z x : H p) :
    D p (T (A p z x)) (T z) = T x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [ht,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_comm (B p w (T z)),add_assoc,add_neg_cancel,add_zero]

theorem same_increment (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z w x : H p) :
    D p (T (A p z x)) (T z) = D p (T (A p w x)) (T w) := by
    rw [incremental_vector p T ht,incremental_vector p T ht]

theorem difference_transport (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z x : H p) :
    T (D p z x) = D p (T z) (T x) := by
    have ha : A p x (D p z x) = z := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
            add_comm (B p w x),add_assoc,neg_add_cancel,add_zero]
    have hh := incremental_vector p T ht x (D p z x)
    rw [ha] at hh
    exact hh.symm

theorem plus_exact (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z x : H p) :
    gainPlus p T z x = E p (T x) + (B p (T z) (T x) + B p (T z) (T x)) := by
    rw [gainPlus,ht,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p (T x) (T z),omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self,add_comm (B p (T z) (T x)) (E p (T x)),
        add_add_add_comm,add_comm (E p (T z)),add_comm (_ + _) (_ + _),
        add_assoc,add_assoc (E p (T x)),add_neg_cancel,add_zero,add_comm]

theorem opposite_balance (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z x : H p) :
    gainMinus p T z x + gainPlus p T z x = E p (T x) + E p (T x) := by
    rw [gainMinus,gainPlus,difference_transport p T ht,ht,add_add_add_comm,
        omegaHaarCompletion_parallelogram,← neg_add,add_comm (E p (T z) + E p (T z)),
        add_assoc,add_neg_cancel,add_zero]

theorem minus_exact (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z x : H p) :
    gainMinus p T z x = E p (T x) + -(B p (T z) (T x) + B p (T z) (T x)) := by
    have hh := opposite_balance p T ht z x
    rw [plus_exact p T ht] at hh
    apply CRing.add_right_cancel (c := E p (T x) + (B p (T z) (T x) + B p (T z) (T x)))
    rw [hh,add_add_add_comm,neg_add_cancel,add_zero]

private theorem trade (u v e : F) (h : u+v = e+e) (hv : v < e) : e < u := by
    have hh := TreeR.add_lt_add_right u hv
    rw [add_comm v u,h,add_comm e u] at hh
    have h' := TreeR.add_lt_add_right (-e) hh
    rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at h'
    exact h'

theorem plus_attenuation (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z x : H p)
    (hp : gainPlus p T z x < E p (T x)) : E p (T x) < gainMinus p T z x :=
    trade _ _ _ (opposite_balance p T ht z x) hp

theorem minus_attenuation (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z x : H p)
    (hm : gainMinus p T z x < E p (T x)) : E p (T x) < gainPlus p T z x :=
    trade _ _ _ ((add_comm _ _).trans (opposite_balance p T ht z x)) hm

theorem no_dual_attenuation (p : N) (T : H p → H p) (ht : AdditiveRead p T) (z x : H p) :
    ¬ (gainPlus p T z x < E p (T x) ∧ gainMinus p T z x ≤ E p (T x)) := by
    rintro ⟨hp,hm⟩
    exact TreeR.not_lt_of_le hm (plus_attenuation p T ht z x hp)

theorem clock_transfer_unique (p : N) (T : H p → H p) (ht : AdditiveRead p T)
    (C : H p → H p → H p) (hc : ∀ z x, T (A p z x) = A p (T z) (C z x)) (z w x : H p) :
    C z x = C w x := by
    have he (r : H p) : C r x = T x := by
        apply omegaHaarCompletion_pair_ext p
        intro t
        have h := congrArg (B p t) ((hc r x).symm.trans (ht r x))
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at h
        exact CRing.add_left_cancel h
    exact (he z).trans (he w).symm

theorem read_after (p : N) (T U : H p → H p) (ht : AdditiveRead p T) (hu : AdditiveRead p U) :
    AdditiveRead p (T ∘ U) := by
    intro z x
    dsimp only [Function.comp]
    rw [hu,ht]

theorem cut_additive (p : N) (c : OmegaHaarAnchorIndex) : AdditiveRead p (P p c) :=
    omegaHaarCompletion_reminimize_add p c

theorem word_additive (p : N) (w : List OmegaHaarAnchorIndex) : AdditiveRead p (W p w) := by
    intro z x
    rw [p3ps_word_existing,r181ResponseEval_add,← p3ps_word_existing,← p3ps_word_existing]

theorem word_iter_additive (p : N) (w : List OmegaHaarAnchorIndex) (n : TreeN) :
    AdditiveRead p (c107Iter (W p w) n) := by
    induction n with
    | nil => exact fun _ _ => rfl
    | cons h n ih =>
        cases h
        exact read_after p _ _ (word_additive p w) ih

theorem cl107_cut_additive (p : N) (k : TreeN) (L : List (Child (r248Arity k))) (n : TreeN)
    (c : OmegaHaarAnchorIndex) :
    AdditiveRead p (P p c ∘ c107Iter (W p (L.map (ffMCSibCut p k) ++ [r249Base p k])) n) :=
    read_after p _ _ (cut_additive p c) (word_iter_additive p _ n)

theorem cl104_cut_additive (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (b n : TreeN) (c : OmegaHaarAnchorIndex) :
    AdditiveRead p (P p c ∘ cl104Orbit p g k b n) :=
    read_after p _ _ (cut_additive p c) (cl104_iterate_add p _ (cl104_step_add p g k b) n)

theorem cl107_read_increment (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar) (hf : sumL L f = 𝟘) (b : F)
    (hb : b*b = c107SiblingLambda k L true + -(c107SiblingLambda k L true*c107SiblingLambda k L true))
    (n : TreeN) (z x : H p) :
    let l := c107SiblingLambda k L true
    let cs := L.map (ffMCSibCut p k)
    let q := c107WordCoord (ewWordParity cs) l b
    let rd := ffFixedPhaseCuts p k L (ffMCSiblingChart p k L f) l b
    let u := c107Iter (W p (cs ++ [r249Base p k])) n
    rd (D p (u (A p z x)) (u z)) = r173RotationMul (r240Powers q n) (rd x) := by
    dsimp only
    rw [incremental_vector p _ (word_iter_additive p _ n)]
    exact ff_fixed_phase_actual_orbit p k L hL f hf b hb n x

theorem cl104_tail_unchanged_response (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx)
    (b m n : TreeN) (x : H p) :
    let rd := P p (ffBufferRead g.node g.arity k) ∘ cl104Orbit p g k b n
    rd (A p (cl104Tail p g k b m) x) = rd x := by
    dsimp only [Function.comp]
    have hn := (cl104_no_return p g k hko hki b _ (cl104_tail_out p g k hko hki b m) n).2.1
    have ha : AdditiveRead p (cl104Orbit p g k b n) := cl104_iterate_add p _ (cl104_step_add p g k b) n
    rw [ha,omegaHaarCompletion_reminimize_add,hn,cl104_cut_tail p g k hko hki,omegaHaarCompletion_zero_add]

theorem cl104_live_probe (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx) (b : TreeN) (z : H p) :
    let rd := P p (ffBufferRead g.node g.arity k) ∘ ewBridgeOutletStep p g k b
    let x := ffLateralOut p g TreeN.zero
    D p (rd (A p z x)) (rd z) = S p (-cl104Beta b) (cl104U p g k) ∧
        rd (A p z x) ≠ rd z := by
    let rd := P p (ffBufferRead g.node g.arity k) ∘ ewBridgeOutletStep p g k b
    let x := ffLateralOut p g TreeN.zero
    have ha : AdditiveRead p rd :=
        read_after p _ _ (cut_additive p _) (cl104_step_add p g k b)
    have h := (cl104_incoming_counterexample p g k hko hki b).2
    have hv : D p (rd (A p z x)) (rd z) = S p (-cl104Beta b) (cl104U p g k) :=
        (incremental_vector p rd ha z x).trans h.1
    refine ⟨hv,fun he => ?_⟩
    exact h.2 (hv.symm.trans ((omegaHaarCompletion_difference_zero_iff p _ _).2 he))

theorem cross_word_no_gain_switch (p : N) (g : FFLateralSite) (i : Child (r248Arity g.arity))
    (b n k m : TreeN) (L : List (Child (r248Arity k))) (c : OmegaHaarAnchorIndex) (z x : H p) :
    let u := c107Iter (W p (L.map (ffMCSibCut p k) ++ [r249Base p k])) m
    let rd := (P p c ∘ cl104Orbit p g i b n) ∘ u
    D p (rd (A p z x)) (rd z) = rd x ∧
    (gainPlus p rd z x < E p (rd x) → E p (rd x) < gainMinus p rd z x) := by
    have h := read_after p _ _ (cl104_cut_additive p g i b n c)
        (word_iter_additive p (L.map (ffMCSibCut p k) ++ [r249Base p k]) m)
    exact ⟨incremental_vector p _ h z x,plus_attenuation p _ h z x⟩

end CNNA.PaperFPhaseIncrement
