import Phase3_0149.AdjointHaarPackets

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "S" => omegaStep TreeN.zero
local notation "I" => omegaHaarCompletion_includeUnion
local notation "G" => omegaHaarGlobalUnion_include
local notation "E" => omegaHaarCompletion_energy
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "st" => omegaHaarCompletion_sectorStage

def p3slPlace (p u : N) (b : TreeN) (x : OmegaHaarBalancedStage b) : H p :=
    I p (G (A u b) x)

def p3slMove (p u v : N) (b : TreeN) (x : H p) : H p :=
    p3slPlace p v b (st p (A u b) x)

def p3slCreate (p u : N) (b c : TreeN) : H p → H p :=
    p3slMove p u (S u c) b

def p3slRetrieve (p u : N) (b c : TreeN) : H p → H p :=
    p3slMove p (S u c) u b

theorem p3sl_place_add (p u : N) (b : TreeN) (x y : OmegaHaarBalancedStage b) :
    p3slPlace p u b (omegaHaarBalancedStage_add (A u b) x y) =
        ad p (p3slPlace p u b x) (p3slPlace p u b y) := by
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    unfold p3slPlace
    rw [omegaHaarCompletion_add_pinned]
    simp only [omegaHaarCompletion_includeUnion_pinned]
    apply omegaPinnedReal_ext
    intro v
    let X := omegaHaarStagePotential u b x
    let Y := omegaHaarStagePotential u b y
    let M := omegaHaarStagePotential u b (omegaHaarBalancedStage_add (A u b) x y)
    change M v + -M p = (X v + -X p) + (Y v + -Y p)
    have h : M = fun w => X w + Y w := omegaHaarBalancedStage_add_potential (A u b) x y
    rw [h]
    exact (LocalStar.sub_add_sub_comm (X v) (X p) (Y v) (Y p)).symm

theorem p3sl_place_energy (p u : N) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    E p (p3slPlace p u b x) = omegaHaarStageEnergy b x := by
    unfold p3slPlace
    rw [omegaHaarCompletion_energy_includeUnion]
    rfl

theorem p3sl_place_pair (p u v : N) (b : TreeN) (x y : OmegaHaarBalancedStage b) :
    ip p (p3slPlace p u b x) (p3slPlace p u b y) =
        ip p (p3slPlace p v b x) (p3slPlace p v b y) := by
    let a := p3slPlace p u b x
    let d := p3slPlace p u b y
    let a' := p3slPlace p v b x
    let d' := p3slPlace p v b y
    have h : E p (ad p a d) = E p (ad p a' d') := by
        dsimp only [a,d,a',d']
        rw [← p3sl_place_add, ← p3sl_place_add, p3sl_place_energy, p3sl_place_energy]
        rfl
    have ha : ip p a a = ip p a' a' := by
        dsimp only [a,a']
        rw [omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self, p3sl_place_energy, p3sl_place_energy]
    have hd : ip p d d = ip p d' d' := by
        dsimp only [d,d']
        rw [omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self, p3sl_place_energy, p3sl_place_energy]
    rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self] at h
    simp only [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p d a, omegaHaarCompletion_pair_comm p d' a', ha, hd] at h
    have hh := congrArg (fun z : TreeR QStar => z + -ip p d' d') h
    simp only [add_assoc,add_neg_cancel,add_zero] at hh
    have h2 := add_left_cancel hh
    change ip p a d = ip p a' d'
    apply TreeR.mul_left_cancel_of_ne (x := (𝟙 + 𝟙 : TreeR QStar))
    · have hp := TreeR.add_le_add_left (𝟙 : TreeR QStar) (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [add_zero] at hp
      exact fun he => TreeR.not_lt_of_le (he ▸ hp) TreeR.zero_lt_one
    · simp only [right_distrib,one_mul]
      exact h2

theorem p3sl_place_eq_iff (p u v : N) (b : TreeN) (x y : OmegaHaarBalancedStage b) :
    p3slPlace p u b x = p3slPlace p u b y ↔
        p3slPlace p v b x = p3slPlace p v b y := by
    have h : ip p (D p (p3slPlace p u b x) (p3slPlace p u b y))
        (D p (p3slPlace p u b x) (p3slPlace p u b y)) =
        ip p (D p (p3slPlace p v b x) (p3slPlace p v b y))
        (D p (p3slPlace p v b x) (p3slPlace p v b y)) := by
        simp only [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
            p3sl_place_pair p u v b]
    rw [← (omegaHaarCompletion_difference_zero_iff p (p3slPlace p u b x) (p3slPlace p u b y)),
        ← (omegaHaarCompletion_difference_zero_iff p (p3slPlace p v b x) (p3slPlace p v b y)),
        ← (omegaHaarCompletion_pair_definite p (D p (p3slPlace p u b x) (p3slPlace p u b y))),
        ← (omegaHaarCompletion_pair_definite p (D p (p3slPlace p v b x) (p3slPlace p v b y))), h]

theorem p3sl_move_place (p u v : N) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    p3slMove p u v b (p3slPlace p u b x) = p3slPlace p v b x := by
    apply (p3sl_place_eq_iff p u v b _ _).mp
    exact omegaHaarCompletion_reminimize_fixesStage p (A u b) x

theorem p3sl_move_pair (p u v : N) (b : TreeN) (x y : H p) :
    ip p (p3slMove p u v b x) (p3slMove p u v b y) =
        ip p (P p (A u b) x) (P p (A u b) y) :=
    p3sl_place_pair p v u b _ _

theorem p3sl_move_adj (p u v : N) (b : TreeN) (x y : H p) :
    ip p (p3slMove p u v b x) y = ip p x (p3slMove p v u b y) := by
    let sx := st p (A u b) x
    let sy := st p (A v b) y
    calc
        ip p (p3slPlace p v b sx) y = ip p (p3slPlace p v b sx) (p3slPlace p v b sy) := by
            exact omegaHaarCompletion_reminimize_selfAdjoint p (A v b) (p3slPlace p v b sx) y
                |> fun h => (congrArg (fun z => ip p z y)
                    (omegaHaarCompletion_reminimize_fixesStage p (A v b) sx)).symm.trans h
        _ = ip p (p3slPlace p u b sx) (p3slPlace p u b sy) := p3sl_place_pair p v u b sx sy
        _ = ip p x (p3slPlace p u b sy) := by
            exact (omegaHaarCompletion_reminimize_selfAdjoint p (A u b) x (p3slPlace p u b sy)).trans
                (congrArg (ip p x) (omegaHaarCompletion_reminimize_fixesStage p (A u b) sy))

theorem p3sl_move_back (p u v : N) (b : TreeN) (x : H p) :
    p3slMove p v u b (p3slMove p u v b x) = P p (A u b) x :=
    p3sl_move_place p v u b _

theorem p3sl_child_relations (p u : N) (b c : TreeN) (x y : H p) :
    p3slRetrieve p u b c (p3slCreate p u b c x) = P p (A u b) x ∧
    p3slCreate p u b c (p3slRetrieve p u b c x) = P p (A (S u c) b) x ∧
    ip p (p3slCreate p u b c x) y = ip p x (p3slRetrieve p u b c y) :=
    ⟨p3sl_move_back p u (S u c) b x,p3sl_move_back p (S u c) u b x,
        p3sl_move_adj p u (S u c) b x y⟩

theorem p3sl_move_add (p u v : N) (b : TreeN) (x y : H p) :
    p3slMove p u v b (ad p x y) = ad p (p3slMove p u v b x) (p3slMove p u v b y) := by
    unfold p3slMove
    rw [omegaHaarCompletion_sectorStage_add]
    exact p3sl_place_add p v b _ _

theorem p3sl_move_scale (p u v : N) (b : TreeN) (r : TreeR QStar) (x : H p) :
    p3slMove p u v b (omegaHaarCompletion_scale p r x) =
        omegaHaarCompletion_scale p r (p3slMove p u v b x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_comm p y (p3slMove p u v b _),
        p3sl_move_adj, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p y (p3slMove p u v b x), p3sl_move_adj]


theorem p3sl_move_source (p u v : N) (b : TreeN) (x : H p) :
    p3slMove p u v b (P p (A u b) x) = p3slMove p u v b x :=
    p3sl_move_place p u v b _

theorem p3sl_move_target (p u v : N) (b : TreeN) (x : H p) :
    P p (A v b) (p3slMove p u v b x) = p3slMove p u v b x :=
    omegaHaarCompletion_reminimize_fixesStage p (A v b) _

theorem p3sl_move_zero (p u v : N) (b : TreeN) :
    p3slMove p u v b (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro x
    rw [omegaHaarCompletion_pair_comm p x, p3sl_move_adj,
        omegaHaarCompletion_pair_zero_left, omegaHaarCompletion_pair_zero_right]

theorem p3sl_move_comp (p u v w : N) (b : TreeN) (x : H p) :
    p3slMove p v w b (p3slMove p u v b x) = p3slMove p u w b x :=
    p3sl_move_place p v w b _

theorem p3sl_mixed_sibling_zero (p u : N) (b f c d : TreeN)
    (h : c ≠ d) (x : H p) :
    p3slRetrieve p u b c (p3slCreate p u f d x) = Z p := by
    unfold p3slRetrieve p3slCreate
    rw [← p3sl_move_source p (S u c) u b, ← p3sl_move_target p u (S u d) f x,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
            (p3gp_sibling_disjoint u b f c d h), p3sl_move_zero]

theorem p3sl_move_finite (p u v : N) (b : TreeN) (w : R248Word b) (amp : TreeN → QStar) :
    p3slMove p u v b (r228Block p (A u b) w amp) = r228Block p (A v b) w amp := by
    unfold r228Block
    simp only [r228Finite, r228_includeNamed_eq_union]
    change p3slMove p u v b (p3slPlace p u b _) = p3slPlace p v b _
    exact p3sl_move_place p u v b _

theorem p3sl_child_word (p u : N) (b : TreeN) (c : Child (r248Arity b))
    (w : R248Word b) (amp : TreeN → QStar)
    (h : FinSum.sumC (r248Arity b) (fun d => amp d.idx) = 𝟘) :
    p3slCreate p u b c.idx (r228Block p (A u b) w amp) =
        r228Block p (A u b) (w ++ [c]) amp := by
    unfold p3slCreate
    rw [p3sl_move_finite, r228_block_reanchor p (A (S u c.idx) b) w amp h,
        r228_block_reanchor p (A u b) (w ++ [c]) amp h]
    rw [← p3wl_appL_eq_append, omegaSelectedWordNode_appL]
    rfl

theorem p3sl_word_list (u : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List (P3hpTerm b)) :
    p3slCreate u u b c.idx (p3hpEval u xs) = p3hpEval u (p3hpPush c xs) := by
    induction xs with
    | nil => exact p3sl_move_zero u u (S u c.idx) b
    | cons x xs ih =>
        change p3slCreate u u b c.idx (ad u (p3hpAt u x) (p3hpEval u xs)) =
            ad u (p3hpAt u (p3hpPut c x)) (p3hpEval u (p3hpPush c xs))
        unfold p3slCreate at ih ⊢
        rw [p3sl_move_add, ih]
        unfold p3hpAt p3hpPut p3awPut
        exact congrArg (fun y => ad u y (p3hpEval u (p3hpPush c xs)))
            (p3sl_child_word u u b c x.word x.amp x.balanced)

theorem p3sl_word_retrieve (u : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List (P3hpTerm b)) :
    p3slRetrieve u u b c.idx (p3hpEval u xs) = p3hpEval u (p3hpPull c xs) := by
    have hc : p3slCreate u u b c.idx (p3hpEval u (p3hpPull c xs)) =
        P u (A (S u c.idx) b) (p3hpEval u xs) := by
        rw [p3sl_word_list, p3hp_project_packet]
    have he := congrArg (p3slRetrieve u u b c.idx) hc
    rw [(p3sl_child_relations u u b c.idx (p3hpEval u (p3hpPull c xs)) (Z u)).1,
        p3hp_packet_parent_fixed] at he
    exact (p3sl_move_source u (S u c.idx) u b _).symm.trans he.symm

theorem p3sl_squared_error_exact (p u v : N) (b : TreeN) (x y : H p) :
    E p (D p (p3slMove p u v b x) (p3slMove p u v b y)) =
        E p (D p (P p (A u b) x) (P p (A u b) y)) := by
    simp only [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right, p3sl_move_pair]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3sl_place_add
#print axioms LocalStar.Rootless.p3sl_place_energy
#print axioms LocalStar.Rootless.p3sl_place_pair
#print axioms LocalStar.Rootless.p3sl_place_eq_iff
#print axioms LocalStar.Rootless.p3sl_move_place
#print axioms LocalStar.Rootless.p3sl_move_pair
#print axioms LocalStar.Rootless.p3sl_move_adj
#print axioms LocalStar.Rootless.p3sl_move_back
#print axioms LocalStar.Rootless.p3sl_child_relations
#print axioms LocalStar.Rootless.p3sl_move_add
#print axioms LocalStar.Rootless.p3sl_move_scale
#print axioms LocalStar.Rootless.p3sl_move_source
#print axioms LocalStar.Rootless.p3sl_move_target
#print axioms LocalStar.Rootless.p3sl_move_zero
#print axioms LocalStar.Rootless.p3sl_move_comp
#print axioms LocalStar.Rootless.p3sl_mixed_sibling_zero
#print axioms LocalStar.Rootless.p3sl_move_finite
#print axioms LocalStar.Rootless.p3sl_child_word
#print axioms LocalStar.Rootless.p3sl_word_list
#print axioms LocalStar.Rootless.p3sl_word_retrieve
#print axioms LocalStar.Rootless.p3sl_squared_error_exact
