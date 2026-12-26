import Phase3_0244.CL205ArmRotation

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ClockCharge
open Energy PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "L" => ffLateralLimit
local notation "C" => ffO6LadderCount
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => r181AlgebraRep
local notation "T" => r181ResponseEval
local notation "I" => UnaryPath.iterate
local notation "D" => OmegaHaarAnchorIndex
local notation "leq" => TreeN.PathLE

variable (p : N) (g : FFLateralSite)

def occupation (j : TreeN) (x : H p) : F := B p (X p g j) x * B p (X p g j) x

def levelSum (k : TreeN) (x : H p) : F := B p x (R p (clockCut p g k) x)

theorem level_nonneg (k : TreeN) (x : H p) : 𝟘 ≤ levelSum p g k x :=
    clockCut_positive p g k x

theorem occupation_cell (j : TreeN) (x : H p) :
    occupation p g j x = B p x (R p (clockCell p g j) x) := by
    rw [clockCell_read,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p x (X p g j)]
    rfl

theorem clock_zero : clockCut p g o = r181AlgebraZero p := rfl

theorem clock_step (k : TreeN) :
    clockCut p g (s k) = r181AlgebraAdd p (clockCut p g k)
        (r181AlgebraScale p (C k) (clockCell p g k)) := rfl

theorem level_step (k : TreeN) (x : H p) :
    levelSum p g (s k) x = levelSum p g k x + C k * occupation p g k x := by
    unfold levelSum
    rw [clock_step,r181AlgebraAdd_rep,omegaHaarCompletion_pair_add_right,
        r181AlgebraScale_rep,omegaHaarCompletion_pair_scale_right,occupation_cell]

theorem fixed_step (hg : g.arity = o) (t : R181ResponseExpr)
    (ht : ∀ x y, B p (T p t x) (T p t y) = B p x y)
    (j : TreeN) (hj : leq (clockBound t) j) (x : H p) :
    occupation p g j (T p t x) = occupation p g j x := by
    have hc := congrArg (fun a => R p a x) (clockCell_commutes p g hg t j hj)
    rw [r181AlgebraMul_rep,r181AlgebraMul_rep] at hc
    change R p (clockCell p g j) (T p t x) = T p t (R p (clockCell p g j) x) at hc
    rw [occupation_cell,occupation_cell,hc,ht]

theorem fixed_orbit (hg : g.arity = o) (t : R181ResponseExpr)
    (ht : ∀ x y, B p (T p t x) (T p t y) = B p x y)
    (j : TreeN) (hj : leq (clockBound t) j) (n : TreeN) (x : H p) :
    occupation p g j (I (T p t) n x) = occupation p g j x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change occupation p g j (T p t (I (T p t) n x)) = _
        rw [fixed_step p g hg t ht j hj,ih]

theorem fixed_window (hg : g.arity = o) (t : R181ResponseExpr)
    (ht : ∀ x y, B p (T p t x) (T p t y) = B p x y)
    (k : TreeN) (hk : leq (clockBound t) k) (m n : TreeN) (x : H p) :
    let y := I (T p t) n x
    levelSum p g (k+m) y + levelSum p g k x =
        levelSum p g (k+m) x + levelSum p g k y := by
    dsimp only
    induction m with
    | nil =>
        change levelSum p g (k+o) _ + _ = levelSum p g (k+o) _ + _
        rw [TreeN.add_zero,add_comm]
    | cons h m ih =>
        cases h
        change levelSum p g (k+s m) _ + _ = levelSum p g (k+s m) _ + _
        rw [TreeN.add_succ,level_step,level_step p g (k+m) x,
            fixed_orbit p g hg t ht _ (TreeN.le_trans hk (TreeN.le_add k m)) n x,
            add_assoc,add_comm (C _ * _),← add_assoc,ih,add_assoc,
            add_comm (levelSum p g k _),← add_assoc]

def stepExpr (a b : D) : R181ResponseExpr :=
    .product (r186ReflectionExpr a) (r186ReflectionExpr b)

theorem step_actual (a b : D) : T p (stepExpr a b) = omegaHaarCompletion_responseStep p a b := by
    funext x
    change T p (r186ReflectionExpr a) (T p (r186ReflectionExpr b) x) = _
    rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval]
    rfl

theorem actual_window (hg : g.arity = o) (a b : D) (k : TreeN)
    (hk : leq (clockBound (stepExpr a b)) k) (m n : TreeN) (x : H p) :
    let y := omegaHaarCompletion_responseIterate p a b n x
    levelSum p g (k+m) y + levelSum p g k x =
        levelSum p g (k+m) x + levelSum p g k y := by
    have hi : ∀ u v, B p (T p (stepExpr a b) u) (T p (stepExpr a b) v) = B p u v := by
        rw [step_actual]
        exact omegaHaarCompletion_responseStep_pair p a b
    have hh := fixed_window p g hg (stepExpr a b) hi k hk m n x
    rw [step_actual] at hh
    exact hh

def reserve (x : H p) : F := E p (P p (ffComplexCut g) x)

def release (x : H p) : TreeN → F
    | [] => 𝟘
    | _ :: k => release x k + occupation p g k x

theorem release_step (x : H p) (j : TreeN) :
    release p g x (s j) = release p g x j + occupation p g j x := rfl

theorem reverse_read (j : TreeN) (x : H p) :
    B p (X p g j) (L p g true x) = B p (X p g (s j)) x := by
    rw [← (ff_lateral_limit_arrows p g j).2.2.2.2.1,ff_lateral_limit_pair]

theorem reverse_orbit (j n : TreeN) (x : H p) :
    B p (X p g j) (I (L p g true) n x) = B p (X p g (n+j)) x := by
    induction n generalizing j with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (X p g j) (L p g true (I (L p g true) n x)) = B p (X p g (s n+j)) x
        rw [reverse_read,ih,TreeN.add_succ,TreeN.succ_add]

theorem reverse_step (x : H p) :
    reserve p g x = reserve p g (L p g true x) + occupation p g o x := by
    have hi : L p g false (L p g true x) = x := ff_lateral_limit_inverse p g true x
    have he := ff_lateral_limit_capture_energy p g (L p g true x)
    have hh := ff_lateral_limit_entry_pullback p g (L p g true x)
    rw [hi] at he hh
    rw [← hh] at he
    exact he

theorem exact_release (x : H p) (n : TreeN) :
    reserve p g x = reserve p g (I (L p g true) n x) + release p g x n := by
    induction n with
    | nil =>
        change reserve p g x = reserve p g x + 𝟘
        rw [add_zero]
    | cons h n ih =>
        cases h
        let y := I (L p g true) n x
        have hr : occupation p g o y = occupation p g n x := by
            unfold occupation y
            rw [reverse_orbit,TreeN.add_zero]
        change reserve p g x = reserve p g (L p g true y) +
            (release p g x n + occupation p g n x)
        rw [ih,reverse_step p g y,hr,add_assoc,add_comm (occupation p g n x)]

theorem release_budget (x : H p) (n : TreeN) :
    release p g x n ≤ reserve p g x ∧ reserve p g x ≤ E p x := by
    refine ⟨?_,omegaHaarCompletion_reminimize_energy_le p _ x⟩
    have hn : 𝟘 ≤ reserve p g (I (L p g true) n x) :=
        omegaHaarCompletion_energy_nonneg p _
    have hh := TreeR.add_le_add_right (release p g x n) hn
    rw [zero_add,← exact_release] at hh
    exact hh

theorem same_reserve (x y : H p) (h : P p (ffComplexCut g) x = P p (ffComplexCut g) y)
    (n : TreeN) : release p g x n = release p g y n := by
    have he (j : TreeN) : B p (X p g j) x = B p (X p g j) y := by
        have hx : P p (ffComplexCut g) (X p g j) = X p g j :=
            ff_buffer_read_same p g.node g.arity g.out j
        rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,h,
            ← omegaHaarCompletion_reminimize_selfAdjoint]
    induction n with
    | nil => rfl
    | cons u n ih =>
        cases u
        rw [release,release,ih]
        unfold occupation
        rw [he]

theorem no_exterior_switch (r u : H p) (hu : P p (ffComplexCut g) u = Z p)
    (n : TreeN) : release p g (A p r u) n = release p g r n := by
    apply same_reserve
    rw [omegaHaarCompletion_reminimize_add,hu,omegaHaarCompletion_add_zero]

theorem level_return (k : TreeN) (x : H p) :
    levelSum p g k (L p g true x) + release p g (L p g true x) k =
        levelSum p g k x + C k * occupation p g k x := by
    rw [← level_step]
    induction k with
    | nil =>
        have hz : C o = 𝟘 := ofQ_zero
        change levelSum p g o _ + 𝟘 = levelSum p g (s o) x
        rw [level_step,hz,zero_mul,add_zero,add_zero]
        unfold levelSum
        rw [clock_zero,r181AlgebraZero_rep,r181AlgebraZero_rep,
            omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]
    | cons u k ih =>
        cases u
        have hc : C (s k) = 𝟙 + C k := by
            change ofQ ((𝟙 : QStar) + natCast k) = _
            rw [ofQ_add,ofQ_one]
            rfl
        have he : occupation p g k (L p g true x) = occupation p g (s k) x := by
            unfold occupation
            rw [reverse_read]
        change levelSum p g (s k) _ + _ = levelSum p g (s (s k)) x
        rw [level_step,release,level_step p g (s k) x,add_add_add_comm,
            ih,he,hc,right_distrib,one_mul,add_comm (C k * _)]

theorem late_dark (j n : TreeN) (hn : leq n j) :
    release p g (X p g j) n = 𝟘 := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        have hnj : TreeN.PathLT n j := TreeN.lt_of_succ_le hn
        have hz : B p (X p g n) (X p g j) = 𝟘 :=
            (ff_buffer_arm_gram p g.node g.arity g.out).2 n j (TreeN.ne_of_lt hnj)
        rw [release,ih (TreeN.le_of_lt hnj),occupation,hz,zero_mul,zero_add]

theorem delayed_unit (j : TreeN) (u : H p) (hu : P p (ffComplexCut g) u = Z p) :
    let x := A p (X p g j) u
    reserve p g x = 𝟙 ∧
    (∀ n, leq n j → release p g x n = 𝟘) ∧
    release p g x (s j) = 𝟙 ∧
    reserve p g (I (L p g true) (s j) x) = 𝟘 := by
    have hc : P p (ffComplexCut g) (X p g j) = X p g j :=
        ff_buffer_read_same p g.node g.arity g.out j
    let x := A p (X p g j) u
    have hq : reserve p g x = 𝟙 := by
        unfold reserve x
        rw [omegaHaarCompletion_reminimize_add,hu,omegaHaarCompletion_add_zero,hc,
            ← omegaHaarCompletion_pair_self,ff_o6_lateral_unit]
    have hr : release p g x (s j) = 𝟙 := by
        unfold x
        rw [no_exterior_switch p g _ u hu,release_step,late_dark p g j j (TreeN.le_refl j),
            occupation,ff_o6_lateral_unit,one_mul,zero_add]
    refine ⟨hq,?_,hr,?_⟩
    · intro n hn
      rw [no_exterior_switch p g _ u hu,late_dark p g j n hn]
    · have h := exact_release p g x (s j)
      rw [hq,hr] at h
      exact CRing.add_right_cancel (h.symm.trans (zero_add 𝟙).symm)

theorem remote_change (j : TreeN) :
    occupation p g j (X p g j) = 𝟙 ∧
    occupation p g j (L p g true (X p g j)) = 𝟘 := by
    have hz : B p (X p g (s j)) (X p g j) = 𝟘 :=
        (ff_buffer_arm_gram p g.node g.arity g.out).2 _ _ (TreeN.ne_of_lt (TreeN.lt_succ_self j)).symm
    unfold occupation
    rw [ff_o6_lateral_unit,one_mul,reverse_read,hz,zero_mul]
    exact ⟨rfl,rfl⟩

theorem release_nonneg (x : H p) (n : TreeN) : 𝟘 ≤ release p g x n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        have hp := TreeR.add_le_add ih (omegaReal_square_nonneg (B p (X p g n) x))
        rw [zero_add] at hp
        exact hp

theorem deep_modes (x : H p) (m d : TreeN) :
    let a := ffTailArm g.node g.arity g.out m
    release p g x (m+d) =
        release p g x m + release p g (I (L p g true) m (P p a x)) d := by
    dsimp only
    induction d with
    | nil =>
        change release p g x (m+o) = release p g x m + 𝟘
        rw [TreeN.add_zero,add_zero]
    | cons h d ih =>
        cases h
        let a := ffTailArm g.node g.arity g.out m
        have hf : P p a (X p g (m+d)) = X p g (m+d) :=
            ff_window_front_contains p g.node g.arity g.out m (m+d) (TreeN.le_add m d)
        have he : occupation p g d (I (L p g true) m (P p a x)) = occupation p g (m+d) x := by
            unfold occupation
            rw [reverse_orbit,← omegaHaarCompletion_reminimize_selfAdjoint,hf]
        change release p g x (m+s d) =
            release p g x m + release p g (I (L p g true) m (P p a x)) (s d)
        rw [TreeN.add_succ,release_step,ih,release_step p g (I (L p g true) m (P p a x)) d,he,add_assoc]

theorem reverse_energy (x : H p) (m : TreeN) :
    E p (I (L p g true) m x) = E p x := by
    induction m with
    | nil => rfl
    | cons h m ih =>
        cases h
        change E p (L p g true (I (L p g true) m x)) = _
        rw [ff_lateral_limit_energy,ih]

theorem deep_budget (x : H p) (m d : TreeN) :
    let a := ffTailArm g.node g.arity g.out m
    release p g x m ≤ release p g x (m+d) ∧
    release p g x (m+d) ≤ release p g x m + E p (P p a x) := by
    let a := ffTailArm g.node g.arity g.out m
    let y := I (L p g true) m (P p a x)
    have h := release_budget p g y d
    have hu := TreeR.le_trans h.1 h.2
    have he : E p y = E p (P p a x) := reverse_energy p g _ _
    rw [he] at hu
    have hl := TreeR.add_le_add_left (release p g x m) (release_nonneg p g y d)
    rw [add_zero] at hl
    dsimp only
    rw [deep_modes]
    exact ⟨hl,TreeR.add_le_add_left _ hu⟩

theorem uniform_tail (x : H p) (k : TreeN) :
    ∃ b : TreeN, ∀ h : FFLateralSite, ∀ m d : TreeN, leq b m →
        release p h x m ≤ release p h x (m+d) ∧
        release p h x (m+d) ≤ release p h x m + ofQ (eps (K := QStar) k) := by
    obtain ⟨b,hb⟩ := ff_tail_uniform_sector p x k
    refine ⟨b,?_⟩
    intro h m d hm
    have hdepth : TreeN.PathLT b (ffSideDepth (ffTailArm h.node h.arity h.out m).root) := by
        unfold FFLateralSite.node
        rw [ff_tail_arm_depth]
        exact TreeN.lt_of_le_of_lt hm
            (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self m) (TreeN.le_add _ _))
    have hd := deep_budget p h x m d
    exact ⟨hd.1,TreeR.le_trans hd.2 (TreeR.add_le_add_left _ (hb _ hdepth))⟩

theorem moving_witness (j : TreeN) :
    let x := X p g j
    E p x = 𝟙 ∧ release p g x j = 𝟘 ∧ release p g x (s j) = 𝟙 := by
    dsimp only
    have hh := late_dark p g j j (TreeN.le_refl j)
    refine ⟨?_,hh,?_⟩
    · rw [← omegaHaarCompletion_pair_self,ff_o6_lateral_unit]
    · rw [release_step,hh,(remote_change p g j).1,zero_add]

theorem delay_cost (x : H p) (m d : TreeN) :
    levelSum p g m x + C m * (release p g x (m+d) + -release p g x m) ≤
        levelSum p g (m+d) x := by
    induction d with
    | nil =>
        change levelSum p g m x + C m * (release p g x (m+o) + -release p g x m) ≤ levelSum p g (m+o) x
        rw [TreeN.add_zero,add_neg_cancel,mul_zero,add_zero]
        exact TreeR.le_refl _
    | cons h d ih =>
        cases h
        have hn : C m ≤ C (m+d) := TreeR.ofQ_le_ofQ (TOField.natCast_le (TreeN.le_add m d))
        have hm : 𝟘 ≤ occupation p g (m+d) x := omegaReal_square_nonneg _
        have hh := TreeR.mul_le_mul_of_nonneg_left hm hn
        rw [mul_comm _ (C m),mul_comm _ (C (m+d))] at hh
        change levelSum p g m x + C m * (release p g x (m+s d) + -release p g x m) ≤
            levelSum p g (m+s d) x
        rw [TreeN.add_succ,release_step,add_right_comm (release p g x (m+d)),
            left_distrib,← add_assoc,level_step]
        exact TreeR.add_le_add ih hh

theorem delayed_cost_exact (j : TreeN) :
    levelSum p g j (X p g j) = 𝟘 ∧
    levelSum p g (s j) (X p g j) = C j := by
    have hh : levelSum p g j (X p g j) = 𝟘 := by
        unfold levelSum
        rw [(clockCut_mode p g j j).1 (TreeN.le_refl j),omegaHaarCompletion_pair_zero_right]
    refine ⟨hh,?_⟩
    rw [level_step,hh,(remote_change p g j).1,mul_one,zero_add]

end LocalStar.Rootless.ClockCharge
