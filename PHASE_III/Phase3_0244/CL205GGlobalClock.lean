import Phase3_0244.CL205GVacuumExtension

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffLateralOut
local notation "R" => r181AlgebraRep
local notation "M" => r181AlgebraMul
local notation "D" => r181AlgebraAdd
local notation "L" => r181AlgebraScale
local notation "Z" => r181AlgebraZero
local notation "J" => r181AlgebraStar
local notation "Alg" => R181ResponseAlgebra
local notation "S" => omegaHaarCompletion_scale
local notation "C" => r181AlgebraClass
local notation "Expr" => R181ResponseExpr
local notation "leq" => TreeN.PathLE

def clockCell (p : N) (g : FFLateralSite) (j : TreeN) : Alg p :=
    let i := ffBufferWord g.arity g.out j
    C p (p3jbBlockDyad p ⟨g.node,g.arity⟩ i i)

theorem clockCell_read (p : N) (g : FFLateralSite) (j : TreeN) (x : H p) :
    R p (clockCell p g j) x = S p (B p (X p g j) x) (X p g j) :=
    p3jb_block_dyad p ⟨g.node,g.arity⟩ (ffBufferWord g.arity g.out j)
        (ffBufferWord g.arity g.out j) x

theorem clockCell_star (p : N) (g : FFLateralSite) (j : TreeN) :
    J p (clockCell p g j) = clockCell p g j := by
    apply r181AlgebraRep_injective p
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [← r181AlgebraStar_adjoint, clockCell_read, clockCell_read,
        omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p y, mul_comm]

def clockBound (t : Expr) := TreeN.maxN (ffRayBound t) (ffRayBound (r181ResponseStar t))

theorem clock_ray (p : N) (g : FFLateralSite) (hg : g.arity = o) (t : Expr)
    (j : TreeN) (hj : leq (ffRayBound t) j) :
    ∃ c : F, R p (C p t) (X p g j) = S p c (X p g j) := by
    obtain ⟨z,h,hn,w,b,c,d,hd⟩ := g
    change b = o at hg
    subst b
    obtain ⟨r,hr⟩ := ff_ray_expr_eventual_scalar p z h hn w c t j hj
    exact ⟨r,hr j (TreeN.le_refl _)⟩

theorem clockCell_commutes (p : N) (g : FFLateralSite) (hg : g.arity = o) (t : Expr)
    (j : TreeN) (hj : leq (clockBound t) j) :
    M p (clockCell p g j) (C p t) = M p (C p t) (clockCell p g j) := by
    obtain ⟨r,hr⟩ := clock_ray p g hg t j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj)
    obtain ⟨v,hv⟩ := clock_ray p g hg (r181ResponseStar t) j
        (TreeN.le_trans (TreeN.le_maxN_right _ _) hj)
    change R p (J p (C p t)) (X p g j) = S p v (X p g j) at hv
    have e := r181AlgebraStar_adjoint p (C p t) (X p g j) (X p g j)
    rw [hr,hv,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        ff_o6_lateral_unit,mul_one,mul_one] at e
    apply r181AlgebraRep_injective p
    funext x
    rw [r181AlgebraMul_rep, r181AlgebraMul_rep, clockCell_read, clockCell_read,
        r181AlgebraRep_scale, hr, omegaHaarCompletion_pair_comm p (X p g j),
        r181AlgebraStar_adjoint, hv, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p x, omegaHaarCompletion_scale_mul, e, mul_comm]

def clockCut (p : N) (g : FFLateralSite) : TreeN → Alg p
    | [] => Z p
    | _ :: k => D p (clockCut p g k) (L p (ffO6LadderCount k) (clockCell p g k))

def clockBracket (p : N) (g : FFLateralSite) (k : TreeN) (a : Alg p) : Alg p :=
    D p (M p (clockCut p g k) a) (L p (-𝟙) (M p a (clockCut p g k)))

theorem clockBracket_step (p : N) (g : FFLateralSite) (hg : g.arity = o) (t : Expr)
    (k : TreeN) (hk : leq (clockBound t) k) :
    clockBracket p g (s k) (C p t) = clockBracket p g k (C p t) := by
    have h := clockCell_commutes p g hg t k hk
    have hd : clockCut p g (s k) =
        D p (clockCut p g k) (L p (ffO6LadderCount k) (clockCell p g k)) := rfl
    unfold clockBracket
    rw [hd, r181AlgebraAdd_mul, r181AlgebraMul_add]
    have hc : M p (L p (ffO6LadderCount k) (clockCell p g k)) (C p t) =
        M p (C p t) (L p (ffO6LadderCount k) (clockCell p g k)) := by
        apply r181AlgebraRep_injective p
        funext x
        have hx := congrArg (fun a : Alg p => R p a x) h
        rw [r181AlgebraMul_rep,r181AlgebraMul_rep] at hx
        rw [r181AlgebraMul_rep,r181AlgebraMul_rep,r181AlgebraScale_rep,
            r181AlgebraScale_rep,r181AlgebraRep_scale,hx]
    rw [hc]
    apply r181AlgebraRep_injective p
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [r181AlgebraAdd_rep, r181AlgebraScale_rep, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right, neg_mul, one_mul, neg_add]
    rw [add_assoc, ← add_assoc _ (-_) (-_), add_comm _ (-_), ← add_assoc (-_),neg_add_cancel,zero_add]

theorem clockBracket_stable (p : N) (g : FFLateralSite) (hg : g.arity = o) (t : Expr)
    (k : TreeN) (hk : leq (clockBound t) k) :
    clockBracket p g k (C p t) = clockBracket p g (clockBound t) (C p t) := by
    obtain ⟨d,rfl⟩ := TreeN.exists_of_le hk
    clear hk
    induction d with
    | nil => exact congrArg (fun k => clockBracket p g k (C p t)) (TreeN.add_zero _)
    | cons h j ih =>
        cases h
        change clockBracket p g (clockBound t + s j) _ = _
        rw [TreeN.add_succ, clockBracket_step p g hg t _ (TreeN.le_add _ _), ih]

def globalClock (p : N) (g : FFLateralSite) (hg : g.arity = o) : Alg p → Alg p :=
    Quot.lift (fun t => clockBracket p g (clockBound t) (C p t)) (by
        intro a b hab
        have e : C p a = C p b := Quot.sound hab
        rw [← clockBracket_stable p g hg a _ (TreeN.le_maxN_left _ (clockBound b)),
            ← clockBracket_stable p g hg b _ (TreeN.le_maxN_right (clockBound a) _), e])

theorem globalClock_eventually (p : N) (g : FFLateralSite) (hg : g.arity = o) (a : Alg p) :
    ∃ k, ∀ l, leq k l → globalClock p g hg a = clockBracket p g l a := by
    induction a using Quot.ind with
    | mk t => exact ⟨clockBound t, fun l h => (clockBracket_stable p g hg t l h).symm⟩

theorem globalClock_common (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (a b c : Alg p) :
    ∃ k, globalClock p g hg a = clockBracket p g k a ∧
        globalClock p g hg b = clockBracket p g k b ∧
        globalClock p g hg c = clockBracket p g k c := by
    obtain ⟨i,hi⟩ := globalClock_eventually p g hg a
    obtain ⟨j,hj⟩ := globalClock_eventually p g hg b
    obtain ⟨l,hl⟩ := globalClock_eventually p g hg c
    let m := TreeN.maxN i j
    have h := TreeN.le_maxN_left m l
    exact ⟨TreeN.maxN m l,hi _ (TreeN.le_trans (TreeN.le_maxN_left i j) h),
        hj _ (TreeN.le_trans (TreeN.le_maxN_right i j) h),hl _ (TreeN.le_maxN_right m l)⟩

theorem globalClock_leibniz (p : N) (g : FFLateralSite) (hg : g.arity = o) (a b : Alg p) :
    globalClock p g hg (M p a b) =
        D p (M p (globalClock p g hg a) b) (M p a (globalClock p g hg b)) := by
    obtain ⟨k,ha,hb,hc⟩ := globalClock_common p g hg a b (M p a b)
    rw [hc,ha,hb]
    apply r181AlgebraRep_injective p
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [clockBracket,r181AlgebraMul_rep,r181AlgebraAdd_rep,r181AlgebraScale_rep,
        r181AlgebraRep_add,r181AlgebraRep_scale,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [add_assoc, ← add_assoc (-_), neg_add_cancel, zero_add]

theorem globalClock_add (p : N) (g : FFLateralSite) (hg : g.arity = o) (a b : Alg p) :
    globalClock p g hg (D p a b) = D p (globalClock p g hg a) (globalClock p g hg b) := by
    obtain ⟨k,ha,hb,hc⟩ := globalClock_common p g hg a b (D p a b)
    rw [hc,ha,hb]
    apply r181AlgebraRep_injective p
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [clockBracket,r181AlgebraMul_rep,r181AlgebraAdd_rep,r181AlgebraScale_rep,
        r181AlgebraRep_add,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,neg_add]
    exact add_add_add_comm _ _ _ _

theorem globalClock_scale (p : N) (g : FFLateralSite) (hg : g.arity = o) (c : F) (a : Alg p) :
    globalClock p g hg (L p c a) = L p c (globalClock p g hg a) := by
    obtain ⟨k,ha,hb,_⟩ := globalClock_common p g hg a (L p c a) a
    rw [hb,ha]
    apply r181AlgebraRep_injective p
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [clockBracket,r181AlgebraMul_rep,r181AlgebraAdd_rep,r181AlgebraScale_rep,
        r181AlgebraRep_scale,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,left_distrib,mul_neg]

theorem clockCut_star (p : N) (g : FFLateralSite) (k : TreeN) :
    J p (clockCut p g k) = clockCut p g k := by
    induction k with
    | nil => rfl
    | cons h j ih =>
        rw [clockCut,r181AlgebraStar_add,r181AlgebraStar_scale,ih,clockCell_star]

theorem globalClock_star (p : N) (g : FFLateralSite) (hg : g.arity = o) (a : Alg p) :
    globalClock p g hg (J p a) = L p (-𝟙) (J p (globalClock p g hg a)) := by
    obtain ⟨k,ha,hb,_⟩ := globalClock_common p g hg a (J p a) a
    rw [hb,ha]
    unfold clockBracket
    rw [r181AlgebraStar_add,r181AlgebraStar_scale,r181AlgebraStar_mul,r181AlgebraStar_mul,
        clockCut_star]
    apply r181AlgebraRep_injective p
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [r181AlgebraAdd_rep,r181AlgebraScale_rep,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,neg_add,neg_neg]
    rw [add_comm]

local notation "O" => omegaHaarCompletion_zero
local notation "ltp" => TreeN.PathLT

theorem clockCut_mode (p : N) (g : FFLateralSite) (k j : TreeN) :
    (leq k j → R p (clockCut p g k) (X p g j) = O p) ∧
    (ltp j k → R p (clockCut p g k) (X p g j) = S p (ffO6LadderCount j) (X p g j)) := by
    induction k with
    | nil => exact ⟨fun _ => r181AlgebraZero_rep p _, fun h => (TreeN.not_lt_zero _ h).elim⟩
    | cons h k ih =>
        cases h
        have step (he : k ≠ j) :
            R p (clockCut p g (s k)) (X p g j) = R p (clockCut p g k) (X p g j) := by
            have hz : B p (X p g k) (X p g j) = 𝟘 :=
                (ff_buffer_arm_gram p g.node g.arity g.out).2 k j he
            change R p (D p (clockCut p g k) (L p (ffO6LadderCount k) (clockCell p g k))) _ = _
            rw [r181AlgebraAdd_rep,r181AlgebraScale_rep,clockCell_read,hz,
                omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zeroVector,
                omegaHaarCompletion_add_zero]
        constructor
        · intro h
          have hlt : ltp k j := TreeN.lt_of_succ_le h
          exact (step (TreeN.ne_of_lt hlt)).trans (ih.1 (TreeN.le_of_lt hlt))
        · intro h
          rcases TreeN.le_or_lt k j with he | he
          · obtain rfl := TreeN.le_antisymm he (TreeN.le_of_lt_succ h)
            rw [clockCut,r181AlgebraAdd_rep,ih.1 (TreeN.le_refl _),r181AlgebraScale_rep,
                clockCell_read,ff_o6_lateral_unit,omegaHaarCompletion_scale_one,
                omegaHaarCompletion_zero_add]
          · exact (step (TreeN.ne_of_lt he).symm).trans (ih.2 he)

theorem clockCut_positive (p : N) (g : FFLateralSite) (k : TreeN) (x : H p) :
    𝟘 ≤ B p x (R p (clockCut p g k) x) := by
    induction k with
    | nil =>
        change 𝟘 ≤ B p x (R p (Z p) x)
        rw [r181AlgebraZero_rep,omegaHaarCompletion_pair_zero_right]
        exact TreeR.le_refl _
    | cons h k ih =>
        cases h
        have hn : (𝟘 : F) ≤ ffO6LadderCount k := by
            change ofQ (𝟘 : QStar) ≤ ofQ (natCast k)
            exact TreeR.ofQ_le_ofQ (TOField.natCast_nonneg _)
        have hp := TreeR.mul_le_mul_of_nonneg_left hn (omegaReal_square_nonneg (B p (X p g k) x))
        rw [mul_zero] at hp
        rw [clockCut,r181AlgebraAdd_rep,r181AlgebraScale_rep,clockCell_read,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p x (X p g k)]
        have hh := TreeR.add_le_add ih hp
        rw [zero_add] at hh
        exact hh

theorem globalClock_first (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (a : Alg p) (k : TreeN) (hk : ltp o k)
    (ha : globalClock p g hg a = clockBracket p g k a) :
    R p (globalClock p g hg a) (X p g o) = R p (clockCut p g k) (R p a (X p g o)) := by
    have hz : ffO6LadderCount o = 𝟘 := ofQ_zero
    rw [ha,clockBracket,r181AlgebraAdd_rep,r181AlgebraScale_rep,r181AlgebraMul_rep,
        r181AlgebraMul_rep,(clockCut_mode p g k o).2 hk,hz,r181AlgebraRep_scale,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]

theorem globalClock_ground (p : N) (g : FFLateralSite) (hg : g.arity = o) (a : Alg p) :
    𝟘 ≤ fullVac p g (M p (J p a) (globalClock p g hg a)) := by
    obtain ⟨k,hk⟩ := globalClock_eventually p g hg a
    unfold fullVac r185VectorState
    rw [r181AlgebraMul_rep,← r181AlgebraStar_adjoint,
        globalClock_first p g hg a (s k) (TreeN.zero_lt_succ _) (hk _ (TreeN.le_succ _))]
    exact clockCut_positive _ _ _ _

theorem globalClock_nontrivial (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    R p (globalClock p g hg (swap p g)) (X p g o) = X p g (s o) := by
    obtain ⟨k,hk⟩ := globalClock_eventually p g hg (swap p g)
    have hh : R p (swap p g) (X p g o) = X p g (s o) := by
        rw [swap_read]
        exact ff_cycle_advance p _ (ff_buffer_arm_gram p g.node g.arity g.out) _ _
            (TreeN.zero_lt_succ _)
    let l := s (TreeN.maxN (s o) k)
    have hl := TreeN.le_trans (TreeN.le_maxN_right (s o) k) (TreeN.le_succ _)
    have hi : ltp (s o) l := TreeN.lt_of_le_of_lt (TreeN.le_maxN_left _ _) (TreeN.lt_succ_self _)
    have h1 : ffO6LadderCount (s o) = 𝟙 := by
        change ofQ ((𝟙 : QStar) + 𝟘) = _
        rw [add_zero,ofQ_one]
    rw [globalClock_first p g hg _ l (TreeN.zero_lt_succ _) (hk l hl),hh,
        (clockCut_mode p g l (s o)).2 hi,h1,omegaHaarCompletion_scale_one]

theorem globalClock_stationary (p : N) (g : FFLateralSite) (hg : g.arity = o) (a : Alg p) :
    fullVac p g (globalClock p g hg a) = 𝟘 := by
    obtain ⟨k,hk⟩ := globalClock_eventually p g hg a
    have hz : ffO6LadderCount o = 𝟘 := ofQ_zero
    unfold fullVac r185VectorState
    rw [globalClock_first p g hg a (s k) (TreeN.zero_lt_succ _) (hk _ (TreeN.le_succ _)),
        ← clockCut_star p g (s k),← r181AlgebraStar_adjoint,
        (clockCut_mode p g (s k) o).2 (TreeN.zero_lt_succ _), hz,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_pair_zero_left]

theorem clockCut_arm (p : N) (g : FFLateralSite) (k : TreeN) (x : Arm p g)
    (hx : FFO6WindowCore p g k (read x)) :
    R p (clockCut p g k) (read x) = read ((clock p g).run x) := by
    have aux (y : H p) (hy : FFO6WindowCore p g k y) :
        ∀ z : Arm p g, read z = y → R p (clockCut p g k) y = read ((clock p g).run z) := by
        induction hy with
        | zero =>
            intro z hz
            have he := read_injective z (nullvec p g) (hz.trans nullvec_read.symm)
            rw [he,run_null,nullvec_read,← omegaHaarCompletion_scale_zero p (X p g o),
                r181AlgebraRep_scale,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]
        | mode j hj =>
            intro z hz
            have he := read_injective z (mode p g j) hz
            rw [he,(clockCut_mode p g k j).2 hj]
            exact (number_mode j).symm
        | scale c hy ih =>
            intro z hz
            let t : Arm p g := put ⟨k,_,hy⟩
            have he := read_injective z (stretch c t) (hz.trans (stretch_read c t).symm)
            rw [he,run_scale,stretch_read,r181AlgebraRep_scale,ih t rfl]
        | add hy hw iy iw =>
            intro z hz
            let t : Arm p g := put ⟨k,_,hy⟩
            let v : Arm p g := put ⟨k,_,hw⟩
            have he := read_injective z (plus t v) (hz.trans (plus_read t v).symm)
            rw [he,run_add,plus_read,r181AlgebraRep_add,iy t rfl,iw v rfl]
    exact aux _ hx x rfl

theorem globalClock_arm (p : N) (g : FFLateralSite) (hg : g.arity = o) (a : Alg p)
    (b : Op p g) (hab : ∀ x : Arm p g, R p a (read x) = read (b.run x)) (x : Arm p g) :
    R p (globalClock p g hg a) (read x) = read ((comm b).run x) := by
    obtain ⟨k,hk⟩ := globalClock_eventually p g hg a
    obtain ⟨i,hi⟩ := arm_support x
    obtain ⟨j,hj⟩ := arm_support (b.run x)
    let l := TreeN.maxN (TreeN.maxN i j) k
    have hy : leq (TreeN.maxN i j) l := TreeN.le_maxN_left _ _
    have hx := core_mono (TreeN.le_trans (TreeN.le_maxN_left i j) hy) hi
    have hb := core_mono (TreeN.le_trans (TreeN.le_maxN_right i j) hy) hj
    rw [hk l (TreeN.le_maxN_right _ _),clockBracket,r181AlgebraAdd_rep,r181AlgebraScale_rep,
        r181AlgebraMul_rep,r181AlgebraMul_rep,hab,clockCut_arm p g l x hx,
        clockCut_arm p g l _ hb,hab]
    dsimp only [comm,sum,scale,prod]
    rw [plus_read,stretch_read]

end LocalStar.Rootless.PaperG.Dynamics
