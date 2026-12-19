import GStateSelectionDraft
import Phase3_0118.RegionalAccess
import Rootless_Global.G717HaarRegionalDynamics

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "I" => OmegaHaarAnchorIndex
local notation "K" => TreeR QStar
local notation "A" => R181ResponseAlgebra
local notation "C" => r181AlgebraClass
local notation "M" => r181AlgebraMul
local notation "S" => r181AlgebraStar
local notation "L" => r181AlgebraScale
local notation "D" => r181AlgebraAdd
local notation "U" => r181AlgebraOne
local notation "W" => List (I × I)
local notation "H" => r186HistoryAlgebra
local notation "T" => r186HistoryHeisenberg
local notation "R" => (fun p a => r181AlgebraClass p (r186ReflectionExpr a))
local notation "Q" => (fun p a => r181AlgebraClass p (R181ResponseExpr.sector a))

theorem g_tick_reflection (p : N) (a : I) : M p (R p a) (R p a) = U p := by
    apply r181AlgebraRep_injective p
    funext u
    change r181ResponseEval p (r186ReflectionExpr a) (r181ResponseEval p (r186ReflectionExpr a) u) = u
    rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,omegaHaarCompletion_reflection_involution]

theorem g_tick_cons (p : N) (a b : I) (w : W) :
    H p ((a,b)::w) = M p (M p (R p a) (R p b)) (H p w) := rfl

theorem g_tick_append (p : N) (w v : W) : H p (w ++ v) = M p (H p w) (H p v) := by
    induction w with
    | nil => exact (r181AlgebraOne_mul p (H p v)).symm
    | cons ab w ih =>
        obtain ⟨a,b⟩ := ab
        rw [List.cons_append,g_tick_cons,g_tick_cons,ih,← r181AlgebraMul_assoc p _ (H p w) (H p v)]

theorem g_tick_unitary_left (p : N) (w : W) : M p (S p (H p w)) (H p w) = U p := by
    apply r181AlgebraRep_injective p
    funext u
    exact r186History_star_left p w u

private theorem g_tick_cancel (p : N) (x y z : A p) (h : M p x y = U p) :
    M p x (M p y z) = z := by
    rw [← r181AlgebraMul_assoc,h,r181AlgebraOne_mul]

theorem g_tick_unitary_right (p : N) (w : W) : M p (H p w) (S p (H p w)) = U p := by
    induction w with
    | nil => exact r181AlgebraOne_mul p (U p)
    | cons ab w ih =>
        obtain ⟨a,b⟩ := ab
        rw [g_tick_cons,r181AlgebraStar_mul,r181AlgebraStar_mul,
            r181AlgebraMul_assoc,g_tick_cancel p _ _ _ ih]
        change M p (M p (R p a) (R p b)) (M p (R p b) (R p a)) = _
        rw [r181AlgebraMul_assoc,g_tick_cancel p _ _ _ (g_tick_reflection p b),g_tick_reflection]

def gTickReverse (w : W) : W := w.reverse.map Prod.swap

theorem g_tick_reverse (p : N) (w : W) : H p (gTickReverse w) = S p (H p w) := by
    induction w with
    | nil => rfl
    | cons ab w ih =>
        obtain ⟨a,b⟩ := ab
        have hh : gTickReverse ((a,b)::w) = gTickReverse w ++ [(b,a)] := by
            unfold gTickReverse
            rw [List.reverse_cons,List.map_append]
            rfl
        rw [hh,g_tick_append,ih,g_tick_cons p b a,g_tick_cons p a b,
            r181AlgebraStar_mul,r181AlgebraStar_mul]
        rw [show H p [] = U p from rfl,r181AlgebraMul_one]
        rfl

theorem g_tick_empty (p : N) (x : A p) : T p [] x = x := by
    change M p (U p) (M p x (U p)) = x
    rw [r181AlgebraOne_mul,r181AlgebraMul_one]

theorem g_tick_comp (p : N) (w v : W) (x : A p) : T p (w ++ v) x = T p v (T p w x) := by
    unfold r186HistoryHeisenberg
    rw [g_tick_append,r181AlgebraStar_mul]
    simp only [r181AlgebraMul_assoc]

private theorem g_tick_identity (p : N) (w : W) (h : H p w = U p) (x : A p) : T p w x = x := by
    unfold r186HistoryHeisenberg
    rw [h,show S p (U p) = U p from rfl,r181AlgebraOne_mul,r181AlgebraMul_one]

theorem g_tick_inverse (p : N) (w : W) (x : A p) :
    T p (gTickReverse w) (T p w x) = x ∧ T p w (T p (gTickReverse w) x) = x := by
    rw [← g_tick_comp,← g_tick_comp]
    constructor
    · apply g_tick_identity
      rw [g_tick_append,g_tick_reverse,g_tick_unitary_right]
    · apply g_tick_identity
      rw [g_tick_append,g_tick_reverse,g_tick_unitary_left]

theorem g_tick_one (p : N) (w : W) : T p w (U p) = U p := by
    unfold r186HistoryHeisenberg
    rw [r181AlgebraOne_mul,g_tick_unitary_left]

theorem g_tick_add (p : N) (w : W) (x y : A p) : T p w (D p x y) = D p (T p w x) (T p w y) := by
    unfold r186HistoryHeisenberg
    rw [r181AlgebraAdd_mul,r181AlgebraMul_add]

theorem g_tick_scale (p : N) (w : W) (s : K) (x : A p) : T p w (L p s x) = L p s (T p w x) := by
    unfold r186HistoryHeisenberg
    apply r181AlgebraRep_injective p
    funext u
    simp only [r181AlgebraMul_rep,r181AlgebraScale_rep,r181AlgebraRep_scale]

theorem g_tick_mul (p : N) (w : W) (x y : A p) : T p w (M p x y) = M p (T p w x) (T p w y) := by
    unfold r186HistoryHeisenberg
    simp only [r181AlgebraMul_assoc]
    rw [g_tick_cancel p _ _ _ (g_tick_unitary_right p w)]

theorem g_tick_star (p : N) (w : W) (x : A p) : T p w (S p x) = S p (T p w x) := by
    unfold r186HistoryHeisenberg
    rw [r181AlgebraStar_mul,r181AlgebraStar_mul,r181AlgebraStar_involutive,r181AlgebraMul_assoc]

theorem g_tick_fixed_iff (p : N) (w : W) (x : A p) :
    T p w x = x ↔ M p x (H p w) = M p (H p w) x := by
    unfold r186HistoryHeisenberg
    constructor
    · intro h
      have hh := congrArg (M p (H p w)) h
      rw [g_tick_cancel p _ _ _ (g_tick_unitary_right p w)] at hh
      exact hh
    · intro h
      rw [h,g_tick_cancel p _ _ _ (g_tick_unitary_left p w)]

theorem g_tick_reflect_iff (p : N) (a b : I) :
    M p (Q p a) (R p b) = M p (R p b) (Q p a) ↔ p3accBoundaryAlphabet a b := by
    rw [← p3acc_boundary_reflection_commute_iff p a b]
    constructor
    · intro h u
      rw [← r186ReflectionExpr_eval,← r186ReflectionExpr_eval]
      exact congrFun (congrArg (r181AlgebraRep p) h) u
    · intro h
      apply r181AlgebraRep_injective p
      funext u
      have hh := h u
      rw [← r186ReflectionExpr_eval,← r186ReflectionExpr_eval] at hh
      exact hh

theorem g_tick_cross_iff (p : N) (a b : I) :
    T p [(a,b)] (Q p a) = Q p a ↔ ¬ (R251Cross a b ∨ R251Cross b a) := by
    have hc : M p (Q p a) (R p a) = M p (R p a) (Q p a) :=
        (g_tick_reflect_iff p a a).mpr ((p3acc_boundary_sector_commute_iff p a a).mp (fun _ => rfl))
    rw [g_tick_fixed_iff,g_tick_cons,show H p [] = U p from rfl,r181AlgebraMul_one,
        ← r181AlgebraMul_assoc,hc,r181AlgebraMul_assoc,r181AlgebraMul_assoc]
    constructor
    · intro h
      have hh := congrArg (M p (R p a)) h
      rw [g_tick_cancel p _ _ _ (g_tick_reflection p a),g_tick_cancel p _ _ _ (g_tick_reflection p a)] at hh
      exact (g_tick_reflect_iff p a b).mp hh
    · intro h
      rw [(g_tick_reflect_iff p a b).mpr h]

theorem g_tick_nontrivial (p : N) : ∃ a b, T p [(a,b)] (Q p a) ≠ Q p a := by
    obtain ⟨a,b,u,h⟩ := omegaHaarCompletion_has_noncommuting_sectors p
    refine ⟨a,b,?_⟩
    intro he
    apply h
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mpr
    exact (p3acc_boundary_sector_commute_iff p a b).mpr ((g_tick_cross_iff p a b).mp he) u

theorem g_tick_mix (p : N) (w : W) (r : K) (x : A p) :
    gStateMix p r (T p w x) = gStateMix p r x := by
    unfold r186HistoryHeisenberg gStateMix
    rw [← r181AlgebraMul_assoc,g_spine_isometry_invariant p _ _ (g_tick_unitary_left p w),
        g_escape_isometry_invariant p _ _ (g_tick_unitary_left p w)]

def gTickRepeat (w : W) : TreeN → W
    | [] => []
    | _::n => gTickRepeat w n ++ w

private theorem g_tick_repeat_add (w : W) (m n : TreeN) :
    gTickRepeat w (m + n) = gTickRepeat w n ++ gTickRepeat w m := by
    induction m with
    | nil =>
        change gTickRepeat w (TreeN.zero + n) = gTickRepeat w n ++ []
        rw [TreeN.zero_add,List.append_nil]
    | cons c m ih =>
        cases c
        change gTickRepeat w (TreeN.succ m + n) = _
        rw [TreeN.succ_add]
        change gTickRepeat w (m + n) ++ w = gTickRepeat w n ++ (gTickRepeat w m ++ w)
        rw [ih,List.append_assoc]

def gTickWord (w : W) (z : TreeZ) : W :=
    gTickRepeat w z.pos ++ gTickReverse (gTickRepeat w z.neg)

local notation:max "F" p:arg w:arg n:arg => r186HistoryHeisenberg p (gTickRepeat w n)
def gTickTime (p : N) (w : W) (z : TreeZ) := T p (gTickWord w z)

local notation "Z" => gTickTime

private theorem g_tick_fadd (p : N) (w : W) (m n : TreeN) (x : A p) :
    F p w (m+n) x = F p w m (F p w n x) := by
    rw [g_tick_repeat_add,g_tick_comp]

private theorem g_tick_injective (p : N) (w : W) (x y : A p) (h : T p w x = T p w y) : x = y := by
    rw [← (g_tick_inverse p w x).1,h,(g_tick_inverse p w y).1]

private theorem g_tick_balance (p : N) (w : W) (z : TreeZ) (x : A p) :
    F p w z.neg (Z p w z x) = F p w z.pos x := by
    unfold gTickTime gTickWord
    rw [g_tick_comp]
    exact (g_tick_inverse p _ _).2

theorem g_tick_time_add (p : N) (w : W) (s t : TreeZ) (x : A p) :
    Z p w (s+t) x = Z p w s (Z p w t x) := by
    let m := s.pos + t.pos
    let n := s.neg + t.neg
    have h : (s+t).pos + n = m + (s+t).neg := TreeZ.mkZ_pairEq m n
    apply g_tick_injective p (gTickRepeat w ((s+t).neg + n))
    rw [TreeN.add_comm (s+t).neg n,g_tick_fadd,g_tick_balance,← g_tick_fadd,
        TreeN.add_comm n (s+t).pos,h,TreeN.add_comm m (s+t).neg,
        TreeN.add_comm n (s+t).neg,g_tick_fadd p w (s+t).neg m,g_tick_fadd p w (s+t).neg n]
    unfold m n
    rw [TreeN.add_comm s.neg t.neg,g_tick_fadd p w t.neg s.neg,g_tick_balance,
        ← g_tick_fadd p w t.neg s.pos,TreeN.add_comm t.neg s.pos,
        g_tick_fadd p w s.pos t.neg,g_tick_balance,g_tick_fadd p w s.pos t.pos]

theorem g_tick_time_zero (p : N) (w : W) (x : A p) : Z p w 𝟘 x = x :=
    g_tick_empty p x

theorem g_tick_time_one (p : N) (w : W) (x : A p) : Z p w 𝟙 x = T p w x := by
    change T p (w ++ []) x = _
    rw [List.append_nil]

theorem g_tick_time_inverse (p : N) (w : W) (s : TreeZ) (x : A p) :
    Z p w (-s) (Z p w s x) = x ∧ Z p w s (Z p w (-s) x) = x := by
    rw [← g_tick_time_add,← g_tick_time_add,neg_add_cancel,add_neg_cancel,g_tick_time_zero]
    exact ⟨rfl,rfl⟩

theorem g_tick_time_mix (p : N) (w : W) (s : TreeZ) (r : K) (x : A p) :
    gStateMix p r (Z p w s x) = gStateMix p r x :=
    g_tick_mix p (gTickWord w s) r x

theorem g_tick_time_nontrivial (p : N) : ∃ w : W, ∃ x : A p, Z p w 𝟙 x ≠ Z p w 𝟘 x := by
    obtain ⟨a,b,h⟩ := g_tick_nontrivial p
    refine ⟨[(a,b)],Q p a,?_⟩
    rw [g_tick_time_one,g_tick_time_zero]
    exact h

theorem g_tick_time_implementer_local (p : N) (d : R185Region) (w : W)
    (h : r186HistoryAllowed d w) (s : TreeZ) : r185RegionAlgebra p d (H p (gTickWord w s)) := by
    have hh (n : TreeN) : r185RegionAlgebra p d (H p (gTickRepeat w n)) := by
        induction n with
        | nil => exact r186HistoryAlgebra_local p d [] (fun _ hx => nomatch hx)
        | cons c n ih =>
            change r185RegionAlgebra p d (H p (gTickRepeat w n ++ w))
            rw [g_tick_append]
            exact r185RegionAlgebra_mul p d _ _ ih (r186HistoryAlgebra_local p d w h)
    unfold gTickWord
    rw [g_tick_append,g_tick_reverse]
    exact r185RegionAlgebra_mul p d _ _ (hh _) (r185RegionAlgebra_star p d _ (hh _))

theorem g_tick_time_local (p : N) (d : R185Region) (w : W) (h : r186HistoryAllowed d w)
    (s : TreeZ) (x : A p) : r185RegionAlgebra p d (Z p w s x) ↔ r185RegionAlgebra p d x := by
    have hh (t : TreeZ) (y : A p) (hy : r185RegionAlgebra p d y) :
        r185RegionAlgebra p d (Z p w t y) := by
        have hT := g_tick_time_implementer_local p d w h t
        exact r185RegionAlgebra_mul p d _ _ (r185RegionAlgebra_star p d _ hT)
            (r185RegionAlgebra_mul p d _ _ hy hT)
    constructor
    · intro hx
      have hy := hh (-s) _ hx
      rw [(g_tick_time_inverse p w s x).1] at hy
      exact hy
    · exact hh s x

theorem g_tick_time_correlations (p : N) (w : W) (s : TreeZ) (r : K) (x y z : A p) :
    gStateMix p r (M p (M p x (Z p w s y)) z) = gStateMix p r (M p (M p x y) z) := by
    have hv (t : W) : gSpine p (T p t y) = gSpine p y := by
        unfold r186HistoryHeisenberg
        rw [← r181AlgebraMul_assoc,g_spine_isometry_invariant p _ _ (g_tick_unitary_left p t)]
    have he (t : W) : gEscape p (T p t y) = gEscape p y := by
        unfold r186HistoryHeisenberg
        rw [← r181AlgebraMul_assoc,g_escape_isometry_invariant p _ _ (g_tick_unitary_left p t)]
    unfold gStateMix gTickTime
    simp only [g_spine_mul,g_escape_mul,hv,he]

end LocalStar.Rootless
