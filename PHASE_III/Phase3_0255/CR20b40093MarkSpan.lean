import Phase3_0255.CR20b40093UniformGap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.MarkGap CNNA.UniformGap

namespace CNNA.MarkSpan

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => OmegaOrientedEdge o
local notation "P" => omegaParent o
local notation "S" => omegaStep o
local notation "C" => r164EdgeCoord
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "R" => r73HaarSqDist
local notation "G" => r164EdgeProjection
local notation "U" => r163EdgeUnit
local notation "Y" => omegaHaarCompletion_energy
local notation "L" => omegaEdgeExhaustion
local notation "A" => omegaHaarCompletion_add
local notation "T" => omegaHaarCompletion_scale
local notation "M" => r173MarkingB
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (p : N)

theorem mode_error (v : N) (c : TreeN) (m : r173Marking c) :
    R p (U p (v,c)) (M p v c m) = r164MarkedShellReciprocal m.right := by
    have he : InL (v,c) (r164MarkedShellEdges (S v c) m.right) := by
        unfold r164MarkedShellEdges
        rw [omegaParent_step,omegaIncoming_step]
        exact Or.inl rfl
    have h := r167MarkedShell_mode_pair_self p _ _ m.right_nodup _ he
    have h' := h
    rw [r164MarkedShellProjector_selfAdjoint, r164MarkedShellProjector_idem _ _ _ m.right_nodup] at h'
    rw [sq,r173MarkingB,h,h',r163EdgeUnit_pair_self,add_neg_cancel,neg_zero,add_zero,
        neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem size (n : TreeN) : countL (omegaSelectedChildIndices n) = s n := by
    have hc (j : TreeN) : countL (Child.enum j) = j := by
        induction j using TreeN.induction with
        | h0 => rfl
        | hs j ih =>
            unfold TreeN.succ UnaryPath.extend
            rw [Child.enum.eq_2,countL_appL,countL_mapL,ih]
            exact TreeN.add_one j
    rw [omegaSelectedChildIndices,countL_mapL,hc]

def mark (c n : TreeN) : r173Marking c :=
    ⟨[c],omegaSelectedChildIndices n,⟨(fun h => nomatch h),True.intro⟩,
      omegaSelectedChildIndices_nodup n,Or.inl rfl,TreeN.lt_succ_self o,
      by rw [size]; exact TreeN.lt_of_le_of_lt (TreeN.zero_le n) (TreeN.lt_succ_self n)⟩

theorem finite_test (x y : V p) (k : TreeN) (h : R p x y ≤ ofQ (eps k))
    (l : List E) (hl : NodupL l) :
    omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyCompletion_pinned p x).potential v +
        -(omegaHaarNamedEnergyCompletion_pinned p y).potential v) l ≤ ofQ (eps k) := by
    rw [← omegaHaarCompletion_difference_pinned]
    exact TreeR.le_trans ((omegaHaarCompletion_energy_exact p (D p x y)).1 _ ⟨l,hl,rfl⟩) h

theorem edge_limit (v : N) (c : TreeN) :
    OmegaHaarCompletionConverges p (fun n => M p v c (mark c n)) (U p (v,c)) := by
    intro k
    refine ⟨twoPow k, fun n hn => finite_test p _ _ k ?_⟩
    rw [mode_error,r164MarkedShellReciprocal]
    change ofQ (inv (natCast (s (countL (omegaSelectedChildIndices n))))) ≤ ofQ (eps k)
    rw [size]
    have hp : (𝟘 : QStar) < natCast (twoPow k) :=
        TOField.natCast_pos (TreeN.lt_of_le_of_lt (TreeN.zero_le k) (lt_twoPow k))
    exact ofQ_le_ofQ (TOField.inv_le_inv hp
      (TOField.natCast_le (TreeN.le_trans hn (TreeN.le_trans (TreeN.le_succ n) (TreeN.le_succ (s n))))))

theorem projection_error (x : V p) (n : TreeN) :
    R p x (G p (L n) x) = Y p x + -area p x (L n) := by
    have h : B p (G p (L n) x) (G p (L n) x) = B p x (G p (L n) x) := by
        rw [r164EdgeProjection_selfAdjoint,r164EdgeProjection_idem _ _ (omegaEdgeExhaustion_nodup n)]
    rw [sq,h,add_neg_cancel,neg_zero,add_zero,omegaHaarCompletion_pair_self,
      r164EdgeProjection,r164EdgeSum_pair_right]
    rfl

theorem exhaustion (x : V p) :
    OmegaHaarCompletionConverges p (fun n => G p (L n) x) x := by
    have h := converges_add (omegaRealConverges_constant (Y p x))
      (converges_neg (omegaHaarCompletion_exhaustion_converges p x))
    rw [add_neg_cancel] at h
    intro k
    obtain ⟨j,hj⟩ := h k
    refine ⟨j,fun n hn => finite_test p _ _ k ?_⟩
    have hh := (hj n hn).1
    rw [zero_add] at hh
    rw [projection_error,area_eq]
    exact hh

theorem total (F : V p → Prop) (hz : F (Z p))
    (ha : ∀ x y, F x → F y → F (A p x y)) (ht : ∀ t x, F x → F (T p t x))
    (hc : ∀ xs x, (∀ n, F (xs n)) → OmegaHaarCompletionConverges p xs x → F x)
    (hm : ∀ v c n, F (M p v c (mark c n))) (x : V p) : F x := by
    have hu (e : E) : F (U p e) := hc _ _ (hm e.1 e.2) (edge_limit p e.1 e.2)
    apply hc _ _ _ (exhaustion p x)
    intro n
    unfold r164EdgeProjection
    induction L n with
    | nil => exact hz
    | cons e l ih => exact ha _ _ (ht _ _ (hu e)) ih

theorem radius (xs : TreeN → V p) (x : V p) (h : OmegaHaarCompletionConverges p xs x) :
    ConvergesTo (fun n => R p x (xs n)) 𝟘 := by
    intro k
    obtain ⟨j,hj⟩ := h k
    refine ⟨j,fun n hn => ?_⟩
    rw [zero_add]
    refine ⟨?_,?_⟩
    · apply (omegaHaarCompletion_energy_exact p (D p x (xs n))).2
      rintro _ ⟨l,hl,rfl⟩
      rw [omegaHaarCompletion_difference_pinned]
      exact hj n hn l hl
    · have h' := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p (D p x (xs n)))
          (ofQ_le_ofQ (eps_nonneg k))
      rw [ofQ_zero,zero_add] at h'
      exact h'

theorem scaled_limit (xs : TreeN → V p) (x : V p) (h : OmegaHaarCompletionConverges p xs x) (t : K) :
    OmegaHaarCompletionConverges p (fun n => T p t (xs n)) (T p t x) := by
    have hh := converges_mul (omegaRealConverges_constant (t*t)) (radius p xs x h)
    rw [mul_zero] at hh
    intro k
    obtain ⟨j,hj⟩ := hh k
    refine ⟨j,fun n hn => finite_test p _ _ k ?_⟩
    have he : D p (T p t x) (T p t (xs n)) = T p t (D p x (xs n)) := by
        apply omegaHaarCompletion_pair_ext
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]
    have hm := (hj n hn).1
    rw [zero_add] at hm
    rw [r73HaarSqDist,he,omegaHaarCompletion_energy_scale]
    exact hm

theorem sub_limit (xs ys : TreeN → V p) (x y : V p)
    (hx : OmegaHaarCompletionConverges p xs x) (hy : OmegaHaarCompletionConverges p ys y) :
    OmegaHaarCompletionConverges p (fun n => D p (xs n) (ys n)) (D p x y) := by
    let H := omegaHaarNamedEnergyCompletion_pinned p
    have h := omegaPinnedRealStrongConverges_sub (fun n => H (xs n)) (fun n => H (ys n)) (H x) (H y) hx hy
    intro k
    obtain ⟨j,hj⟩ := h k
    refine ⟨j,fun n hn l hl => ?_⟩
    dsimp only
    rw [omegaHaarCompletion_difference_pinned,omegaHaarCompletion_difference_pinned]
    exact hj n hn l hl

def synthesis (x : V p) (n : TreeN) : List E → V p
    | [] => Z p
    | e::l => D p (synthesis x n l) (T p (-(C p x e)) (M p e.1 e.2 (mark e.2 n)))

theorem synthesis_limit (x : V p) (l : List E) :
    OmegaHaarCompletionConverges p (fun n => synthesis p x n l) (G p l x) := by
    induction l with
    | nil =>
        intro k
        refine ⟨o,fun _ _ => finite_test p (Z p) (Z p) k ?_⟩
        rw [sq,add_neg_cancel,← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg k)
    | cons e l ih =>
        have he : G p (e::l) x = D p (G p l x) (T p (-(C p x e)) (U p e)) := by
            apply omegaHaarCompletion_pair_ext
            intro z
            rw [r164EdgeProjection,r164EdgeSum,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
                omegaHaarCompletion_pair_scale_right,neg_mul,neg_neg,add_comm]
            rfl
        rw [he]
        exact sub_limit p _ _ _ _ ih (scaled_limit p _ _ (edge_limit p e.1 e.2) (-(C p x e)))

theorem dense (x : V p) (k : TreeN) :
    ∃ j n, R p x (synthesis p x n (L j)) ≤ ofQ (eps k) := by
    obtain ⟨j,hj⟩ := exhaustion p x (s (s k))
    obtain ⟨n,hn⟩ := synthesis_limit p x (L j) (s (s k))
    let y := G p (L j) x
    let z := synthesis p x n (L j)
    let f := fun t => (omegaHaarNamedEnergyCompletion_pinned p t).potential
    refine ⟨j,n,?_⟩
    apply (omegaHaarCompletion_energy_exact p (D p x z)).2
    rintro _ ⟨l,hl,rfl⟩
    rw [omegaHaarCompletion_difference_pinned]
    have h := omegaRealEnergyOn_triangle (fun v => f x v + -f y v) (fun v => f y v + -f z v) l
    have hh := TreeR.le_trans h (TreeR.add_le_add
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hj j (TreeN.le_refl j) l hl))
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hn n (TreeN.le_refl n) l hl)))
    have he : (fun v => f x v + -f y v + (f y v + -f z v)) =
        (fun v => f x v + -f z v) := by
        funext v
        rw [add_assoc,← add_assoc (-f y v),add_comm (-f y v),add_neg_cancel,zero_add]
    rw [he,omegaRealFourEps_shift k] at hh
    exact hh

end CNNA.MarkSpan
