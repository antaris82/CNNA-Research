import Phase3_0205.FoilO6CutoffPhase

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "P" => ffO6AgePrefix
local notation "L" => ffLateralLimit
local notation "I" => cnnaMemory_iter

private theorem rewind_iter_self (p : N) (f : V p → V p) (m : TreeN) (x : V p) :
    I p f m (f x) = f (I p f m x) := by
    induction m with
    | nil => rfl
    | cons h m ih =>
        cases h
        change f (I p f m (f x)) = f (f (I p f m x))
        rw [ih]

theorem ff_o6_rewind_cancel (p : N) (f b : V p → V p)
    (hi : ∀ x, b (f x) = x) (m j : TreeN) (x : V p) :
    I p b m (I p f (m+j) x) = I p f j x := by
    induction m with
    | nil => rfl
    | cons h m ih =>
        cases h
        change I p b (s m) (I p f (s m + j) x) = I p f j x
        rw [TreeN.succ_add]
        change b (I p b m (f (I p f (m+j) x))) = I p f j x
        rw [← rewind_iter_self p b m, hi, ih]

theorem ff_o6_rewind_packet (p : N) (g : FFLateralSite) (t : F) (m j : TreeN) :
    I p (L p g true) m (ffO6CutoffPacket p g t (m+j)) = ffO6CutoffPacket p g t j := by
    unfold ffO6CutoffPacket
    rw [← TreeN.add_succ]
    exact ff_o6_rewind_cancel p _ _ (ff_lateral_limit_inverse p g false) m (s j) _

theorem ff_o6_rewind_cutoff_exact (p : N) (g : FFLateralSite) (t u : F) (m j k : TreeN) :
    P p g k (I p (L p g true) m (ffO6CutoffPacket p g t (m+j))) =
      P p g k (I p (L p g true) m (ffO6CutoffPacket p g u (m+j))) ↔
        TreeN.PathLE k (s j) ∨ t = u := by
    rw [ff_o6_rewind_packet p g t,ff_o6_rewind_packet p g u]
    exact ff_o6_cutoff_phase_eq_iff p g t u j k

theorem ff_o6_rewind_root_early_blind (p : N) (g : FFLateralSite) (t u : F) (m n : TreeN)
    (hm : TreeN.PathLE m n) :
    P p g (s o) (I p (L p g true) m (ffO6CutoffPacket p g t n)) =
      P p g (s o) (I p (L p g true) m (ffO6CutoffPacket p g u n)) := by
    obtain ⟨j,hj⟩ := TreeN.exists_of_le hm
    rw [hj]
    exact (ff_o6_rewind_cutoff_exact p g t u m j (s o)).2
      (Or.inl (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.PathLE.zero_le j)))

private theorem rewind_source_read (p : N) (g : FFLateralSite) (t : F) :
    B p (X p g o) (P p g (s o) (ffO6SeamPacket p g t)) = t := by
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    have hz : B p (X p g o) (Y p g o) = 𝟘 :=
        ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet hh o o
    unfold ffO6AgePrefix ffO6SeamPacket
    rw [ff_o6_diagonal_read_inside p g _ _ _ (TreeN.lt_succ_self o),
        one_mul,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hz,ff_lateral_out_unit,mul_one,zero_add]

theorem ff_o6_rewind_root_sharp (p : N) (g : FFLateralSite) (t : F) (n : TreeN) :
    B p (X p g o) (P p g (s o) (I p (L p g true) (s n) (ffO6CutoffPacket p g t n))) = t := by
    have h := ff_o6_rewind_cancel p _ _ (ff_lateral_limit_inverse p g false) (s n) o
      (ffO6SeamPacket p g t)
    rw [TreeN.add_zero] at h
    change I p (L p g true) (s n) (ffO6CutoffPacket p g t n) = ffO6SeamPacket p g t at h
    rw [h]
    exact rewind_source_read p g t

theorem ff_o6_rewind_finite_agrees (p : N) (g : FFLateralSite) (t : F) (m j l : TreeN)
    (hl : TreeN.PathLT (m+j) l) :
    I p (r181ResponseEval p (r181ResponseStar (ffWindowDirection p g false l))) m
      (ffO6CutoffPacket p g t (m+j)) = ffO6CutoffPacket p g t j := by
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    let f := r181ResponseEval p (ffWindowDirection p g false l)
    let b := r181ResponseEval p (r181ResponseStar (ffWindowDirection p g false l))
    have hi (x : V p) : b (f x) = x :=
      (ff_buffer_step_inverse p g.node g.arity g.out g.inlet hh l x).1
    change I p b m _ = _
    rw [← ff_o6_cutoff_finite_history p g t (m+j) l hl, ← TreeN.add_succ,
        ff_o6_rewind_cancel p f b hi]
    have hj : TreeN.PathLT j l := TreeN.lt_of_le_of_lt (by
        rw [TreeN.add_comm m j]
        exact TreeN.le_add j m) hl
    exact ff_o6_cutoff_finite_history p g t j l hj

theorem ff_o6_rewind_finite_root_sharp (p : N) (g : FFLateralSite) (t : F) (n l : TreeN)
    (hl : TreeN.PathLT n l) :
    B p (X p g o) (P p g (s o)
      (I p (r181ResponseEval p (r181ResponseStar (ffWindowDirection p g false l))) (s n)
        (ffO6CutoffPacket p g t n))) = t := by
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    let f := r181ResponseEval p (ffWindowDirection p g false l)
    let b := r181ResponseEval p (r181ResponseStar (ffWindowDirection p g false l))
    have hi (x : V p) : b (f x) = x :=
      (ff_buffer_step_inverse p g.node g.arity g.out g.inlet hh l x).1
    have h := ff_o6_rewind_cancel p f b hi (s n) o (ffO6SeamPacket p g t)
    rw [TreeN.add_zero] at h
    change I p b (s n) (I p f (s n) (ffO6SeamPacket p g t)) = ffO6SeamPacket p g t at h
    change B p (X p g o) (P p g (s o) (I p b (s n) (ffO6CutoffPacket p g t n))) = t
    rw [← ff_o6_cutoff_finite_history p g t n l hl,h]
    exact rewind_source_read p g t

private theorem rewind_iter_add (p : N) (f : V p → V p) (m j : TreeN) (x : V p) :
    I p f (m+j) x = I p f j (I p f m x) := by
    induction m with
    | nil => rfl
    | cons h m ih =>
        cases h
        change I p f (s m + j) x = I p f j (I p f (s m) x)
        rw [TreeN.succ_add]
        change f (I p f (m+j) x) = I p f j (f (I p f m x))
        rw [ih,rewind_iter_self]

theorem ff_o6_rewind_inlet_packet (p : N) (g : FFLateralSite) (t : F) (n j : TreeN) :
    I p (L p g true) (s n + s j) (ffO6CutoffPacket p g t n) =
      A p (Y p g (s j)) (S p t (Y p g j)) := by
    rw [rewind_iter_add]
    have h := ff_o6_rewind_cancel p _ _ (ff_lateral_limit_inverse p g false) (s n) o
      (ffO6SeamPacket p g t)
    rw [TreeN.add_zero] at h
    change I p (L p g true) (s n) (ffO6CutoffPacket p g t n) = ffO6SeamPacket p g t at h
    rw [h]
    induction j with
    | nil =>
        change L p g true (A p (Y p g o) (S p t (X p g o))) =
          A p (Y p g (s o)) (S p t (Y p g o))
        rw [ff_lateral_limit_add,ff_lateral_limit_scale,
            (ff_lateral_limit_arrows p g o).2.2.2.2.2,
            (ff_lateral_limit_arrows p g o).2.2.2.1]
    | cons h j ih =>
        cases h
        change L p g true (I p (L p g true) (s j) (ffO6SeamPacket p g t)) =
          A p (Y p g (s (s j))) (S p t (Y p g (s j)))
        rw [ih,ff_lateral_limit_add,ff_lateral_limit_scale,
            (ff_lateral_limit_arrows p g (s j)).2.2.2.2.2,
            (ff_lateral_limit_arrows p g j).2.2.2.2.2]

theorem ff_o6_rewind_root_late_dark (p : N) (g : FFLateralSite) (t : F) (m n : TreeN)
    (hm : TreeN.PathLT (s n) m) :
    P p g (s o) (I p (L p g true) m (ffO6CutoffPacket p g t n)) = Z p := by
    obtain ⟨j,hj⟩ := TreeN.exists_of_lt hm
    rw [hj,ff_o6_rewind_inlet_packet]
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    have hz (k : TreeN) : B p (X p g o) (Y p g k) = 𝟘 :=
        ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet hh o k
    change A p (Z p)
      (S p (𝟙 * B p (X p g o) (A p (Y p g (s j)) (S p t (Y p g j)))) (X p g o)) = Z p
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hz (s j), hz j,mul_zero,add_zero,mul_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem ff_o6_rewind_root_eq_iff (p : N) (g : FFLateralSite) (t u : F) (m n : TreeN) :
    P p g (s o) (I p (L p g true) m (ffO6CutoffPacket p g t n)) =
      P p g (s o) (I p (L p g true) m (ffO6CutoffPacket p g u n)) ↔
        m ≠ s n ∨ t = u := by
    rcases TreeN.lt_or_eq_or_gt m (s n) with hlt | he | hgt
    · have hne : m ≠ s n := fun h => TreeN.lt_irrefl _ (h ▸ hlt)
      exact ⟨fun _ => Or.inl hne,
        fun _ => ff_o6_rewind_root_early_blind p g t u m n (TreeN.le_of_lt_succ hlt)⟩
    · subst m
      constructor
      · intro h
        right
        exact (ff_o6_rewind_root_sharp p g t n).symm.trans
          ((congrArg (B p (X p g o)) h).trans (ff_o6_rewind_root_sharp p g u n))
      · rintro (hh | hh)
        · exact False.elim (hh rfl)
        · rw [hh]
    · have hne : m ≠ s n := fun h => TreeN.lt_irrefl _ (h ▸ hgt)
      rw [ff_o6_rewind_root_late_dark p g t m n hgt,ff_o6_rewind_root_late_dark p g u m n hgt]
      exact ⟨fun _ => Or.inl hne,fun _ => rfl⟩

theorem ff_o6_rewind_root_direct_swap (p : N) (g : FFLateralSite) (j : TreeN)
    (hj : TreeN.PathLT o j) (x : V p) :
    B p (X p g o) (P p g (s o)
      (r181ResponseEval p (ffBufferSwap p g.node g.arity
        (ffBufferWord g.arity g.out o) (ffBufferWord g.arity g.out j)) x)) = B p (X p g j) x := by
    have hu : B p (X p g o) (X p g o) = 𝟙 := ff_lateral_out_unit p g o
    have hz : B p (X p g o) (X p g j) = 𝟘 :=
      (ff_buffer_arm_gram p g.node g.arity g.out).2 o j
        (fun he => TreeN.lt_irrefl _ (he ▸ hj))
    unfold ffO6AgePrefix
    rw [ff_o6_diagonal_read_inside p g _ _ _ (TreeN.lt_succ_self o),one_mul,
        ff_buffer_eval_swap p g.node g.arity _ _ _ hu]
    change B p (X p g o) (ffJointSwap p (D p (X p g o) (X p g j)) x) = _
    unfold ffJointSwap p3jrDyad
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,hu,hz,neg_zero,add_zero,mul_one,
        omegaHaarCompletion_pair_difference_left,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem ff_o6_rewind_root_direct_packet (p : N) (g : FFLateralSite) (t : F) (n : TreeN) :
    B p (X p g o) (P p g (s o)
      (r181ResponseEval p (ffBufferSwap p g.node g.arity
        (ffBufferWord g.arity g.out o) (ffBufferWord g.arity g.out (s n)))
        (ffO6CutoffPacket p g t n))) = t := by
    rw [ff_o6_rewind_root_direct_swap p g (s n) (TreeN.zero_lt_succ n)]
    rw [← ff_o6_cutoff_packet_full p g t n (s (s n)) (TreeN.lt_succ_self (s n))]
    exact ff_o6_cutoff_signed_read p g t n (s (s n)) (TreeN.lt_succ_self (s n))

theorem ff_o6_rewind_root_fixed_swap_blind (p : N) (g : FFLateralSite) (t u : F) (n j : TreeN)
    (hj : TreeN.PathLT o j) (hoff : j ≠ s n) :
    let w := ffBufferSwap p g.node g.arity (ffBufferWord g.arity g.out o)
      (ffBufferWord g.arity g.out j)
    B p (X p g o) (P p g (s o) (r181ResponseEval p w (ffO6CutoffPacket p g t n))) =
      B p (X p g o) (P p g (s o) (r181ResponseEval p w (ffO6CutoffPacket p g u n))) := by
    dsimp only
    rw [ff_o6_rewind_root_direct_swap p g j hj (ffO6CutoffPacket p g t n),
        ff_o6_rewind_root_direct_swap p g j hj (ffO6CutoffPacket p g u n)]
    unfold ffO6CutoffPacket
    have hz : B p (X p g j) (X p g (s n)) = 𝟘 :=
      (ff_buffer_arm_gram p g.node g.arity g.out).2 j (s n) hoff
    simp only [ff_o6_seam_packet_advance,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,hz,mul_zero,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_rewind_cancel
#print axioms LocalStar.Rootless.ff_o6_rewind_packet
#print axioms LocalStar.Rootless.ff_o6_rewind_cutoff_exact
#print axioms LocalStar.Rootless.ff_o6_rewind_root_early_blind
#print axioms LocalStar.Rootless.ff_o6_rewind_root_sharp
#print axioms LocalStar.Rootless.ff_o6_rewind_finite_agrees
#print axioms LocalStar.Rootless.ff_o6_rewind_finite_root_sharp

#print axioms LocalStar.Rootless.ff_o6_rewind_inlet_packet
#print axioms LocalStar.Rootless.ff_o6_rewind_root_late_dark
#print axioms LocalStar.Rootless.ff_o6_rewind_root_eq_iff

#print axioms LocalStar.Rootless.ff_o6_rewind_root_direct_swap
#print axioms LocalStar.Rootless.ff_o6_rewind_root_direct_packet

#print axioms LocalStar.Rootless.ff_o6_rewind_root_fixed_swap_blind
