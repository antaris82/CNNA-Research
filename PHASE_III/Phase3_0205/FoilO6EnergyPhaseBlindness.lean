import Phase3_0204.FoilO6MirroredEnergy

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => ffO6WeightedWindow
local notation "K" => ffO6MirroredEnergy
local notation "T" => omegaRealTwo

private theorem ff_o6_phase_energy_add (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x y : V p) :
    K p g r m (A p x y) = A p (K p g r m x) (K p g r m y) := by
    have hh (a b c d : V p) : A p (A p a b) (A p c d) = A p (A p a c) (A p b d) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        simp only [omegaHaarCompletion_pair_add_right]
        rw [add_assoc,add_assoc,← add_assoc (B p z b),add_comm (B p z b) (B p z c),add_assoc]
    simp only [ffO6MirroredEnergy,ffO6SymmetricEnergy,ff_o6_weighted_window_add,hh]

private theorem ff_o6_phase_energy_scale (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (c : F) (x : V p) :
    K p g r m (S p c x) = S p c (K p g r m x) := by
    simp only [ffO6MirroredEnergy,ffO6SymmetricEnergy,ff_o6_weighted_window_scale,omegaHaarCompletion_scale_add]

private theorem ff_o6_mirrored_energy_outside (p : N) (g : FFLateralSite) (r : F)
    (m j : TreeN) (hj : TreeN.PathLT m j) : K p g r m (X p g j) = Z p := by
    let w := ffO6TaperWeight r m
    have hMirror : ffO6SymmetricEnergy p (ffO6SwapArms g) w m (X p g j) = Z p := by
        rw [← (ff_o6_swap_arms_modes p g j).2,ffO6SymmetricEnergy,
            ff_o6_weighted_window_annihilates_inlet,ff_o6_weighted_window_annihilates_inlet,
            ff_o6_window_zero,ff_o6_window_zero,omegaHaarCompletion_add_zero]
    rw [ffO6MirroredEnergy,hMirror,omegaHaarCompletion_add_zero]
    cases j with
    | nil => exact False.elim (TreeN.not_lt_zero _ hj)
    | cons hchild j =>
        cases hchild
        have h1 : W p g w false m (X p g (s j)) = Z p :=
            ff_o6_window_outside p g w false m (s j) (TreeN.le_of_lt hj)
        have h2 : W p g w true m (X p g (s j)) = Z p :=
            ff_o6_window_outside p g w true m j (TreeN.le_of_lt_succ hj)
        change ffO6SymmetricEnergy p g w m (X p g (s j)) = _
        rw [ffO6SymmetricEnergy,h1,h2,ff_o6_window_zero,ff_o6_window_zero,omegaHaarCompletion_add_zero]

theorem ff_o6_mirrored_energy_every_out_eigen (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) : ∃ a : F, K p g r m (X p g j) = S p a (X p g j) := by
    rcases TreeN.lt_or_eq_or_gt j m with ht | hEq | ht
    · exact ⟨_,(ff_o6_mirrored_energy_levels p g r hr m j (TreeN.le_of_lt ht)).1⟩
    · subst j
      exact ⟨_,(ff_o6_mirrored_energy_levels p g r hr m m (TreeN.le_refl m)).1⟩
    · exact ⟨𝟘,(ff_o6_mirrored_energy_outside p g r m j ht).trans (omegaHaarCompletion_scale_zero p _).symm⟩

private theorem ff_o6_phase_diagonal_of_pair (p : N) (f : V p → V p)
    (ha : ∀ a b, f (A p a b) = A p (f a) (f b))
    (hs : ∀ (t : F) b, f (S p t b) = S p t (f b))
    (a b : V p) (u v t : F) (hu : f a = S p u a) (hv : f b = S p v b)
    (hab : B p a b = 𝟘) (ht : t*t = 𝟙) :
    B p (A p a (S p t b)) (f (A p a (S p t b))) = u*B p a a+v*B p b b := by
    have hba : B p b a = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans hab
    rw [ha,hs,hu,hv,omegaHaarCompletion_scale_mul]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        hab,hba,mul_zero,add_zero,zero_add]
    rw [mul_comm t v,mul_assoc v t (t*B p b b),← mul_assoc t t (B p b b),ht,one_mul]

private theorem ff_o6_phase_energy_of_pair (p : N) (g : FFLateralSite) (r : F) (m : TreeN)
    (a b : V p) (u v t : F) (hu : K p g r m a = S p u a) (hv : K p g r m b = S p v b)
    (hab : B p a b = 𝟘) (ht : t*t = 𝟙) :
    B p (A p a (S p t b)) (K p g r m (A p a (S p t b))) = u*B p a a+v*B p b b := by
    exact ff_o6_phase_diagonal_of_pair p (K p g r m)
        (ff_o6_phase_energy_add p g r m) (ff_o6_phase_energy_scale p g r m) a b u v t hu hv hab ht

private theorem ff_o6_phase_pair_seam (p : N) (g : FFLateralSite) :
    B p (Y p g o) (X p g o) = 𝟘 :=
    ff_buffer_arms_orthogonal p g.node g.arity g.inlet g.out
        (fun h => g.separate (congrArg Child.idx h.symm)) o o

private theorem ff_o6_phase_pair_adjacent (p : N) (g : FFLateralSite) (j : TreeN) :
    B p (X p g j) (X p g (s j)) = 𝟘 := by
    apply (ff_buffer_arm_gram p g.node g.arity g.out).2
    intro h
    have hh : TreeN.PathLT j (s j) := TreeN.lt_succ_self j
    rw [← h] at hh
    exact TreeN.lt_irrefl _ hh

def ffO6SeamPacket (p : N) (g : FFLateralSite) (t : F) : V p :=
    A p (Y p g o) (S p t (X p g o))

theorem ff_o6_seam_packet_advance (p : N) (g : FFLateralSite) (t : F) (n : TreeN) :
    cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g t) =
        A p (X p g n) (S p t (X p g (s n))) := by
    induction n with
    | nil =>
        change L p g false (A p (Y p g o) (S p t (X p g o))) = A p (X p g o) (S p t (X p g (s o)))
        rw [ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g o).1,
            (ff_lateral_limit_arrows p g o).2.1]
    | cons h n ih =>
        cases h
        change L p g false (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g t)) =
            A p (X p g (s n)) (S p t (X p g (s (s n))))
        rw [ih,ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g n).2.1,
            (ff_lateral_limit_arrows p g (s n)).2.1]

theorem ff_o6_all_mirrored_energy_histories_phase_blind (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) (m n : TreeN) :
    let a := cnnaMemory_iter p (L p g false) n (ffO6SeamPacket p g 𝟙)
    let b := cnnaMemory_iter p (L p g false) n (ffO6SeamPacket p g (-𝟙))
    B p a (K p g r m a) = B p b (K p g r m b) := by
    have hp : (𝟙 : F)*𝟙 = 𝟙 := mul_one _
    have hn : (-𝟙 : F)*(-𝟙) = 𝟙 := by rw [neg_mul_neg,mul_one]
    dsimp only
    cases n with
    | nil =>
        change B p (ffO6SeamPacket p g 𝟙) (K p g r m (ffO6SeamPacket p g 𝟙)) =
            B p (ffO6SeamPacket p g (-𝟙)) (K p g r m (ffO6SeamPacket p g (-𝟙)))
        have h := ff_o6_mirrored_energy_levels p g r hr m o (TreeN.zero_le m)
        exact (ff_o6_phase_energy_of_pair p g r m _ _ _ _ _ h.2 h.1 (ff_o6_phase_pair_seam p g) hp).trans
            (ff_o6_phase_energy_of_pair p g r m _ _ _ _ _ h.2 h.1 (ff_o6_phase_pair_seam p g) hn).symm
    | cons h n =>
        cases h
        change B p (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g 𝟙))
          (K p g r m (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g 𝟙))) =
          B p (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g (-𝟙)))
          (K p g r m (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g (-𝟙))))
        rw [ff_o6_seam_packet_advance p g 𝟙 n,ff_o6_seam_packet_advance p g (-𝟙) n]
        obtain ⟨u,hu⟩ := ff_o6_mirrored_energy_every_out_eigen p g r hr m n
        obtain ⟨v,hv⟩ := ff_o6_mirrored_energy_every_out_eigen p g r hr m (s n)
        rw [ff_o6_phase_energy_of_pair p g r m _ _ u v 𝟙 hu hv (ff_o6_phase_pair_adjacent p g n) hp,
            ff_o6_phase_energy_of_pair p g r m _ _ u v (-𝟙) hu hv (ff_o6_phase_pair_adjacent p g n) hn]

theorem ff_o6_seam_packets_orthogonal (p : N) (g : FFLateralSite) :
    B p (ffO6SeamPacket p g 𝟙) (ffO6SeamPacket p g (-𝟙)) = 𝟘 := by
    have hh := ff_o6_phase_pair_seam p g
    have hv : B p (X p g o) (Y p g o) = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans hh
    simp only [ffO6SeamPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hh,hv,
        ff_lateral_in_unit,ff_lateral_out_unit,mul_zero,add_zero,zero_add,mul_one,add_neg_cancel]

theorem ff_o6_seam_quadrature_signed (p : N) (g : FFLateralSite) (t : F) :
    let a := cnnaMemory_iter p (L p g false) (s o) (ffO6SeamPacket p g t)
    B p a (ffO6Quadrature p g (fun _ => 𝟙) (s o) a) = t+t := by
    dsimp only
    rw [ff_o6_seam_packet_advance]
    let w : TreeN → F := fun _ => 𝟙
    let a := X p g o
    let b := X p g (s o)
    let q := ffO6Quadrature p g w (s o)
    have h0 : W p g w false (s o) a = S p 𝟙 b :=
        ff_o6_window_inside p g w false (s o) o (TreeN.zero_lt_succ o)
    have h1 : W p g w true (s o) b = S p 𝟙 a :=
        ff_o6_window_inside p g w true (s o) o (TreeN.zero_lt_succ o)
    have hu : W p g w false (s o) b = Z p :=
        ff_o6_window_outside p g w false (s o) (s o) (TreeN.le_refl _)
    have hd : W p g w true (s o) a = Z p :=
        ff_o6_window_lower_first p g w (s o)
    have hQa : q a = b := by
        change A p (W p g w false (s o) a) (W p g w true (s o) a) = b
        rw [h0,hd,omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_one]
    have hQb : q b = a := by
        change A p (W p g w false (s o) b) (W p g w true (s o) b) = a
        rw [hu,h1,omegaHaarCompletion_zero_add,omegaHaarCompletion_scale_one]
    have hQ (x y : V p) : q (A p x y) = A p (q x) (q y) := by
        unfold q ffO6Quadrature
        simp only [ff_o6_weighted_window_add]
        apply omegaHaarCompletion_pair_ext p
        intro z
        simp only [omegaHaarCompletion_pair_add_right]
        rw [add_assoc,add_assoc,← add_assoc (B p z (W p g w false (s o) y)),add_comm
             (B p z (W p g w false (s o) y)) (B p z (W p g w true (s o) x)),add_assoc]
    have hQscale (u : F) (x : V p) : q (S p u x) = S p u (q x) := by
        unfold q ffO6Quadrature
        simp only [ff_o6_weighted_window_scale,omegaHaarCompletion_scale_add]
    change B p (A p a (S p t b)) (q (A p a (S p t b))) = t+t
    have hab : B p a b = 𝟘 := ff_o6_phase_pair_adjacent p g o
    have hba : B p b a = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans hab
    have hA : B p a a = 𝟙 := ff_lateral_out_unit p g o
    have hB : B p b b = 𝟙 := ff_lateral_out_unit p g (s o)
    rw [hQ,hQscale,hQa,hQb]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hab,hba,hA,hB,
        mul_zero,mul_one,zero_add,add_zero]

private theorem ff_o6_phase_iter_add (p : N) (f : V p → V p)
    (hf : ∀ a b, f (A p a b) = A p (f a) (f b)) (n : TreeN) (a b : V p) :
    cnnaMemory_iter p f n (A p a b) = A p (cnnaMemory_iter p f n a) (cnnaMemory_iter p f n b) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change f (cnnaMemory_iter p f n (A p a b)) = A p (f (cnnaMemory_iter p f n a)) (f (cnnaMemory_iter p f n b))
        rw [ih,hf]

private theorem ff_o6_phase_iter_scale (p : N) (f : V p → V p)
    (hf : ∀ (t : F) a, f (S p t a) = S p t (f a)) (n : TreeN) (t : F) (a : V p) :
    cnnaMemory_iter p f n (S p t a) = S p t (cnnaMemory_iter p f n a) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change f (cnnaMemory_iter p f n (S p t a)) = S p t (f (cnnaMemory_iter p f n a))
        rw [ih,hf]

private theorem ff_o6_phase_iter_eigen (p : N) (f : V p → V p)
    (hf : ∀ (t : F) a, f (S p t a) = S p t (f a)) (a : V p) (e : F)
    (he : f a = S p e a) (n : TreeN) : ∃ t : F, cnnaMemory_iter p f n a = S p t a := by
    induction n with
    | nil =>
        refine ⟨𝟙,?_⟩
        change a = S p 𝟙 a
        rw [omegaHaarCompletion_scale_one]
    | cons h n ih =>
        cases h
        obtain ⟨t,ht⟩ := ih
        refine ⟨t*e,?_⟩
        change f (cnnaMemory_iter p f n a) = _
        rw [ht,hf,he,omegaHaarCompletion_scale_mul]

theorem ff_o6_energy_moment_histories_phase_blind (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) (m n k : TreeN) :
    let a := cnnaMemory_iter p (L p g false) n (ffO6SeamPacket p g 𝟙)
    let b := cnnaMemory_iter p (L p g false) n (ffO6SeamPacket p g (-𝟙))
    B p a (cnnaMemory_iter p (K p g r m) k a) = B p b (cnnaMemory_iter p (K p g r m) k b) := by
    let f := K p g r m
    let h := cnnaMemory_iter p f k
    have ha := ff_o6_phase_iter_add p f (ff_o6_phase_energy_add p g r m) k
    have hs := ff_o6_phase_iter_scale p f (ff_o6_phase_energy_scale p g r m) k
    have he (a : V p) (e : F) (he : f a = S p e a) : ∃ t : F, h a = S p t a :=
        ff_o6_phase_iter_eigen p f (ff_o6_phase_energy_scale p g r m) a e he k
    have hp : (𝟙 : F)*𝟙 = 𝟙 := mul_one _
    have hn : (-𝟙 : F)*(-𝟙) = 𝟙 := by rw [neg_mul_neg,mul_one]
    have hb (a b : V p) (u v : F) (hu : f a = S p u a) (hv : f b = S p v b) (hh : B p a b = 𝟘) :
        B p (A p a (S p 𝟙 b)) (h (A p a (S p 𝟙 b))) =
            B p (A p a (S p (-𝟙) b)) (h (A p a (S p (-𝟙) b))) := by
        obtain ⟨u',hu'⟩ := he a u hu
        obtain ⟨v',hv'⟩ := he b v hv
        exact (ff_o6_phase_diagonal_of_pair p h ha hs a b u' v' 𝟙 hu' hv' hh hp).trans
            (ff_o6_phase_diagonal_of_pair p h ha hs a b u' v' (-𝟙) hu' hv' hh hn).symm
    dsimp only
    cases n with
    | nil =>
        have hz := ff_o6_mirrored_energy_levels p g r hr m o (TreeN.zero_le m)
        exact hb (Y p g o) (X p g o) _ _ hz.2 hz.1 (ff_o6_phase_pair_seam p g)
    | cons t n =>
        cases t
        change B p (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g 𝟙))
          (h (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g 𝟙))) =
          B p (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g (-𝟙)))
          (h (cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g (-𝟙))))
        rw [ff_o6_seam_packet_advance p g 𝟙 n,ff_o6_seam_packet_advance p g (-𝟙) n]
        obtain ⟨u,hu⟩ := ff_o6_mirrored_energy_every_out_eigen p g r hr m n
        obtain ⟨v,hv⟩ := ff_o6_mirrored_energy_every_out_eigen p g r hr m (s n)
        exact hb _ _ u v hu hv (ff_o6_phase_pair_adjacent p g n)

theorem ff_o6_seam_buffer_phase_signed (p : N) (g : FFLateralSite) (t : F) (n : TreeN) :
    let a := cnnaMemory_iter p (L p g false) (s n) (ffO6SeamPacket p g t)
    let i := ffBufferWord g.arity g.out n
    let j := ffBufferWord g.arity g.out (s n)
    B p a (r181ResponseEval p (ffBufferSwap p g.node g.arity i j) a) = t+t := by
    dsimp only
    rw [ff_o6_seam_packet_advance]
    let a := X p g n
    let b := X p g (s n)
    let x := A p a (S p t b)
    have hA : B p a a = 𝟙 := ff_lateral_out_unit p g n
    have hB : B p b b = 𝟙 := ff_lateral_out_unit p g (s n)
    have hab : B p a b = 𝟘 := ff_o6_phase_pair_adjacent p g n
    have hba : B p b a = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans hab
    rw [ff_buffer_eval_swap p g.node g.arity (ffBufferWord g.arity g.out n)
        (ffBufferWord g.arity g.out (s n)) _ hA]
    change B p x (ffJointSwap p (D p a b) x) = t+t
    unfold ffJointSwap p3jrDyad x
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,hA,hB,hab,hba,
        mul_zero,mul_one,zero_add,add_zero,neg_zero]
    rw [mul_neg,mul_one]
    let z := PE.var o
    have hc : polyCheck ((PE.one+z*z)+ -((PE.one+ -z)*(PE.one+ -z))) (z+z) = true := by
        decide +kernel
    exact polyCheck_sound (ρ := lookup [t]) hc

theorem ff_o6_seam_finite_step_eq (p : N) (g : FFLateralSite) (t : F)
    (l : TreeN) (hl : TreeN.PathLT o l) :
    r181ResponseEval p (ffWindowDirection p g false l) (ffO6SeamPacket p g t) =
        L p g false (ffO6SeamPacket p g t) := by
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    have hX : r181ResponseEval p (ffWindowDirection p g false l) (X p g o) = X p g (s o) :=
        ff_buffer_outgoing p g.node g.arity g.out g.inlet hh l o hl
    have hY : r181ResponseEval p (ffWindowDirection p g false l) (Y p g o) = X p g o :=
        ff_buffer_admit p g.node g.arity g.out g.inlet hh l
    rw [ffO6SeamPacket,r181ResponseEval_add,r181ResponseEval_scale,hY,hX,
        ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g o).1,
        (ff_lateral_limit_arrows p g o).2.1]

theorem ff_o6_seam_packet_energy (p : N) (g : FFLateralSite) (t : F) :
    omegaHaarCompletion_energy p (ffO6SeamPacket p g t) = 𝟙+t*t := by
    have hh := ff_o6_phase_pair_seam p g
    have hv : B p (X p g o) (Y p g o) = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans hh
    rw [← omegaHaarCompletion_pair_self]
    simp only [ffO6SeamPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hh,hv,
        ff_lateral_in_unit,ff_lateral_out_unit,mul_zero,add_zero,zero_add,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_every_out_eigen
#print axioms LocalStar.Rootless.ff_o6_seam_packet_advance
#print axioms LocalStar.Rootless.ff_o6_all_mirrored_energy_histories_phase_blind

#print axioms LocalStar.Rootless.ff_o6_seam_packets_orthogonal
#print axioms LocalStar.Rootless.ff_o6_seam_quadrature_signed

#print axioms LocalStar.Rootless.ff_o6_energy_moment_histories_phase_blind

#print axioms LocalStar.Rootless.ff_o6_seam_buffer_phase_signed

#print axioms LocalStar.Rootless.ff_o6_seam_finite_step_eq

#print axioms LocalStar.Rootless.ff_o6_seam_packet_energy
