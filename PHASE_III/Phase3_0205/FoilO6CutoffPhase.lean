import Phase3_0205.FoilO6EnergyPhaseBlindness

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "P" => ffO6AgePrefix

def ffO6CutoffPacket (p : N) (g : FFLateralSite) (t : F) (n : TreeN) : V p :=
    cnnaMemory_iter p (ffLateralLimit p g false) (s n) (ffO6SeamPacket p g t)

private theorem cutoff_mode_pair_zero (p : N) (g : FFLateralSite) (j k : TreeN)
    (h : TreeN.PathLT j k) : B p (X p g j) (X p g k) = 𝟘 :=
    (ff_buffer_arm_gram p g.node g.arity g.out).2 j k
        (fun he => TreeN.lt_irrefl _ (he ▸ h))

private theorem cutoff_core_extend (p : N) (g : FFLateralSite) (k : TreeN) (x : V p)
    (hx : FFO6WindowCore p g k x) : FFO6WindowCore p g (s k) x := by
    induction hx with
    | zero => exact FFO6WindowCore.zero
    | mode j hj => exact FFO6WindowCore.mode j (TreeN.lt_trans hj (TreeN.lt_succ_self k))
    | scale c hx ih => exact FFO6WindowCore.scale c ih
    | add hx hy ix iy => exact FFO6WindowCore.add ix iy

private theorem cutoff_prefix_core (p : N) (g : FFLateralSite) (k : TreeN) (x : V p) :
    FFO6WindowCore p g k (P p g k x) := by
    induction k with
    | nil => exact FFO6WindowCore.zero
    | cons h k ih =>
        cases h
        change FFO6WindowCore p g (s k)
          (A p (P p g k x) (S p (𝟙 * B p (X p g k) x) (X p g k)))
        exact FFO6WindowCore.add (cutoff_core_extend p g k _ ih)
          (FFO6WindowCore.scale _ (FFO6WindowCore.mode k (TreeN.lt_succ_self _)))

private theorem cutoff_prefix_inside (p : N) (g : FFLateralSite) (k j : TreeN)
    (hj : TreeN.PathLT j k) (x : V p) : B p (X p g j) (P p g k x) = B p (X p g j) x := by
    unfold ffO6AgePrefix
    rw [ff_o6_diagonal_read_inside p g _ _ _ hj,one_mul]

theorem ff_o6_cutoff_packet_dark (p : N) (g : FFLateralSite) (t : F) (n k : TreeN)
    (hk : TreeN.PathLE k n) : P p g k (ffO6CutoffPacket p g t n) = Z p := by
    unfold ffO6CutoffPacket
    rw [ff_o6_seam_packet_advance]
    apply ff_o6_core_ext p g k
    · exact cutoff_prefix_core p g _ _
    · exact FFO6WindowCore.zero
    · intro j hj
      have hn := TreeN.lt_of_lt_of_le hj hk
      have hs := TreeN.lt_trans hn (TreeN.lt_succ_self n)
      rw [cutoff_prefix_inside p g k j hj,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right,cutoff_mode_pair_zero p g j n hn,
          cutoff_mode_pair_zero p g j (s n) hs,mul_zero,add_zero,
          omegaHaarCompletion_pair_zero_right]

theorem ff_o6_cutoff_packet_front (p : N) (g : FFLateralSite) (t : F) (n : TreeN) :
    P p g (s n) (ffO6CutoffPacket p g t n) = X p g n := by
    unfold ffO6CutoffPacket
    rw [ff_o6_seam_packet_advance]
    apply ff_o6_core_ext p g (s n)
    · exact cutoff_prefix_core p g _ _
    · exact FFO6WindowCore.mode n (TreeN.lt_succ_self n)
    · intro j hj
      rw [cutoff_prefix_inside p g (s n) j hj,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right,cutoff_mode_pair_zero p g j (s n) hj,
          mul_zero,add_zero]

theorem ff_o6_cutoff_front_complement (p : N) (g : FFLateralSite) (t : F) (n : TreeN) :
    D p (ffO6CutoffPacket p g t n) (P p g (s n) (ffO6CutoffPacket p g t n)) =
      S p t (X p g (s n)) := by
    rw [ff_o6_cutoff_packet_front]
    unfold ffO6CutoffPacket
    rw [ff_o6_seam_packet_advance]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_comm (B p z (X p g n)),add_assoc,add_neg_cancel,add_zero]

theorem ff_o6_cutoff_front_complement_energy (p : N) (g : FFLateralSite) (t : F) (n : TreeN) :
    E p (D p (ffO6CutoffPacket p g t n) (P p g (s n) (ffO6CutoffPacket p g t n))) = t*t := by
    rw [ff_o6_cutoff_front_complement,omegaHaarCompletion_energy_scale,
        ← omegaHaarCompletion_pair_self,ff_lateral_out_unit,mul_one]

theorem ff_o6_cutoff_packet_full (p : N) (g : FFLateralSite) (t : F) (n k : TreeN)
    (hk : TreeN.PathLT (s n) k) : P p g k (ffO6CutoffPacket p g t n) = ffO6CutoffPacket p g t n := by
    unfold ffO6CutoffPacket
    rw [ff_o6_seam_packet_advance]
    apply ff_o6_core_ext p g k
    · exact cutoff_prefix_core p g _ _
    · exact FFO6WindowCore.add (FFO6WindowCore.mode n (TreeN.lt_trans (TreeN.lt_succ_self n) hk))
          (FFO6WindowCore.scale t (FFO6WindowCore.mode (s n) hk))
    · intro j hj
      exact cutoff_prefix_inside p g k j hj _

theorem ff_o6_cutoff_signed_read (p : N) (g : FFLateralSite) (t : F) (n k : TreeN)
    (hk : TreeN.PathLT (s n) k) :
    B p (X p g (s n)) (P p g k (ffO6CutoffPacket p g t n)) = t := by
    rw [ff_o6_cutoff_packet_full p g t n k hk]
    unfold ffO6CutoffPacket
    have hh := cutoff_mode_pair_zero p g n (s n) (TreeN.lt_succ_self n)
    rw [ff_o6_seam_packet_advance,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p (X p g (s n)) (X p g n),hh,
        omegaHaarCompletion_pair_scale_right,ff_lateral_out_unit,mul_one,zero_add]

theorem ff_o6_cutoff_phase_eq_iff (p : N) (g : FFLateralSite) (t u : F) (n k : TreeN) :
    P p g k (ffO6CutoffPacket p g t n) = P p g k (ffO6CutoffPacket p g u n) ↔
      TreeN.PathLE k (s n) ∨ t = u := by
    rcases TreeN.lt_or_eq_or_gt k (s n) with hlt | he | hgt
    · have hk := TreeN.le_of_lt_succ hlt
      rw [ff_o6_cutoff_packet_dark p g t n k hk,ff_o6_cutoff_packet_dark p g u n k hk]
      exact ⟨fun _ => Or.inl (TreeN.le_of_lt hlt),fun _ => rfl⟩
    · subst k
      rw [ff_o6_cutoff_packet_front,ff_o6_cutoff_packet_front]
      exact ⟨fun _ => Or.inl (TreeN.le_refl _),fun _ => rfl⟩
    · constructor
      · intro h
        right
        exact (ff_o6_cutoff_signed_read p g t n k hgt).symm.trans
            ((congrArg (B p (X p g (s n))) h).trans (ff_o6_cutoff_signed_read p g u n k hgt))
      · intro h
        cases h with
        | inl hh => exact False.elim (TreeN.not_lt_of_le hh hgt)
        | inr hh => rw [hh]

theorem ff_o6_cutoff_no_decoder (p : N) (g : FFLateralSite) (n k : TreeN)
    (hk : TreeN.PathLE k (s n)) (t u : F) (hne : t ≠ u) :
    ¬ ∃ decode : V p → F,
        decode (P p g k (ffO6CutoffPacket p g t n)) = t ∧
        decode (P p g k (ffO6CutoffPacket p g u n)) = u := by
    rintro ⟨decode, ht, hu⟩
    exact hne (ht.symm.trans ((congrArg decode
        ((ff_o6_cutoff_phase_eq_iff p g t u n k).2 (Or.inl hk))).trans hu))

theorem ff_o6_cutoff_one_step_undo (p : N) (g : FFLateralSite) (t : F) (n : TreeN) :
    B p (X p g (s n))
      (P p g (s (s n)) (ffLateralLimit p g true (ffO6CutoffPacket p g t (s n)))) = t := by
    have hu : ffLateralLimit p g true (ffO6CutoffPacket p g t (s n)) =
        ffO6CutoffPacket p g t n := by
        change ffLateralLimit p g true (ffLateralLimit p g false (ffO6CutoffPacket p g t n)) =
          ffO6CutoffPacket p g t n
        exact ff_lateral_limit_inverse p g false _
    rw [hu]
    exact ff_o6_cutoff_signed_read p g t n (s (s n)) (TreeN.lt_succ_self _)

theorem ff_o6_cutoff_finite_advance (p : N) (g : FFLateralSite) (t : F) (n l : TreeN)
    (hl : TreeN.PathLT (s n) l) :
    r181ResponseEval p (ffWindowDirection p g false l) (ffO6CutoffPacket p g t n) =
      ffO6CutoffPacket p g t (s n) := by
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    have h₀ : r181ResponseEval p (ffWindowDirection p g false l) (X p g n) = X p g (s n) :=
        ff_buffer_outgoing p g.node g.arity g.out g.inlet hh l n
          (TreeN.lt_trans (TreeN.lt_succ_self n) hl)
    have h₁ : r181ResponseEval p (ffWindowDirection p g false l) (X p g (s n)) = X p g (s (s n)) :=
        ff_buffer_outgoing p g.node g.arity g.out g.inlet hh l (s n) hl
    unfold ffO6CutoffPacket
    rw [ff_o6_seam_packet_advance p g t n, ff_o6_seam_packet_advance p g t (s n),
        r181ResponseEval_add,r181ResponseEval_scale,h₀,h₁]

theorem ff_o6_cutoff_finite_undo (p : N) (g : FFLateralSite) (t : F) (n l : TreeN)
    (hl : TreeN.PathLT (s n) l) :
    B p (X p g (s n)) (P p g (s (s n))
      (r181ResponseEval p (r181ResponseStar (ffWindowDirection p g false l))
        (ffO6CutoffPacket p g t (s n)))) = t := by
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    rw [← ff_o6_cutoff_finite_advance p g t n l hl]
    have hu := (ff_buffer_step_inverse p g.node g.arity g.out g.inlet hh l
      (ffO6CutoffPacket p g t n)).1
    change r181ResponseEval p (r181ResponseStar (ffWindowDirection p g false l))
        (r181ResponseEval p (ffWindowDirection p g false l) (ffO6CutoffPacket p g t n)) =
      ffO6CutoffPacket p g t n at hu
    rw [hu]
    exact ff_o6_cutoff_signed_read p g t n (s (s n)) (TreeN.lt_succ_self _)

theorem ff_o6_cutoff_finite_history (p : N) (g : FFLateralSite) (t : F) (n l : TreeN)
    (hl : TreeN.PathLT n l) :
    cnnaMemory_iter p (r181ResponseEval p (ffWindowDirection p g false l)) (s n)
      (ffO6SeamPacket p g t) = ffO6CutoffPacket p g t n := by
    induction n with
    | nil =>
        exact ff_o6_seam_finite_step_eq p g t l hl
    | cons h n ih =>
        cases h
        have hn : TreeN.PathLT (s n) l := hl
        change r181ResponseEval p (ffWindowDirection p g false l)
          (cnnaMemory_iter p (r181ResponseEval p (ffWindowDirection p g false l)) (s n)
            (ffO6SeamPacket p g t)) = ffO6CutoffPacket p g t (s n)
        rw [ih (TreeN.lt_trans (TreeN.lt_succ_self n) hn)]
        exact ff_o6_cutoff_finite_advance p g t n l hn

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_cutoff_packet_dark
#print axioms LocalStar.Rootless.ff_o6_cutoff_packet_front
#print axioms LocalStar.Rootless.ff_o6_cutoff_packet_full
#print axioms LocalStar.Rootless.ff_o6_cutoff_signed_read
#print axioms LocalStar.Rootless.ff_o6_cutoff_phase_eq_iff
#print axioms LocalStar.Rootless.ff_o6_cutoff_no_decoder

#print axioms LocalStar.Rootless.ff_o6_cutoff_front_complement
#print axioms LocalStar.Rootless.ff_o6_cutoff_front_complement_energy

#print axioms LocalStar.Rootless.ff_o6_cutoff_one_step_undo

#print axioms LocalStar.Rootless.ff_o6_cutoff_finite_advance
#print axioms LocalStar.Rootless.ff_o6_cutoff_finite_undo

#print axioms LocalStar.Rootless.ff_o6_cutoff_finite_history
