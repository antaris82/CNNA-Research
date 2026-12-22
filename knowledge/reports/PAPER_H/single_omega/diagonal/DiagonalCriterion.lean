import DiagonalBuffer

open CSR CRing TField TOField ListOps TreeR LocalStar LocalStar.Rootless

namespace CNNA.DiagonalEscape

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "LE" => TreeN.PathLE
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaEdgeExhaustion
local notation "P" => r164EdgeProjection
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Q" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar

theorem tolerance_lt_one : tolerance TreeN.one < 𝟙 := by
    have h := TreeR.ofQ_lt_ofQ (eps_succ_lt (K := QStar) o)
    rw [eps_zero,TreeR.ofQ_one] at h
    exact h

variable (p : N)

theorem orbit_shift (x : H p) (d t : TreeN) :
        orbit p (orbit p x d) t = orbit p x (t+d) := by
    induction t with
    | nil => rfl
    | cons u t ih =>
        rw [orbit,ih]
        rfl

theorem clipped_step_le (x : H p) (width : TreeN → TreeN) (j : TreeN) :
        Q p (clipped p x width (s j)) ≤ Q p (clipped p x width j) := by
    let y := p3selTransport TreeZ.oneZ p (clipped p x width j)
    have h := p3_projection_energy_split p (P p (W (width (s j))))
        (r164EdgeProjection_selfAdjoint p _) (r164EdgeProjection_idem p _
            (omegaEdgeExhaustion_nodup _)) y
    have hle := residual_bound p _ _ h
    have he : Q p y = Q p (clipped p x width j) := by
        rw [← omegaHaarCompletion_pair_self,p3sel_transport_pair,omegaHaarCompletion_pair_self]
    rw [he] at hle
    exact hle

theorem clipped_antitone (x : H p) (width : TreeN → TreeN) {j t : TreeN}
        (h : LE j t) : Q p (clipped p x width t) ≤ Q p (clipped p x width j) := by
    induction t with
    | nil =>
        cases h
        exact TreeR.le_refl _
    | cons u t ih =>
        cases u
        rcases TreeN.eq_or_lt_of_le h with e|ht
        · rw [e]
          exact TreeR.le_refl _
        · exact TreeR.le_trans (clipped_step_le p x width t)
              (ih (TreeN.le_of_lt_succ ht))

theorem clipped_missed (width : TreeN → TreeN) {d j t : TreeN}
        (hj : LE j t) (hm : TreeN.PathLT (width j) (j+d)) :
        Q p (clipped p (orbit p (seed p) d) width t) ≤ 𝟘 := by
    let x := orbit p (seed p) d
    let y := clipped p x width j
    have hf : P p (W (width j)) y = y := clipped_fixed p x width j
    have he : P p (W (width j)) (orbit p x j) = Z p := by
        unfold x
        rw [orbit_shift]
        exact seen_outside p hm
    have hzero : Q p y = 𝟘 := by
        have hh := r164EdgeProjection_selfAdjoint p (W (width j)) (orbit p x j) y
        rw [hf,he,omegaHaarCompletion_pair_zero_left] at hh
        rw [← omegaHaarCompletion_pair_self,← mask_pair p _ _ (clipped_fixed p x width j)
            (clipped_mask p x width j)]
        exact hh.symm
    rw [← hzero]
    exact clipped_antitone p x width hj

theorem clipped_requires_room (width : TreeN → TreeN) (d t : TreeN)
        (h : Q p (D p (orbit p (orbit p (seed p) d) t)
            (clipped p (orbit p (seed p) d) width t)) ≤ tolerance TreeN.one) :
        room width d t := by
    intro j hj
    apply TreeN.le_of_not_lt
    intro hm
    have hzero := clipped_missed p width hj (d := d) hm
    have ht := TreeR.add_le_add h hzero
    rw [clipped_split,orbit_energy,seed_energy,add_zero] at ht
    exact TreeR.not_lt_of_le ht tolerance_lt_one

theorem seen_requires_room (m d t : TreeN)
        (h : Q p (D p (orbit p (orbit p (seed p) d) t)
            (seen p (orbit p (seed p) d) m t)) ≤ tolerance TreeN.one) :
        LE (t+d) m := by
    apply TreeN.le_of_not_lt
    intro hm
    rw [seen,orbit_shift] at h
    have hz : P p (W m) (orbit p (seed p) (t+d)) = Z p := seen_outside p hm
    rw [hz,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_zero_left,neg_zero,add_zero,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
        neg_zero,add_zero,omegaHaarCompletion_pair_self,orbit_energy,seed_energy] at h
    exact TreeR.not_lt_of_le h tolerance_lt_one

def strong_match (time : TreeN → TreeN) (approx : TreeN → H p → H p) :=
    ∀ x k, ∃ n, ∀ i, LE n i →
        Q p (D p (orbit p x (time i)) (approx i x)) ≤ tolerance k

theorem snapshot_criterion (time size : TreeN → TreeN) :
        strong_match p time (fun i x => seen p x (size i) (time i)) ↔
            ∀ d, ∃ n, ∀ i, LE n i → LE (time i+d) (size i) := by
    constructor
    · intro h d
      obtain ⟨n,hn⟩ := h (orbit p (seed p) d) TreeN.one
      exact ⟨n,fun i hi => seen_requires_room p _ d _ (hn i hi)⟩
    · intro h x k
      obtain ⟨μ,hμ⟩ := diagonal_bounds p x
      obtain ⟨n,hn⟩ := h (μ k)
      exact ⟨n,fun i hi => (hμ k (time i)).1 _ (hn i hi)⟩

theorem repeated_criterion (time : TreeN → TreeN) (width : TreeN → TreeN → TreeN) :
        strong_match p time (fun i x => clipped p x (width i) (time i)) ↔
            ∀ d, ∃ n, ∀ i, LE n i → room (width i) d (time i) := by
    constructor
    · intro h d
      obtain ⟨n,hn⟩ := h (orbit p (seed p) d) TreeN.one
      exact ⟨n,fun i hi => clipped_requires_room p _ d _ (hn i hi)⟩
    · intro h x k
      obtain ⟨μ,hμ⟩ := diagonal_bounds p x
      obtain ⟨n,hn⟩ := h (μ k)
      exact ⟨n,fun i hi => (hμ k (time i)).2 _ (hn i hi)⟩

theorem one_width_iff (time size : TreeN → TreeN) :
        strong_match p time (fun i x => clipped p x (fun _ => size i) (time i)) ↔
            strong_match p time (fun i x => seen p x (size i) (time i)) := by
    rw [repeated_criterion,snapshot_criterion]
    constructor
    · intro h d
      obtain ⟨n,hn⟩ := h d
      exact ⟨n,fun i hi => hn i hi (time i) (TreeN.le_refl _)⟩
    · intro h d
      obtain ⟨n,hn⟩ := h d
      exact ⟨n,fun i hi j hj => TreeN.le_trans (TreeN.add_le_add_right d hj) (hn i hi)⟩

end CNNA.DiagonalEscape
