import Phase3_0244.CL205GO6Core

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "X" => ffLateralOut
local notation "W" => ffO6WeightedWindow
local notation "J" => ffO6WeightedWindowBracket
local notation "C" => FFO6WindowCore
local notation "M" => ffO6LadderCount

def gainBracket (p : N) (g : FFLateralSite) (u : TreeN → F) (r : F) : Prop :=
    ∀ x : Arm p g, D p (read (act u true (act u false x)))
      (read (act u false (act u true x))) = S p r (read x)

def gainEnergy (p : N) (g : FFLateralSite) (u : TreeN → F) (j : TreeN) : F :=
    E p (read (act u true (mode p g j)))

def gainAdditive (p : N) (g : FFLateralSite) (u : TreeN → F) : Prop :=
    ∀ i j : TreeN, gainEnergy p g u (i + j) = gainEnergy p g u i + gainEnergy p g u j

variable (p : N) (g : FFLateralSite) (u : TreeN → F) (r : F)

theorem gain_energy_zero : gainEnergy p g u o = 𝟘 := by
    unfold gainEnergy
    rw [lower_vacuum, ← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_zero_right]

theorem gain_energy_succ (j : TreeN) : gainEnergy p g u (s j) = u j * u j := by
    unfold gainEnergy
    rw [lower_mode, omegaHaarCompletion_energy_scale, ← omegaHaarCompletion_pair_self,
        ff_o6_lateral_unit, mul_one]

theorem gain_window_mode (k j : TreeN) (hj : TreeN.PathLT j k) :
    J p g u k (X p g j) =
      S p (gainEnergy p g u (s j) + -gainEnergy p g u j) (X p g j) := by
    have up (i : TreeN) (hi : TreeN.PathLT i k) :
        W p g u false k (X p g i) = S p (u i) (X p g (s i)) :=
        ff_o6_window_inside p g u false k i hi
    have dn (i : TreeN) (hi : TreeN.PathLT i k) :
        W p g u true k (X p g (s i)) = S p (u i) (X p g i) :=
        ff_o6_window_inside p g u true k i hi
    have back : W p g u false k (W p g u true k (X p g j)) =
        S p (gainEnergy p g u j) (X p g j) := by
        cases j with
        | nil =>
            change W p g u false k (W p g u true k (X p g o)) = S p (gainEnergy p g u o) _
            rw [ff_o6_window_lower_first, ff_o6_window_zero, gain_energy_zero,
                omegaHaarCompletion_scale_zero]
        | cons t i =>
            cases t
            have hi := TreeN.lt_trans (TreeN.lt_succ_self i) hj
            change W p g u false k (W p g u true k (X p g (s i))) =
                S p (gainEnergy p g u (s i)) (X p g (s i))
            rw [dn i hi, ff_o6_weighted_window_scale, up i hi, omegaHaarCompletion_scale_mul,
                gain_energy_succ]
    unfold ffO6WeightedWindowBracket
    rw [back, up j hj, ff_o6_weighted_window_scale, dn j hj, omegaHaarCompletion_scale_mul,
        gain_energy_succ]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
        right_distrib, neg_mul]

theorem gain_window_arm (x : ArmRep p g) :
    D p (read (act u true (act u false (put x)))) (read (act u false (act u true (put x)))) =
        J p g u (s x.size) x.vec := by
    have h := TreeN.le_of_lt (TreeN.lt_succ_self x.size)
    change D p (W p g u true (s x.size) (W p g u false x.size x.vec))
      (W p g u false (s x.size) (W p g u true x.size x.vec)) = _
    rw [core_window_independent u false h x.supported, core_window_independent u true h x.supported]
    rfl

theorem gain_bracket_iff_step : gainBracket p g u r ↔
    ∀ j : TreeN, gainEnergy p g u (s j) + -gainEnergy p g u j = r := by
    constructor
    · intro h j
      let x : ArmRep p g := ⟨s j, X p g j, FFO6WindowCore.mode j (TreeN.lt_succ_self _)⟩
      have hx := (gain_window_arm p g u x).symm.trans (h (put x))
      change J p g u (s (s j)) (X p g j) = S p r (X p g j) at hx
      rw [gain_window_mode p g u _ j
        (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))] at hx
      have hb := congrArg (B p (X p g j)) hx
      rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
          ff_o6_lateral_unit, mul_one, mul_one] at hb
      exact hb
    · intro h x
      have core (k : TreeN) (y : H p) (hy : C p g k y) :
          J p g u k y = S p r y := by
          induction hy with
          | zero =>
            unfold ffO6WeightedWindowBracket
            rw [ff_o6_window_zero, ff_o6_window_zero, ff_o6_window_zero,
                omegaHaarCompletion_scale_zeroVector]
            exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
          | mode j hj => rw [gain_window_mode p g u k j hj, h j]
          | scale c hx ih =>
            rw [ff_o6_window_bracket_scale, ih, omegaHaarCompletion_scale_mul,
                omegaHaarCompletion_scale_mul, mul_comm c r]
          | add hx hy ix iy => rw [ff_o6_window_bracket_add, ix, iy, omegaHaarCompletion_scale_add]
      induction x using Quot.ind with
      | mk a =>
        apply (gain_window_arm p g u a).trans
        exact core (s a.size) a.vec (core_mono (TreeN.le_of_lt (TreeN.lt_succ_self _)) a.supported)

theorem gain_bracket_iff_uniform : gainBracket p g u r ↔ ffO6UniformLadderGain r u := by
    rw [gain_bracket_iff_step]
    constructor
    · intro h
      have h0 := h o
      rw [gain_energy_zero, gain_energy_succ, neg_zero, add_zero] at h0
      refine ⟨h0,?_⟩
      intro j
      rw [← gain_energy_succ p g u (s j), ← gain_energy_succ p g u j]
      exact h (s j)
    · intro h j
      rw [gain_energy_succ]
      cases j with
      | nil =>
        change u o * u o + -gainEnergy p g u o = r
        rw [gain_energy_zero, neg_zero, add_zero, h.1]
      | cons t i =>
        cases t
        change u (s i) * u (s i) + -gainEnergy p g u (s i) = r
        rw [gain_energy_succ, h.2]

theorem gain_count_succ (j : TreeN) : M (s j) = 𝟙 + M j := by
    change ofQ ((𝟙 : QStar) + natCast j) = _
    rw [ofQ_add, ofQ_one]
    rfl

theorem gain_bracket_iff_squares :
    gainBracket p g u r ↔ ∀ j : TreeN, u j * u j = M (s j) * r := by
    rw [gain_bracket_iff_uniform]
    constructor
    · exact ff_o6_ladder_gain_forced r u
    · intro h
      constructor
      · rw [h, gain_count_succ]
        change (𝟙 + 𝟘)*r = r
        rw [add_zero, one_mul]
      · intro j
        rw [h (s j), h j, gain_count_succ (s j), right_distrib, one_mul, add_assoc,
            add_neg_cancel, add_zero]

theorem gain_bracket_iff_additive :
    gainBracket p g u r ↔ gainAdditive p g u ∧ u o * u o = r := by
    constructor
    · intro h
      have hsq := (gain_bracket_iff_squares p g u r).mp h
      have hE (i : TreeN) : gainEnergy p g u i = M i * r := by
          cases i with
          | nil =>
            change gainEnergy p g u o = 𝟘 * r
            rw [gain_energy_zero, zero_mul]
          | cons t i =>
            cases t
            change gainEnergy p g u (s i) = M (s i) * r
            rw [gain_energy_succ, hsq]
      refine ⟨?_, ((gain_bracket_iff_uniform p g u r).mp h).1⟩
      intro i j
      rw [hE, hE, hE]
      unfold ffO6LadderCount
      rw [natCast_add, ofQ_add, right_distrib]
    · rintro ⟨h,hr⟩
      apply (gain_bracket_iff_step p g u r).mpr
      intro j
      have ha := h (s o) j
      rw [TreeN.succ_add, TreeN.zero_add, gain_energy_succ p g u o, hr] at ha
      rw [ha, add_assoc, add_neg_cancel, add_zero]

theorem gain_additive_forces_squares (h : gainAdditive p g u) (j : TreeN) :
    u j * u j = M (s j) * (u o * u o) :=
    (gain_bracket_iff_squares p g u _).mp
      ((gain_bracket_iff_additive p g u _).mpr ⟨h,rfl⟩) j

theorem gain_scale (h : gainBracket p g u r) : r = u o * u o ∧ 𝟘 ≤ r := by
    have hr := ((gain_bracket_iff_uniform p g u r).mp h).1
    refine ⟨hr.symm,?_⟩
    rw [← hr, ← gain_energy_succ p g u o]
    exact omegaHaarCompletion_energy_nonneg _ _

theorem gain_canonical (h : gainBracket p g u r) (hu : ∀ i, 𝟘 ≤ u i) (j : TreeN) :
    u j = ffO6LadderWeight r j := by
    have hs := (gain_bracket_iff_squares p g u r).mp h j
    apply r84C_sqrtR_unique _ _ _ (hu j) hs
    rw [← hs, ← gain_energy_succ p g u j]
    exact omegaHaarCompletion_energy_nonneg _ _

theorem gain_rescale (h : gainBracket p g u r) (c : F) :
    gainBracket p g (fun j => c * u j) (c * c * r) := by
    apply (gain_bracket_iff_squares p g _ _).mpr
    intro j
    change c * u j * (c * u j) = M (s j) * (c * c * r)
    rw [mul_assoc, ← mul_assoc (u j) c (u j), mul_comm (u j) c, mul_assoc c (u j) (u j),
        (gain_bracket_iff_squares p g u r).mp h j, ← mul_assoc c c, ← mul_assoc (c*c),
        mul_comm (c*c) (M (s j)), mul_assoc]

def gainRaw (p : N) (g : FFLateralSite) (j : TreeN) : H p :=
    r181ResponseEval p (ffWindowDirection p g false (s j)) (X p g j)

theorem gain_raw_eq (j : TreeN) : gainRaw p g j = X p g (s j) :=
    ff_buffer_outgoing p g.node g.arity g.out g.inlet
      (fun he => g.separate (congrArg Child.idx he)) (s j) j (TreeN.lt_succ_self j)

theorem gain_raw_energy (j : TreeN) : E p (gainRaw p g j) = 𝟙 := by
    rw [gain_raw_eq, ← omegaHaarCompletion_pair_self, ff_o6_lateral_unit]

def gainCalibrated (p : N) (g : FFLateralSite) (u : TreeN → F) : Prop :=
    E p (read (act u false (mode p g o))) = E p (gainRaw p g o)

theorem gain_calibration_iff : gainCalibrated p g u ↔ u o * u o = 𝟙 := by
    unfold gainCalibrated
    rw [gain_raw_energy, raise_mode, omegaHaarCompletion_energy_scale,
        ← omegaHaarCompletion_pair_self, ff_o6_lateral_unit, mul_one]

theorem gain_calibrated_scale (h : gainBracket p g u r) :
    gainCalibrated p g u ↔ r = 𝟙 := by
    rw [gain_calibration_iff, (gain_scale p g u r h).1]

theorem gain_unit_iff : gainBracket p g u 𝟙 ↔ gainAdditive p g u ∧ gainCalibrated p g u := by
    rw [gain_calibration_iff, gain_bracket_iff_additive]

theorem gain_unweighted_counter :
    (∀ j, read (act (fun _ => 𝟙) false (mode p g j)) = gainRaw p g j) ∧
    ¬ gainBracket p g (fun _ => 𝟙) r := by
    constructor
    · intro j
      rw [raise_mode, omegaHaarCompletion_scale_one, gain_raw_eq]
    · intro h
      obtain ⟨h0,h1⟩ := (gain_bracket_iff_uniform p g _ r).mp h
      have hh := h1 o
      rw [add_neg_cancel] at hh
      rw [one_mul] at h0
      exact TreeR.zero_ne_one (hh.trans h0.symm)

def gainPrefix (p : N) (g : FFLateralSite) : TreeN → H p
    | [] => Z p
    | _ :: j => omegaHaarCompletion_add p (gainRaw p g j) (gainPrefix p g j)

theorem gain_prefix_orthogonal (n j : TreeN) (h : TreeN.PathLE n j) :
    B p (gainRaw p g j) (gainPrefix p g n) = 𝟘 ∧
    B p (gainPrefix p g n) (gainRaw p g j) = 𝟘 := by
    induction n with
    | nil => exact ⟨omegaHaarCompletion_pair_zero_right _ _,omegaHaarCompletion_pair_zero_left _ _⟩
    | cons t i ih =>
      cases t
      have hij := TreeN.lt_of_succ_le (m := i) h
      obtain ⟨ha,hb⟩ := ih (TreeN.le_of_lt hij)
      have ne : s i ≠ s j := by
        intro e
        have lh : TreeN.PathLT (s i) (s j) := TreeN.lt_of_le_of_lt h (TreeN.lt_succ_self j)
        rw [e] at lh
        exact TreeN.lt_irrefl _ lh
      have gram := (ff_buffer_arm_gram p g.node g.arity g.out).2
      have ha' : B p (gainRaw p g j) (gainRaw p g i) = 𝟘 := by
        rw [gain_raw_eq, gain_raw_eq]
        exact gram _ _ ne.symm
      have hb' : B p (gainRaw p g i) (gainRaw p g j) = 𝟘 := by
        rw [gain_raw_eq, gain_raw_eq]
        exact gram _ _ ne
      unfold gainPrefix
      rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_left, ha', hb',
          ha, hb, add_zero]
      exact ⟨rfl,rfl⟩

theorem gain_prefix_energy (n : TreeN) : E p (gainPrefix p g n) = M n := by
    induction n with
    | nil =>
      change E p (Z p) = 𝟘
      rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_zero_left]
    | cons t j ih =>
      cases t
      obtain ⟨ha,hb⟩ := gain_prefix_orthogonal p g j j (TreeN.le_refl _)
      change E p (omegaHaarCompletion_add p (gainRaw p g j) (gainPrefix p g j)) = M (s j)
      rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_add_left,
          omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right, ha, hb,
          add_zero, zero_add, omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self,
          gain_raw_energy, ih, gain_count_succ]

theorem gain_prefix_iff : gainBracket p g u 𝟙 ↔
    ∀ n : TreeN, gainEnergy p g u n = E p (gainPrefix p g n) := by
    rw [gain_bracket_iff_squares]
    constructor
    · intro h n
      rw [gain_prefix_energy]
      cases n with
      | nil => exact gain_energy_zero p g u
      | cons t j =>
        cases t
        change gainEnergy p g u (s j) = M (s j)
        rw [gain_energy_succ, h, mul_one]
    · intro h j
      rw [← gain_energy_succ p g u, h, gain_prefix_energy, mul_one]

def gainFromPrefix (p : N) (g : FFLateralSite) (j : TreeN) : F :=
    r84C_sqrtR (E p (gainPrefix p g (s j)))

theorem gain_from_prefix_eq (j : TreeN) :
    gainFromPrefix p g j = ffO6LadderWeight 𝟙 j := by
    unfold gainFromPrefix ffO6LadderWeight
    rw [gain_prefix_energy, mul_one]

theorem gain_from_prefix_bracket : gainBracket p g (gainFromPrefix p g) 𝟙 := by
    apply (gain_bracket_iff_squares p g _ _).mpr
    intro j
    unfold gainFromPrefix
    rw [r84C_sqrtR_square _ (omegaHaarCompletion_energy_nonneg _ _),
        gain_prefix_energy, mul_one]

theorem gain_from_prefix_unique (h : gainAdditive p g u) (hc : gainCalibrated p g u)
    (hu : ∀ i, 𝟘 ≤ u i) (j : TreeN) : u j = gainFromPrefix p g j := by
    rw [gain_from_prefix_eq]
    exact gain_canonical p g u 𝟙 ((gain_unit_iff p g u).mpr ⟨h,hc⟩) hu j

theorem gain_from_prefix_first :
    read (act (gainFromPrefix p g) false (mode p g o)) = gainRaw p g o := by
    have hc := (gain_bracket_iff_uniform p g _ 𝟙).mp (gain_from_prefix_bracket p g)
    have h1 : gainFromPrefix p g o = 𝟙 := by
      have h := r84C_sqrtR_unique 𝟙 (gainFromPrefix p g o) (TreeR.le_of_lt TreeR.zero_lt_one)
        (r84C_sqrtR_nonneg _) hc.1
      have hi := r84C_sqrtR_unique (𝟙 : F) 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
        (TreeR.le_of_lt TreeR.zero_lt_one) (one_mul _)
      exact h.trans hi.symm
    rw [raise_mode, h1, omegaHaarCompletion_scale_one, gain_raw_eq]

theorem gain_signs (h : gainBracket p g u r) (d : TreeN → F)
    (hd : ∀ j, d j * d j = 𝟙) : gainBracket p g (fun j => d j * u j) r := by
    apply (gain_bracket_iff_squares p g _ _).mpr
    intro j
    have hc := (gain_bracket_iff_squares p g _ _).mp (gain_rescale p g u r h (d j)) j
    rw [hd j, one_mul] at hc
    exact hc

theorem gain_scaled_counter :
    ∃ (v : TreeN → F) (a : F), 𝟙 < a ∧ gainBracket p g v a ∧
        gainAdditive p g v ∧ (∀ j, 𝟘 ≤ v j) ∧ ¬gainCalibrated p g v := by
    let c : F := 𝟙 + 𝟙
    have hc : 𝟙 < c := by
      have h := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
      rw [zero_add] at h
      exact h
    have hc0 := TreeR.lt_trans TreeR.zero_lt_one hc
    have ha : 𝟙 < c * c * 𝟙 := by
      have h := TreeR.mul_lt_mul_of_pos_left hc0 hc
      rw [mul_one] at h
      rw [mul_one]
      exact TreeR.lt_trans hc h
    let v := fun j => c * gainFromPrefix p g j
    have hb := gain_rescale p g _ 𝟙 (gain_from_prefix_bracket p g) c
    refine ⟨v, _, ha, hb, ((gain_bracket_iff_additive p g _ _).mp hb).1, ?_, ?_⟩
    · intro j
      have hp : 𝟘 ≤ gainFromPrefix p g j := r84C_sqrtR_nonneg _
      have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hc0) hp
      rw [mul_zero] at h
      exact h
    · intro h
      have he := (gain_calibrated_scale p g _ _ hb).mp h
      rw [he] at ha
      exact TreeR.lt_irrefl _ ha

end LocalStar.Rootless.PaperG
