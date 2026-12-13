import Phase3_0176.GenesisPhaseStationarity

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "En" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "I" => cnnaMemory_iter
local notation "U" => ffLateralLimit
local notation "Y" => ffLateralIn
local notation "X" => ffLateralOut
local notation "C" => ffPhaseOutput

theorem ff_separation_certified_interval
    (x y a b e d : TreeR QStar)
    (hx : x ≤ a + e) (hy : b + -d ≤ y) (hgap : a + e < b + -d) : x < y :=
  TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt hx hgap) hy

theorem ff_separation_eventual_certificate
    (a b e d : TreeN → TreeR QStar) (x y : TreeR QStar)
    (hxy : x < y)
    (hmargin : ∀ u v : TreeR QStar, x < u → v < y →
      ∃ n, a n + e n ≤ u ∧ v ≤ b n + -(d n)) :
    ∃ n, a n + e n < b n + -(d n) := by
  obtain ⟨u, hxu, huy⟩ := TreeR.exists_rat_between hxy
  obtain ⟨v, huv, hvy⟩ := TreeR.exists_rat_between huy
  obtain ⟨n, ha, hb⟩ := hmargin (ofQ u) (ofQ v) hxu hvy
  exact ⟨n, TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt ha huv) hb⟩


private theorem sep_small_dyadic {x y : TreeR QStar} (h : x < y) :
    ∃ k : TreeN, x + ofQ (eps (K := QStar) k) < y := by
  have hh := TreeR.add_lt_add_right (-x) h
  rw [add_neg_cancel] at hh
  obtain ⟨q, hq, hb⟩ := TreeR.exists_rat_between hh
  have hqr : (𝟘 : QStar) < q := by
    apply TreeR.lt_of_ofQ_lt
    rw [ofQ_zero]
    exact hq
  obtain ⟨k, hk⟩ := TreeR.exists_eps_lt_rat hqr
  refine ⟨k, ?_⟩
  have h0 := TreeR.lt_of_lt_of_le (TreeR.ofQ_lt_ofQ hk) (TreeR.le_of_lt hb)
  have h1 := TreeR.add_lt_add_right x h0
  rw [add_assoc,neg_add_cancel,add_zero,add_comm (ofQ (eps (K := QStar) k)) x] at h1
  exact h1

theorem ff_separation_dyadic_rational_brackets {x y : TreeR QStar} (h : x < y) :
    ∃ k : TreeN, ∃ a b : QStar,
      x ≤ ofQ a + ofQ (eps (K := QStar) k) ∧
      ofQ b + -(ofQ (eps (K := QStar) k)) ≤ y ∧
      ofQ a + ofQ (eps (K := QStar) k) < ofQ b + -(ofQ (eps (K := QStar) k)) := by
  obtain ⟨n, hn⟩ := sep_small_dyadic h
  let k := s (s n)
  let e : TreeR QStar := ofQ (eps (K := QStar) k)
  have he : (e+e)+(e+e) = ofQ (eps (K := QStar) n) := by
    unfold e k
    rw [← ofQ_add,eps_succ_add,← ofQ_add,eps_succ_add]
  obtain ⟨a, ha₁,ha₂⟩ := TreeR.rat_dense x k
  obtain ⟨b, hb₁,hb₂⟩ := TreeR.rat_dense y k
  change ofQ a ≤ x+e at ha₁
  change x ≤ ofQ a+e at ha₂
  change ofQ b ≤ y+e at hb₁
  change y ≤ ofQ b+e at hb₂
  have hbound := TreeR.add_le_add_right (-e) hb₁
  rw [add_assoc,add_neg_cancel,add_zero] at hbound
  have hleft := TreeR.add_le_add_right e ha₁
  have hstrict : ((x+e)+e)+(e+e) < y := by
    rw [add_assoc x e e,add_assoc,he]
    exact hn
  have h0 := TreeR.lt_of_le_of_lt (TreeR.add_le_add_right (e+e) hleft) hstrict
  have h1 := TreeR.lt_of_lt_of_le h0 hb₂
  have h2 := TreeR.add_lt_add_right (-e) h1
  rw [add_assoc (ofQ b),add_neg_cancel,add_zero,add_assoc (ofQ a+e),add_assoc e e,
    add_neg_cancel,add_zero] at h2
  have h3 := TreeR.add_lt_add_right (-e) h2
  rw [add_assoc (ofQ a+e),add_neg_cancel,add_zero] at h3
  exact ⟨k,a,b,ha₂,hbound,h3⟩

def ffDelayedPhase (p : N) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) : H p :=
  A p (Y p g (s n)) (S p t (Y p g n))

private theorem delay_zero_scale (p : N) (t : TreeR QStar) : S p t (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem ff_delay_input_dark (p : N) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) :
    P p (C g) (ffDelayedPhase p g n t) = Z p := by
  have hd (j : TreeN) : P p (C g) (Y p g j) = Z p :=
    ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate j
  unfold ffDelayedPhase
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    hd,hd,delay_zero_scale,omegaHaarCompletion_add_zero]

theorem ff_delay_input_step (p : N) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) :
    U p g false (ffDelayedPhase p g (s n) t) = ffDelayedPhase p g n t := by
  unfold ffDelayedPhase
  rw [ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g (s n)).2.2.1,
    (ff_lateral_limit_arrows p g n).2.2.1]

theorem ff_delay_input_iter (p : N) (g : FFLateralSite) (k n : TreeN) (t : TreeR QStar) :
    I p (U p g false) k (ffDelayedPhase p g (k+n) t) = ffDelayedPhase p g n t := by
  induction k generalizing n with
  | nil => rfl
  | cons u k ih =>
    cases u
    change U p g false (I p (U p g false) k (ffDelayedPhase p g (s (k+n)) t)) = _
    rw [← TreeN.add_succ k n,ih,ff_delay_input_step]

theorem ff_delay_prefix_dark (p : N) (g : FFLateralSite) (k n : TreeN) (t : TreeR QStar) :
    P p (C g) (I p (U p g false) k (ffDelayedPhase p g (k+n) t)) = Z p := by
  rw [ff_delay_input_iter,ff_delay_input_dark]

private theorem delay_iter_add (p : N) (g : FFLateralSite) (k n : TreeN) (x : H p) :
    I p (U p g false) (k+n) x = I p (U p g false) k (I p (U p g false) n x) := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    cases u
    change U p g false (I p (U p g false) (k+n) x) =
      U p g false (I p (U p g false) k (I p (U p g false) n x))
    rw [ih]

theorem ff_delay_joins_original_input (p : N) (g : FFLateralSite) (n k : TreeN)
    (t : TreeR QStar) :
    I p (U p g false) (k+n) (ffDelayedPhase p g n t) =
      I p (U p g false) k (ffPersistentPhaseInput p g t) := by
  have h := ff_delay_input_iter p g n o t
  rw [TreeN.add_zero] at h
  rw [delay_iter_add,h]
  rfl

theorem ff_delay_equal_input_energy (p : N) (g : FFLateralSite) (n : TreeN) :
    En p (ffDelayedPhase p g n 𝟙) = En p (ffDelayedPhase p g n (-𝟙)) := by
  have h : ∀ k (x : H p), En p (I p (U p g false) k x) = En p x := by
    intro k x
    induction k with
    | nil => rfl
    | cons u k ih =>
      cases u
      change En p (U p g false (I p (U p g false) k x)) = En p x
      rw [ff_lateral_limit_energy,ih]
  have hfold (t : TreeR QStar) :
      En p (ffDelayedPhase p g n t) = 𝟙 + t*t := by
    calc
      _ = En p (I p (U p g false) (o+n) (ffDelayedPhase p g n t)) := (h _ _).symm
      _ = _ := by rw [ff_delay_joins_original_input,show
        I p (U p g false) o (ffPersistentPhaseInput p g t) = ffPersistentPhaseInput p g t from rfl,
        ff_phase_input_energy]
  rw [hfold,hfold,neg_mul,mul_neg,neg_neg]

def ffDelayPhaseHistory (p : N) (g : FFLateralSite) (n : TreeN) (x : H p) :
    ((k : TreeN) → TreeN.PathLE k n → H p) :=
  fun k _ => P p (C g) (I p (U p g false) k x)

theorem ff_delay_history_equal (p : N) (g : FFLateralSite) (n : TreeN) :
    ffDelayPhaseHistory p g n (ffDelayedPhase p g n 𝟙) =
      ffDelayPhaseHistory p g n (ffDelayedPhase p g n (-𝟙)) := by
  funext k hk
  have hm := TreeN.add_diff hk
  unfold ffDelayPhaseHistory
  rw [← hm,ff_delay_prefix_dark,ff_delay_prefix_dark]

theorem ff_delay_persistent_phase_scores (p : N) (g : FFLateralSite) (n j : TreeN) :
    ffPersistentPhaseEffect p g false
      (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n 𝟙)) =
        ofQ ((𝟙+𝟙+𝟙 : QStar) * eps TreeN.one) ∧
    ffPersistentPhaseEffect p g false
      (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n (-𝟙))) =
        ofQ (eps (K := QStar) TreeN.one) := by
  rw [ff_delay_joins_original_input,ff_delay_joins_original_input]
  exact ff_phase_effect_exact_contrast p g j

theorem ff_delay_diagonal_blind_after_capture (p : N) (g : FFLateralSite)
    (n j k : TreeN) :
    let a := B p (X p g k) (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n 𝟙))
    let b := B p (X p g k) (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n (-𝟙)))
    a*a = b*b := by
  dsimp only
  rw [ff_delay_joins_original_input,ff_delay_joins_original_input,
    ff_phase_capture_packet,ff_phase_capture_packet]
  exact ff_phase_all_output_diagonal_blind p g j k

private theorem delay_three_half_ne_half :
    (ofQ ((𝟙+𝟙+𝟙 : QStar) * eps TreeN.one) : TreeR QStar) ≠ ofQ (eps TreeN.one) := by
  have h := TreeR.ofQ_lt_ofQ (show (eps (K := QStar) TreeN.one) <
      (𝟙+𝟙+𝟙 : QStar) * eps TreeN.one from by decide)
  intro he
  rw [he] at h
  exact TreeR.lt_irrefl _ h

theorem ff_delay_no_uniform_history_predictor (p : N) (g : FFLateralSite) (n j : TreeN)
    (f : ((k : TreeN) → TreeN.PathLE k n → H p) → TreeR QStar) :
    ¬ (∀ t : TreeR QStar,
      f (ffDelayPhaseHistory p g n (ffDelayedPhase p g n t)) =
        ffPersistentPhaseEffect p g false
          (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n t))) := by
  intro h
  have hs := ff_delay_persistent_phase_scores p g n j
  have hp := (h 𝟙).trans hs.1
  have hm := (h (-𝟙)).trans hs.2
  rw [ff_delay_history_equal] at hp
  exact delay_three_half_ne_half (hp.symm.trans hm)


theorem ff_delay_first_regional_vector (p : N) (g : FFLateralSite) (n : TreeN)
    (t : TreeR QStar) :
    P p (C g) (I p (U p g false) (s n) (ffDelayedPhase p g n t)) = S p t (X p g o) := by
  rw [show s n = s o+n from rfl,ff_delay_joins_original_input]
  change P p (C g) (U p g false (A p (Y p g (s o)) (S p t (Y p g o)))) = _
  rw [ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g o).1,
    (ff_lateral_limit_arrows p g o).2.2.1,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_scale]
  have hi : P p (C g) (Y p g o) = Z p :=
    ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate o
  have ho : P p (C g) (X p g o) = X p g o :=
    ff_buffer_read_same p g.node g.arity g.out o
  rw [hi,ho,omegaHaarCompletion_zero_add]

def ffDelayDiagonal (p : N) (g : FFLateralSite) (m k : TreeN) (x : H p) : TreeR QStar :=
  let a := B p (X p g k) (P p (C g) (I p (U p g false) m x))
  a*a

theorem ff_delay_diagonal_blind_all_rounds (p : N) (g : FFLateralSite) (n m k : TreeN) :
    ffDelayDiagonal p g m k (ffDelayedPhase p g n 𝟙) =
      ffDelayDiagonal p g m k (ffDelayedPhase p g n (-𝟙)) := by
  unfold ffDelayDiagonal
  dsimp only
  rcases TreeN.lt_or_eq_or_gt m (s n) with h | h | h
  · have hh := TreeN.add_diff (TreeN.le_of_lt_succ h)
    rw [← hh,ff_delay_prefix_dark,ff_delay_prefix_dark]
  · rw [h,ff_delay_first_regional_vector,ff_delay_first_regional_vector,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      one_mul,neg_mul,one_mul,neg_mul,mul_neg,neg_neg]
  · have hh : s (s n) + TreeN.diff (s (s n)) m = m :=
      TreeN.add_diff (TreeN.succ_le_of_lt h)
    let j := TreeN.diff (s (s n)) m
    have hm : s (s j)+n = m := by
      change s (s (j+n)) = m
      rw [TreeN.add_comm j n]
      exact hh
    rw [← hm]
    have hproj (x : H p) :
        B p (X p g k) (P p (C g) x) = B p (X p g k) x := by
      rw [← omegaHaarCompletion_reminimize_selfAdjoint,
        show P p (C g) (X p g k) = X p g k from
          ff_buffer_read_same p g.node g.arity g.out k]
    rw [hproj,hproj]
    exact ff_delay_diagonal_blind_after_capture p g n j k

theorem ff_delay_no_diagonal_predictor (p : N) (g : FFLateralSite) (n j : TreeN)
    (f : (TreeN → TreeN → TreeR QStar) → TreeR QStar) :
    ¬ (∀ t : TreeR QStar,
      f (fun m k => ffDelayDiagonal p g m k (ffDelayedPhase p g n t)) =
        ffPersistentPhaseEffect p g false
          (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n t))) := by
  intro h
  have hs := ff_delay_persistent_phase_scores p g n j
  have hp := (h 𝟙).trans hs.1
  have hm := (h (-𝟙)).trans hs.2
  have he := congrArg f (funext fun m => funext fun k => ff_delay_diagonal_blind_all_rounds p g n m k)
  exact delay_three_half_ne_half (hp.symm.trans (he.trans hm))

def ffRegionalSeparationSite : FFLateralSite where
  z := TreeZ.zeroZ
  height := s o
  side := by decide
  address := []
  arity := o
  out := ⟨o, by decide⟩
  inlet := ⟨s o, by decide⟩
  separate := by decide

theorem ff_delay_certified_threshold (p : N) (g : FFLateralSite) (n j : TreeN) :
    let a := ffPersistentPhaseEffect p g false
      (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n (-𝟙)))
    let b := ffPersistentPhaseEffect p g false
      (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n 𝟙))
    a + ofQ (eps (K := QStar) (s (s o))) < 𝟙 ∧
      𝟙 < b + -(ofQ (eps (K := QStar) (s (s o)))) := by
  dsimp only
  obtain ⟨hp, hm⟩ := ff_delay_persistent_phase_scores p g n j
  rw [hp,hm,← ofQ_neg,← ofQ_add,← ofQ_add,← ofQ_one]
  constructor
  · apply TreeR.ofQ_lt_ofQ
    decide
  · apply TreeR.ofQ_lt_ofQ
    decide


def ffDelayTwoModeScore (p : N) (g : FFLateralSite) (j : TreeN) (x : H p) : TreeR QStar :=
  let v := P p (C g) x
  let a := B p (X p g j) v + B p (X p g (s j)) v
  a*a

theorem ff_delay_two_mode_score (p : N) (g : FFLateralSite) (n j : TreeN) (t : TreeR QStar) :
    ffDelayTwoModeScore p g j (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n t)) =
      (𝟙+t)*(𝟙+t) := by
  rw [ff_delay_joins_original_input]
  unfold ffDelayTwoModeScore
  dsimp only
  rw [(ff_phase_full_and_no_return p g j t).1,ff_phase_capture_packet]
  unfold ffPersistentPhasePacket
  have hg : ffCycleGram p (X p g) := ff_buffer_arm_gram p g.node g.arity g.out
  have hn : j ≠ s j := fun h => TreeN.lt_irrefl (s j) (h ▸ TreeN.lt_succ_self j)
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    hg.1,hg.1,hg.2 _ _ hn,hg.2 _ _ (Ne.symm hn),mul_zero,mul_one,add_zero,zero_add]

theorem ff_delay_two_mode_exact_separation (p : N) (g : FFLateralSite) (n j : TreeN) :
    ffDelayTwoModeScore p g j (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n 𝟙)) =
      (𝟙+𝟙)*(𝟙+𝟙) ∧
    ffDelayTwoModeScore p g j (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n (-𝟙))) = 𝟘 := by
  rw [ff_delay_two_mode_score,ff_delay_two_mode_score,add_neg_cancel,mul_zero]
  exact ⟨rfl,rfl⟩


def ffSeparationWindow (p : N) (g : FFLateralSite) (l : TreeN) : H p → H p :=
  r181ResponseEval p (ffWindowDirection p g false l)

private def DelayAgrees (p : N) (g : FFLateralSite) (x : H p) : Prop :=
  ∃ l : TreeN, ∀ b : TreeN, TreeN.PathLE l b →
    ffSeparationWindow p g b x = U p g false x

private theorem delayWindowIn (p : N) (g : FFLateralSite) (k : TreeN) :
    DelayAgrees p g (Y p g k) := by
  have hc : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
  cases k with
  | nil =>
    refine ⟨o, ?_⟩
    intro b _
    change r181ResponseEval p (ffBufferStep p g.node g.arity g.out g.inlet b) (Y p g o) =
      U p g false (Y p g o)
    rw [(ff_lateral_limit_arrows p g o).1]
    exact ff_buffer_admit p g.node g.arity g.out g.inlet hc b
  | cons u k =>
    cases u
    refine ⟨s k, ?_⟩
    intro b hb
    change r181ResponseEval p (ffBufferStep p g.node g.arity g.out g.inlet b) (Y p g (s k)) =
      U p g false (Y p g (s k))
    rw [(ff_lateral_limit_arrows p g k).2.2.1]
    exact ff_buffer_incoming p g.node g.arity g.out g.inlet hc b k (TreeN.lt_of_succ_le hb)

private theorem delayWindowOut (p : N) (g : FFLateralSite) (k : TreeN) :
    DelayAgrees p g (X p g k) := by
  have hc : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
  refine ⟨s k, ?_⟩
  intro b hb
  change r181ResponseEval p (ffBufferStep p g.node g.arity g.out g.inlet b) (X p g k) =
    U p g false (X p g k)
  rw [(ff_lateral_limit_arrows p g k).2.1]
  exact ff_buffer_outgoing p g.node g.arity g.out g.inlet hc b k (TreeN.lt_of_succ_le hb)

private theorem delayWindowCombine (p : N) (g : FFLateralSite) (x y : H p) (t : TreeR QStar)
    (hx : DelayAgrees p g x) (hy : DelayAgrees p g y) : DelayAgrees p g (A p x (S p t y)) := by
  obtain ⟨l,h⟩ := hx
  obtain ⟨l',h'⟩ := hy
  refine ⟨TreeN.maxN l l', ?_⟩
  intro b hb
  unfold ffSeparationWindow at *
  rw [r181ResponseEval_add,r181ResponseEval_scale,ff_lateral_limit_add,ff_lateral_limit_scale,
    h b (TreeN.le_trans (TreeN.le_maxN_left _ _) hb),
    h' b (TreeN.le_trans (TreeN.le_maxN_right _ _) hb)]

private theorem delayWindowOrbitAgrees (p : N) (g : FFLateralSite) (n m : TreeN) (t : TreeR QStar) :
    DelayAgrees p g (I p (U p g false) m (ffDelayedPhase p g n t)) := by
  rcases TreeN.lt_or_eq_or_gt m (s n) with h | h | h
  · have hh := TreeN.add_diff (TreeN.le_of_lt_succ h)
    rw [← hh,ff_delay_input_iter]
    exact delayWindowCombine p g _ _ t (delayWindowIn p g _) (delayWindowIn p g _)
  · rw [h,show s n = s o+n from rfl,ff_delay_joins_original_input]
    change DelayAgrees p g (U p g false (A p (Y p g (s o)) (S p t (Y p g o))))
    rw [ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g o).2.2.1,
      (ff_lateral_limit_arrows p g o).1]
    exact delayWindowCombine p g _ _ t (delayWindowIn p g _) (delayWindowOut p g _)
  · have hh : s (s n) + TreeN.diff (s (s n)) m = m :=
      TreeN.add_diff (TreeN.succ_le_of_lt h)
    let j := TreeN.diff (s (s n)) m
    have hm : s (s j)+n = m := by
      change s (s (j+n)) = m
      rw [TreeN.add_comm j n]
      exact hh
    rw [← hm,ff_delay_joins_original_input,ff_phase_capture_packet]
    exact delayWindowCombine p g _ _ t (delayWindowOut p g _) (delayWindowOut p g _)

theorem ff_delay_finite_window_history_one (p : N) (g : FFLateralSite) (n m : TreeN) (t : TreeR QStar) :
    ∃ l : TreeN, ∀ b k : TreeN, TreeN.PathLE l b → TreeN.PathLE k m →
      I p (ffSeparationWindow p g b) k (ffDelayedPhase p g n t) =
        I p (U p g false) k (ffDelayedPhase p g n t) := by
  induction m with
  | nil =>
    refine ⟨o, ?_⟩
    intro b k _ hk
    have h := TreeN.le_antisymm hk (TreeN.zero_le k)
    rw [h]
    rfl
  | cons u m ih =>
    cases u
    obtain ⟨l,hl⟩ := ih
    obtain ⟨l',hl'⟩ := delayWindowOrbitAgrees p g n m t
    refine ⟨TreeN.maxN l l', ?_⟩
    intro b k hb hk
    have hleft := TreeN.le_trans (TreeN.le_maxN_left l l') hb
    rcases TreeN.lt_or_eq_or_gt k (s m) with hd | he | hg
    · exact hl b k hleft (TreeN.le_of_lt_succ hd)
    · rw [he]
      change ffSeparationWindow p g b (I p (ffSeparationWindow p g b) m (ffDelayedPhase p g n t)) =
        U p g false (I p (U p g false) m (ffDelayedPhase p g n t))
      rw [hl b m hleft (TreeN.le_refl m)]
      exact hl' b (TreeN.le_trans (TreeN.le_maxN_right l l') hb)
    · exact False.elim (TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le hg hk))

theorem ff_delay_common_finite_window (p : N) (g : FFLateralSite) (n m : TreeN) :
    ∃ l : TreeN, ∀ b k : TreeN, TreeN.PathLE l b → TreeN.PathLE k m →
      (I p (ffSeparationWindow p g b) k (ffDelayedPhase p g n 𝟙) =
        I p (U p g false) k (ffDelayedPhase p g n 𝟙)) ∧
      (I p (ffSeparationWindow p g b) k (ffDelayedPhase p g n (-𝟙)) =
        I p (U p g false) k (ffDelayedPhase p g n (-𝟙))) := by
  obtain ⟨lp,hp⟩ := ff_delay_finite_window_history_one p g n m 𝟙
  obtain ⟨lm,hm⟩ := ff_delay_finite_window_history_one p g n m (-𝟙)
  refine ⟨TreeN.maxN lp lm, ?_⟩
  intro b k hb hk
  exact ⟨hp b k (TreeN.le_trans (TreeN.le_maxN_left _ _) hb) hk,
    hm b k (TreeN.le_trans (TreeN.le_maxN_right _ _) hb) hk⟩


theorem ff_delay_no_quarter_accuracy (p : N) (g : FFLateralSite) (n j : TreeN)
    (f : ((k : TreeN) → TreeN.PathLE k n → H p) → TreeR QStar) :
    let lo := ffPersistentPhaseEffect p g false
      (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n (-𝟙)))
    let hi := ffPersistentPhaseEffect p g false
      (I p (U p g false) (s (s j)+n) (ffDelayedPhase p g n 𝟙))
    let e := ofQ (eps (K := QStar) (s (s o)))
    ¬ (f (ffDelayPhaseHistory p g n (ffDelayedPhase p g n (-𝟙))) ≤ lo+e ∧
      hi + -e ≤ f (ffDelayPhaseHistory p g n (ffDelayedPhase p g n 𝟙))) := by
  dsimp only
  intro h
  have hh := ff_delay_certified_threshold p g n j
  dsimp only at hh
  have hu := h.1
  rw [← ff_delay_history_equal] at hu
  have hb := TreeR.lt_of_lt_of_le hh.2 (TreeR.le_trans h.2 hu)
  exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le hb (TreeR.le_of_lt hh.1))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_separation_certified_interval
#print axioms LocalStar.Rootless.ff_separation_eventual_certificate
#print axioms LocalStar.Rootless.ff_delay_input_dark
#print axioms LocalStar.Rootless.ff_delay_input_step
#print axioms LocalStar.Rootless.ff_delay_input_iter
#print axioms LocalStar.Rootless.ff_delay_prefix_dark
#print axioms LocalStar.Rootless.ff_delay_joins_original_input
#print axioms LocalStar.Rootless.ff_delay_equal_input_energy
#print axioms LocalStar.Rootless.ff_delay_history_equal
#print axioms LocalStar.Rootless.ff_delay_persistent_phase_scores
#print axioms LocalStar.Rootless.ff_delay_diagonal_blind_after_capture
#print axioms LocalStar.Rootless.ff_delay_no_uniform_history_predictor

#print axioms LocalStar.Rootless.ff_delay_first_regional_vector
#print axioms LocalStar.Rootless.ff_delay_diagonal_blind_all_rounds
#print axioms LocalStar.Rootless.ff_delay_no_diagonal_predictor
#print axioms LocalStar.Rootless.ffRegionalSeparationSite
#print axioms LocalStar.Rootless.ff_delay_certified_threshold

#print axioms LocalStar.Rootless.ff_separation_dyadic_rational_brackets

#print axioms LocalStar.Rootless.ffDelayDiagonal
#print axioms LocalStar.Rootless.ffDelayPhaseHistory
#print axioms LocalStar.Rootless.ffDelayedPhase
#print axioms LocalStar.Rootless.ffDelayTwoModeScore
#print axioms LocalStar.Rootless.ff_delay_two_mode_score
#print axioms LocalStar.Rootless.ff_delay_two_mode_exact_separation

#print axioms LocalStar.Rootless.ffSeparationWindow
#print axioms LocalStar.Rootless.ff_delay_finite_window_history_one
#print axioms LocalStar.Rootless.ff_delay_common_finite_window

#print axioms LocalStar.Rootless.ff_delay_no_quarter_accuracy
