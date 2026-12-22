import DiagonalEscape

open CSR CRing TField TOField ListOps TreeR LocalStar LocalStar.Rootless

namespace CNNA.DiagonalEscape

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "J" => TreeZ.ofN
local notation "LE" => TreeN.PathLE
local notation "N" => OmegaNode o
local notation "E" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaEdgeExhaustion
local notation "P" => r164EdgeProjection
local notation "T" => p3selTransport TreeZ.oneZ
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Q" => omegaHaarCompletion_energy
local notation "C" => r164EdgeCoord
local notation "tr" => omegaTranslateEdge o
local notation "R" => TreeR QStar

theorem spine_step (n : TreeN) (z : TreeZ) (h : InL z (omegaSpineCoords n)) :
        InL (z + -(𝟙 : TreeZ)) (omegaSpineCoords (s n)) := by
    rcases inL_appL_cases _ _ h with hp|hm
    · obtain ⟨k,hk,rfl⟩ := inL_mapL_inv hp
      have hk' := TreeN.le_of_lt_succ (omegaChildPrefix_lt (s n) k hk)
      cases k with
      | nil =>
          change InL (J o + -(𝟙 : TreeZ)) _
          rw [TreeZ.ofN_zero,zero_add,← TreeZ.ofN_one]
          exact inL_appL_right _ (inL_mapL (fun i => -J i)
              (omegaUpTo_mem (TreeN.PathLE.succ_le _ _ (TreeN.zero_le n))))
      | cons u k =>
          cases u
          change InL (J (s k) + -(𝟙 : TreeZ)) _
          rw [← TreeN.add_one,TreeZ.ofN_add,TreeZ.ofN_one,add_assoc,add_neg_cancel,add_zero]
          exact inL_appL_left _ (inL_mapL J (omegaUpTo_mem
              (TreeN.le_trans (TreeN.le_succ k) (TreeN.le_trans hk' (TreeN.le_succ n)))))
    · obtain ⟨k,hk,rfl⟩ := inL_mapL_inv hm
      have hk' := TreeN.le_of_lt_succ (omegaChildPrefix_lt (s n) k hk)
      change InL (-J k + -(𝟙 : TreeZ)) _
      rw [← neg_add,← TreeZ.ofN_one,← TreeZ.ofN_add,TreeN.add_one]
      exact inL_appL_right _ (inL_mapL (fun i => -J i)
          (omegaUpTo_mem (TreeN.PathLE.succ_le _ _ hk')))

theorem words_mono (L K : List TreeN) (h : ∀ i, InL i L → InL i K)
        (n m : TreeN) (hn : LE n m) (w : Word TreeN) (hw : InL w (omegaWordsUpTo L n)) :
        InL w (omegaWordsUpTo K m) := by
    induction hn generalizing w with
    | zero_le m =>
        rcases hw with rfl|hb
        · exact omegaWordsUpTo_mem K [] m (fun _ hx => hx.elim) (TreeN.zero_le m)
        · exact hb.elim
    | succ_le c d _ ih =>
        rw [omegaWordsUpTo] at hw ⊢
        rcases hw with e|hh
        · exact Or.inl e
        · obtain ⟨u,hu,hw'⟩ := (inL_bindL_iff _ _ _).mp hh
          obtain ⟨k,hk,rfl⟩ := inL_mapL_inv hw'
          exact Or.inr ((inL_bindL_iff _ _ _).mpr ⟨u,ih u hu,inL_mapL (fun i => i::u) (h k hk)⟩)

theorem stage_step (n : TreeN) (e : E) (h : InL e (omegaEdgeRawStage n)) :
        InL (tr (-(𝟙 : TreeZ)) e) (omegaEdgeRawStage (s n)) := by
    obtain ⟨v,hv,he⟩ := (inL_bindL_iff _ _ _).mp h
    obtain ⟨c,hc,rfl⟩ := inL_mapL_inv he
    obtain ⟨z,hz,hw⟩ := (inL_bindL_iff _ _ _).mp hv
    obtain ⟨w,hh,rfl⟩ := inL_mapL_inv hw
    have hup (i : TreeN) (hi : InL i (omegaUpTo n)) : InL i (omegaUpTo (s n)) :=
        omegaUpTo_mem (TreeN.le_of_lt (omegaChildPrefix_lt (s n) i hi))
    have hword := words_mono _ _ hup _ _ (TreeN.le_succ n) w hh
    change InL (omegaTranslate o (-(𝟙 : TreeZ)) (omegaDescend o (.spine z) w),c) _
    rw [omegaTranslate_descend,omegaTranslate]
    apply (inL_bindL_iff _ _ _).mpr
    let v := omegaDescend o (.spine (z + -(𝟙 : TreeZ))) w
    refine ⟨v,?_,inL_mapL (fun i => (v,i)) (hup c hc)⟩
    exact (inL_bindL_iff _ _ _).mpr ⟨_,spine_step n z hz,
        inL_mapL (fun u => omegaDescend o (.spine (z + -(𝟙 : TreeZ))) u) hword⟩

theorem cumulative_step (n : TreeN) (e : E) (h : InL e (omegaEdgeCumulative n)) :
        InL (tr (-(𝟙 : TreeZ)) e) (omegaEdgeCumulative (s n)) := by
    induction n with
    | nil => exact omegaEdgeCumulative_stage _ _ (stage_step o e h)
    | cons u n ih =>
        cases u
        rw [omegaEdgeCumulative] at h
        rcases inL_appL_cases _ _ h with hs|hp
        · exact omegaEdgeCumulative_stage _ _ (stage_step (s n) e hs)
        · exact inL_appL_right _ (ih hp)

theorem window_step (n : TreeN) (e : E) (h : InL e (W n)) :
        InL (tr (-(𝟙 : TreeZ)) e) (W (s n)) :=
    (FTree.mem_dedupL _ _).mpr (cumulative_step n e ((FTree.mem_dedupL _ _).mp h))

variable (p : N)

def fixed (x : H p) (m : TreeN) := P p (W m) x = x

theorem fixed_cut (x : H p) (m : TreeN) :
        fixed p (P p (W m) x) m :=
    r164EdgeProjection_idem p _ (omegaEdgeExhaustion_nodup m) x

theorem fixed_larger (x : H p) {d m : TreeN} (hx : fixed p x d) (h : LE d m) :
        fixed p x m := by
    apply (r164EdgeProjection_fixed_iff p _ (omegaEdgeExhaustion_nodup m) x).mpr
    intro e he
    exact (r164EdgeProjection_fixed_iff p _ (omegaEdgeExhaustion_nodup d) x).mp hx e
        (fun hd => he (omegaEdgeExhaustion_nested d m h e hd))

theorem fixed_step (x : H p) {m : TreeN} (hx : fixed p x m) :
        fixed p (T p x) (s m) := by
    apply (r164EdgeProjection_fixed_iff p _ (omegaEdgeExhaustion_nodup (s m)) _).mpr
    intro e he
    rw [p3dq_transport_coord]
    apply (r164EdgeProjection_fixed_iff p _ (omegaEdgeExhaustion_nodup m) x).mp hx
    intro hf
    have hg := window_step m _ hf
    have hinv := p3dq_edge_translate_inverse (-(𝟙 : TreeZ)) e
    rw [neg_neg] at hinv
    change InL (tr (-(𝟙 : TreeZ)) (tr (𝟙 : TreeZ) e)) (W (s m)) at hg
    rw [hinv] at hg
    exact he hg

theorem fixed_run (x : H p) {d : TreeN} (hx : fixed p x d) (t : TreeN) :
        fixed p (orbit p x t) (t+d) := by
    induction t with
    | nil => exact hx
    | cons u t ih =>
        cases u
        exact fixed_step p _ ih

theorem spatial_buffer (x : H p) {d m t : TreeN} (h : LE (t+d) m) :
        fixed p (orbit p (P p (W d) x) t) m :=
    fixed_larger p _ (fixed_run p _ (fixed_cut p x d) t) h

def clipped (x : H p) (width : TreeN → TreeN) : TreeN → H p
    | [] => P p (W (width o)) x
    | _::t => P p (W (width (s t))) (T p (clipped x width t))

def room (width : TreeN → TreeN) (d t : TreeN) :=
    ∀ j, LE j t → LE (j+d) (width j)

theorem clipped_fixed (x : H p) (width : TreeN → TreeN) (t : TreeN) :
        fixed p (clipped p x width t) (width t) := by
    cases t with
    | nil => exact fixed_cut p x _
    | cons u t => cases u; exact fixed_cut p _ _

theorem clipped_exact (x : H p) (width : TreeN → TreeN) {d t : TreeN}
        (hx : fixed p x d) (h : room width d t) :
        clipped p x width t = orbit p x t := by
    induction t with
    | nil => exact fixed_larger p x hx (h o (TreeN.le_refl o))
    | cons u t ih =>
        cases u
        have hprev : room width d t := fun j hj => h j (TreeN.le_trans hj (TreeN.le_succ t))
        rw [clipped,ih hprev]
        exact fixed_larger p _ (fixed_run p x hx (s t)) (h _ (TreeN.le_refl _))

def mask (x y : H p) : Prop :=
    ∀ e, C p y e = 𝟘 ∨ C p y e = C p x e

theorem mask_cut (x y : H p) (h : mask p x y) (m : TreeN) :
        mask p x (P p (W m) y) := by
    intro e
    cases he : memB e (W m) with
    | true =>
        have hc : C p (P p (W m) y) e = C p y e :=
            r164EdgeSum_coord_in p _ (omegaEdgeExhaustion_nodup m) _ _ ((memB_iff _ _).mp he)
        rw [hc]
        exact h e
    | false =>
        exact Or.inl (r164EdgeSum_coord_out p _ (omegaEdgeExhaustion_nodup m) _ _
            ((memB_false_iff _ _).mp he))

theorem mask_step (x y : H p) (h : mask p x y) : mask p (T p x) (T p y) := by
    intro e
    rw [p3dq_transport_coord,p3dq_transport_coord]
    exact h _

theorem clipped_mask (x : H p) (width : TreeN → TreeN) (t : TreeN) :
        mask p (orbit p x t) (clipped p x width t) := by
    induction t with
    | nil => exact mask_cut p x x (fun _ => Or.inr rfl) _
    | cons u t ih => exact mask_cut p _ _ (mask_step p _ _ ih) _

theorem mask_pair (x y : H p) {m : TreeN} (hy : fixed p y m) (h : mask p x y) :
        B p x y = B p y y := by
    have aux (z : H p) : B p z y = SComplex.sumRL (W m) (fun e => C p y e * C p z e) :=
        (congrArg (B p z) hy.symm).trans (r164EdgeSum_pair_right p _ _ z)
    rw [aux x,aux y]
    apply SComplex.sumRL_congr
    intro e _
    rcases h e with hz|he
    · rw [hz,zero_mul,zero_mul]
    · rw [he]

theorem split_pair (x y : H p) (h : B p x y = B p y y) :
        Q p (D p x y) + Q p y = Q p x := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p y x,h,add_neg_cancel,neg_zero,add_zero,
        add_assoc,neg_add_cancel,add_zero]

theorem cut_pair (x : H p) (m : TreeN) :
        B p x (P p (W m) x) = B p (P p (W m) x) (P p (W m) x) := by
    rw [r164EdgeProjection_selfAdjoint p _ x (P p (W m) x),
        r164EdgeProjection_idem p _ (omegaEdgeExhaustion_nodup m)]

theorem clipped_split (x : H p) (width : TreeN → TreeN) (t : TreeN) :
        Q p (D p (orbit p x t) (clipped p x width t)) + Q p (clipped p x width t) = Q p x :=
    (split_pair p _ _ (mask_pair p _ _ (clipped_fixed p x width t)
        (clipped_mask p x width t))).trans (orbit_energy p x t)

theorem clipped_pair (x y : H p) (width : TreeN → TreeN) {d t : TreeN}
        (hy : fixed p y d) (h : room width d t) :
        B p (clipped p x width t) (orbit p y t) = B p x y := by
    induction t with
    | nil =>
        change B p (P p (W (width o)) x) y = _
        have hh : P p (W (width o)) y = y := fixed_larger p y hy (h o (TreeN.le_refl o))
        rw [r164EdgeProjection_selfAdjoint,hh]
    | cons u t ih =>
        cases u
        have hprev : room width d t := fun j hj => h j (TreeN.le_trans hj (TreeN.le_succ t))
        have hh : P p (W (width (s t))) (orbit p y (s t)) = orbit p y (s t) :=
            fixed_larger p _ (fixed_run p y hy (s t)) (h _ (TreeN.le_refl _))
        rw [clipped,r164EdgeProjection_selfAdjoint]
        erw [hh]
        change B p (T p (clipped p x width t)) (T p (orbit p y t)) = _
        rw [p3sel_transport_pair,ih hprev]

theorem three_part (x y v : H p) (hxy : B p x y = B p y y) (hyv : B p y v = B p v v) :
        Q p (D p x y) + Q p (D p y v) + Q p v = Q p x := by
    rw [add_assoc,split_pair p y v hyv,split_pair p x y hxy]

theorem exact_remainder (x y : H p) {d t m : TreeN} (hy : fixed p y m)
        (h : mask p (orbit p x t) y)
        (hv : B p y (orbit p (P p (W d) x) t) = B p x (P p (W d) x)) :
        Q p (D p (orbit p x t) y) + Q p (D p y (orbit p (P p (W d) x) t)) =
            Q p (D p x (P p (W d) x)) := by
    have hc := cut_pair p x d
    have hb := hv.trans (hc.trans (orbit_pair p _ _ t).symm)
    have h3 := three_part p _ _ _ (mask_pair p _ _ hy h) hb
    rw [orbit_energy,orbit_energy] at h3
    exact CRing.add_right_cancel (h3.trans (split_pair p _ _ hc).symm)

theorem clipped_remainder (x : H p) (width : TreeN → TreeN) {d t : TreeN}
        (h : room width d t) :
        Q p (D p (orbit p x t) (clipped p x width t)) +
            Q p (D p (clipped p x width t) (orbit p (P p (W d) x) t)) =
            Q p (D p x (P p (W d) x)) :=
    exact_remainder p x _ (clipped_fixed p x width t) (clipped_mask p x width t)
        (clipped_pair p _ _ width (fixed_cut p x d) h)

theorem seen_remainder (x : H p) {d m t : TreeN} (h : LE (t+d) m) :
        Q p (D p (orbit p x t) (seen p x m t)) +
            Q p (D p (seen p x m t) (orbit p (P p (W d) x) t)) =
            Q p (D p x (P p (W d) x)) := by
    apply exact_remainder p x _ (fixed_cut p _ m)
        (mask_cut p _ _ (fun _ => Or.inr rfl) m)
    have hf : P p (W m) (orbit p (P p (W d) x) t) = orbit p (P p (W d) x) t :=
        spatial_buffer p x h
    rw [r164EdgeProjection_selfAdjoint,hf,orbit_pair]

theorem residual_bound (x : R) (y : H p) {z : R} (h : x + Q p y = z) : x ≤ z := by
    have hh := TreeR.add_le_add_left x (omegaHaarCompletion_energy_nonneg p y)
    rw [add_zero,h] at hh
    exact hh

def tolerance (k : TreeN) := TreeR.ofQ (eps (K := QStar) k)

theorem diagonal_bounds (x : H p) :
        ∃ μ : TreeN → TreeN, ∀ k t,
            (∀ m, LE (t + μ k) m →
                Q p (D p (orbit p x t) (seen p x m t)) ≤ tolerance k) ∧
            (∀ width, room width (μ k) t →
                Q p (D p (orbit p x t) (clipped p x width t)) ≤ tolerance k) := by
    obtain ⟨μ,hμ⟩ := p3bs_completion_has_modulus p x
    refine ⟨μ,fun k t => ?_⟩
    have ha := hμ k (μ k) (TreeN.le_refl _)
    constructor
    · intro m hm
      exact TreeR.le_trans (residual_bound p _ _ (seen_remainder p x hm)) ha
    · intro width hw
      exact TreeR.le_trans (residual_bound p _ _ (clipped_remainder p x width hw)) ha

theorem fixed_horizon (x : H p) :
        ∃ μ : TreeN → TreeN, ∀ k horizon m, LE (horizon + μ k) m →
            ∀ t, LE t horizon →
            Q p (D p (orbit p x t) (seen p x m t)) ≤ tolerance k ∧
            Q p (D p (orbit p x t) (clipped p x (fun _ => m) t)) ≤ tolerance k := by
    obtain ⟨μ,hμ⟩ := diagonal_bounds p x
    refine ⟨μ,?_⟩
    intro k horizon m hm t ht
    have hroom (j : TreeN) (hj : LE j t) : LE (j + μ k) m := by
        obtain ⟨d,hd⟩ := TreeN.exists_of_le (TreeN.le_trans hj ht)
        rw [hd,TreeN.add_assoc,TreeN.add_comm d,← TreeN.add_assoc] at hm
        exact TreeN.le_trans (TreeN.le_add _ _) hm
    exact ⟨(hμ k t).1 m (hroom t (TreeN.le_refl _)),(hμ k t).2 _ hroom⟩

end CNNA.DiagonalEscape
