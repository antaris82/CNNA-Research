import Rootless_Global.G687HaarBoundaryUltrametric
import BoundaryTopology.Cylinders

namespace LocalStar.Rootless

section
variable {α : Type} [DecidableEq α]

def p3amPrefixCap (r s : Ray α) : TreeN → TreeN
  | [] => TreeN.zero
  | _::n => pickD (Ray.decAgree (TreeN.succ n) r s) (TreeN.succ n) (p3amPrefixCap r s n)

theorem p3am_cap_agree_step (r s : Ray α) (n : TreeN) (h : Ray.Agree (TreeN.succ n) r s) :
    p3amPrefixCap r s (TreeN.succ n) = TreeN.succ n := by
  change pickD (Ray.decAgree (TreeN.succ n) r s) (TreeN.succ n) (p3amPrefixCap r s n) = _
  exact pickD_pos h _

theorem p3am_cap_diff_step (r s : Ray α) (n : TreeN) (h : ¬ Ray.Agree (TreeN.succ n) r s) :
    p3amPrefixCap r s (TreeN.succ n) = p3amPrefixCap r s n := by
  change pickD (Ray.decAgree (TreeN.succ n) r s) (TreeN.succ n) (p3amPrefixCap r s n) = _
  exact pickD_neg h _

theorem p3am_cap_bound (r s : Ray α) (n : TreeN) : TreeN.PathLE (p3amPrefixCap r s n) n := by
  induction n with
  | nil => exact TreeN.le_refl _
  | cons u n ih =>
    cases u
    change TreeN.PathLE (p3amPrefixCap r s (TreeN.succ n)) (TreeN.succ n)
    letI : Decidable (Ray.Agree (TreeN.succ n) r s) := Ray.decAgree (TreeN.succ n) r s
    by_cases h : Ray.Agree (TreeN.succ n) r s
    · rw [p3am_cap_agree_step r s n h]
      exact TreeN.le_refl _
    · rw [p3am_cap_diff_step r s n h]
      exact TreeN.le_trans ih (TreeN.le_succ n)

theorem p3am_cap_threshold (r s : Ray α) (k n : TreeN) (hkn : TreeN.PathLE k n) :
    TreeN.PathLE k (p3amPrefixCap r s n) ↔ Ray.Agree k r s := by
  induction n generalizing k with
  | nil =>
    have he := TreeN.le_antisymm hkn (TreeN.zero_le k)
    subst k
    exact ⟨fun _ => rfl,fun _ => TreeN.le_refl _⟩
  | cons u n ih =>
    cases u
    change TreeN.PathLE k (TreeN.succ n) at hkn
    change TreeN.PathLE k (p3amPrefixCap r s (TreeN.succ n)) ↔ Ray.Agree k r s
    letI : Decidable (Ray.Agree (TreeN.succ n) r s) := Ray.decAgree (TreeN.succ n) r s
    by_cases h : Ray.Agree (TreeN.succ n) r s
    · rw [p3am_cap_agree_step r s n h]
      exact ⟨fun _ => Ray.agree_mono hkn h,fun _ => hkn⟩
    · rw [p3am_cap_diff_step r s n h]
      constructor
      · intro hc
        exact (ih k (TreeN.le_trans hc (p3am_cap_bound r s n))).1 hc
      · intro ha
        rcases TreeN.eq_or_lt_of_le hkn with he | hl
        · have hn : Ray.Agree (TreeN.succ n) r s := by
            rw [← he]
            exact ha
          exact False.elim (h hn)
        · exact (ih k (TreeN.le_of_lt_succ hl)).2 ha

theorem p3am_cap_agrees (r s : Ray α) (n : TreeN) : Ray.Agree (p3amPrefixCap r s n) r s :=
  (p3am_cap_threshold r s _ n (p3am_cap_bound r s n)).1 (TreeN.le_refl _)

theorem p3am_cap_full_iff (r s : Ray α) (n : TreeN) : p3amPrefixCap r s n = n ↔ Ray.Agree n r s := by
  constructor
  · intro h
    have ha := p3am_cap_agrees r s n
    rw [h] at ha
    exact ha
  · intro h
    exact TreeN.le_antisymm (p3am_cap_bound r s n) ((p3am_cap_threshold r s n n (TreeN.le_refl _)).2 h)

theorem p3am_cap_symm (r s : Ray α) (n : TreeN) : p3amPrefixCap r s n = p3amPrefixCap s r n := by
  apply TreeN.le_antisymm
  · exact (p3am_cap_threshold s r _ n (p3am_cap_bound r s n)).2 (Ray.agree_symm (p3am_cap_agrees r s n))
  · exact (p3am_cap_threshold r s _ n (p3am_cap_bound s r n)).2 (Ray.agree_symm (p3am_cap_agrees s r n))

theorem p3am_cap_mono (r s : Ray α) (n m : TreeN) (h : TreeN.PathLE n m) :
    TreeN.PathLE (p3amPrefixCap r s n) (p3amPrefixCap r s m) :=
  (p3am_cap_threshold r s _ m (TreeN.le_trans (p3am_cap_bound r s n) h)).2 (p3am_cap_agrees r s n)

theorem p3am_cap_stable (r s : Ray α) (n m : TreeN) (h : TreeN.PathLE n m) (hd : ¬ Ray.Agree n r s) :
    p3amPrefixCap r s m = p3amPrefixCap r s n := by
  apply TreeN.le_antisymm _ (p3am_cap_mono r s n m h)
  have hb : TreeN.PathLE (p3amPrefixCap r s m) n := by
    apply TreeN.le_of_not_lt
    intro hl
    exact hd (Ray.agree_mono (TreeN.le_of_lt hl) (p3am_cap_agrees r s m))
  exact (p3am_cap_threshold r s _ n hb).2 (p3am_cap_agrees r s m)

theorem p3am_cap_trans (r s t : Ray α) (n k : TreeN)
    (hr : TreeN.PathLE k (p3amPrefixCap r s n)) (hs : TreeN.PathLE k (p3amPrefixCap s t n)) :
    TreeN.PathLE k (p3amPrefixCap r t n) := by
  have hk := TreeN.le_trans hr (p3am_cap_bound r s n)
  exact (p3am_cap_threshold r t k n hk).2 (Ray.agree_trans ((p3am_cap_threshold r s k n hk).1 hr)
    ((p3am_cap_threshold s t k n hk).1 hs))

end

theorem p3am_cap_is_common_depth {q : TreeN} (r s : Ray (Child q)) (n : TreeN) :
    p3amPrefixCap r s n = r165CommonPrefixDepth (Ray.prefixAt r n) (Ray.prefixAt s n) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change p3amPrefixCap r s (TreeN.succ n) = r165CommonPrefixDepth (r n :: Ray.prefixAt r n) (s n :: Ray.prefixAt s n)
    letI : Decidable (Ray.Agree (TreeN.succ n) r s) := Ray.decAgree (TreeN.succ n) r s
    by_cases h : Ray.Agree (TreeN.succ n) r s
    · rw [p3am_cap_agree_step r s n h]
      have he : r n :: Ray.prefixAt r n = s n :: Ray.prefixAt s n := h
      rw [he,r165CommonPrefixDepth_self]
      change TreeN.succ n = TreeN.succ (Word.depth (Ray.prefixAt s n))
      rw [Ray.depth_prefixAt]
    · rw [p3am_cap_diff_step r s n h,r165CommonPrefixDepth_step _ _ _ _ (show r n :: Ray.prefixAt r n ≠ s n :: Ray.prefixAt s n from h),ih]

theorem p3am_common_depth_threshold {q : TreeN} (r s : Ray (Child q)) (k n : TreeN) (h : TreeN.PathLE k n) :
    TreeN.PathLE k (r165CommonPrefixDepth (Ray.prefixAt r n) (Ray.prefixAt s n)) ↔ Ray.Agree k r s := by
  rw [← p3am_cap_is_common_depth]
  exact p3am_cap_threshold r s k n h

theorem p3am_cylinder_stable {q : TreeN} (r s : Ray (Child q)) (n m : TreeN)
    (h : TreeN.PathLE n m) (hd : ¬ Ray.Agree n r s) :
    r181CylinderDistance (Ray.prefixAt r m) (Ray.prefixAt s m) =
      r181CylinderDistance (Ray.prefixAt r n) (Ray.prefixAt s n) := by
  have hm : ¬ Ray.Agree m r s := fun ha => hd (Ray.agree_mono h ha)
  unfold r181CylinderDistance
  rw [ite_eq_right (show Ray.prefixAt r m ≠ Ray.prefixAt s m from hm),
    ite_eq_right (show Ray.prefixAt r n ≠ Ray.prefixAt s n from hd),
    ← p3am_cap_is_common_depth r s m,← p3am_cap_is_common_depth r s n,
    p3am_cap_stable r s n m h hd]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3amPrefixCap
#print axioms LocalStar.Rootless.p3am_cap_agree_step
#print axioms LocalStar.Rootless.p3am_cap_diff_step
#print axioms LocalStar.Rootless.p3am_cap_bound
#print axioms LocalStar.Rootless.p3am_cap_threshold
#print axioms LocalStar.Rootless.p3am_cap_agrees
#print axioms LocalStar.Rootless.p3am_cap_full_iff
#print axioms LocalStar.Rootless.p3am_cap_symm
#print axioms LocalStar.Rootless.p3am_cap_mono
#print axioms LocalStar.Rootless.p3am_cap_stable
#print axioms LocalStar.Rootless.p3am_cap_trans
#print axioms LocalStar.Rootless.p3am_cap_is_common_depth
#print axioms LocalStar.Rootless.p3am_common_depth_threshold
#print axioms LocalStar.Rootless.p3am_cylinder_stable
