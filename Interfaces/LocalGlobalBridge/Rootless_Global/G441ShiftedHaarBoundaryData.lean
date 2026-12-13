import Rootless_Global.G440SelectedConeLaminarity
import Rootless_Global.G436TrackedBalancedBoundary

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaHaarSuffix_same_depth {q : TreeN} (u v : Word (Child q))
    (hdepth : Word.depth u = Word.depth v) (h : ∃ t : Word (Child q), u = appL t v) : u = v := by
  obtain ⟨t,ht⟩ := h
  have hd : Word.depth t + Word.depth v = TreeN.zero + Word.depth v := by
    calc
      _ = Word.depth (appL t v) := (WordAlg.depth_appL t v).symm
      _ = Word.depth u := congrArg (fun w : Word (Child q) => Word.depth w) ht.symm
      _ = _ := hdepth
  have hz : Word.depth t = TreeN.zero := TreeN.add_right_cancel hd
  cases t with
  | nil => exact ht
  | cons c t => cases hz

theorem omegaHaarSameDepth_overlap {q : TreeN} (root : OmegaNode TreeN.zero) (u v : Word (Child q))
    (hdepth : Word.depth u = Word.depth v) (x : OmegaNode TreeN.zero)
    (hu : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root u) x)
    (hv : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root v) x) : u = v := by
  cases omegaSelectedCone_overlap_comparable TreeN.zero root u v x hu hv with
  | inl h => exact omegaHaarSuffix_same_depth u v hdepth h
  | inr h => exact (omegaHaarSuffix_same_depth v u hdepth.symm h).symm

theorem omegaHaarCylinder_split {α : Type} (k n : TreeN) (w : Word α) (h : Word.depth w = k+n) :
    ∃ s t : Word α, Word.depth s = k ∧ Word.depth t = n ∧ w = appL s t ∧ omegaCylinderOldWord k w = t := by
  induction k generalizing w with
  | nil => exact ⟨[],w,rfl,h,rfl,rfl⟩
  | cons a k ih =>
    cases a
    cases w with
    | nil => cases h
    | cons c w =>
      have hw : Word.depth w = k+n := congrArg (fun t : TreeN => match t with | [] => [] | _ :: t => t) h
      obtain ⟨s,t,hs,ht,he,ho⟩ := ih w hw
      exact ⟨c::s,t,congrArg TreeN.succ hs,ht,congrArg (List.cons c) he,ho⟩

def omegaHaarBlockValue {q : TreeN} (u : Word (Child q)) (A : TreeN → QStar) : Word (Child q) → QStar
  | [] => 𝟘
  | c::v => if v = u then A c.idx else 𝟘

def omegaHaarBlockCode {q : TreeN} (u : Word (Child q)) (A : TreeN → QStar) : OmegaFiniteCylinderCode q :=
  ⟨TreeN.succ (Word.depth u),omegaCylinderLevelRestrict q (TreeN.succ (Word.depth u)) (omegaHaarBlockValue u A)⟩

theorem omegaHaarBlockValue_child {q : TreeN} (u : Word (Child q)) (A : TreeN → QStar) (c : Child q) :
    omegaHaarBlockValue u A (c::u) = A c.idx := by
  unfold omegaHaarBlockValue
  exact ite_eq_left rfl

theorem omegaHaarBlockValue_outside {q : TreeN} (u : Word (Child q)) (A : TreeN → QStar) (w : Word (Child q))
    (h : ¬ InL w (mapL (fun c : Child q => c::u) (Child.enum q))) : omegaHaarBlockValue u A w = 𝟘 := by
  cases w with
  | nil => rfl
  | cons c v =>
    unfold omegaHaarBlockValue
    apply ite_eq_right
    intro he
    apply h
    rw [he]
    exact inL_mapL (fun d : Child q => d::u) (Child.mem_enum q c)

theorem omegaHaarBlockValue_mean_zero {q : TreeN} (u : Word (Child q)) (A : TreeN → QStar)
    (h : FinSum.sumC q (fun c => A c.idx) = 𝟘) : OmegaCylinderBalanced q (omegaHaarBlockValue u A) := by
  intro w
  by_cases he : w = u
  · subst w
    rw [FinSum.sumC_congr (fun c => omegaHaarBlockValue_child u A c)]
    exact h
  · have hz : ∀ c : Child q, omegaHaarBlockValue u A (c::w) = 𝟘 := by
      intro c
      unfold omegaHaarBlockValue
      exact ite_eq_right he
    rw [FinSum.sumC_congr hz,FinSum.sumC_zero]

theorem omegaHaarBlockPair_exact {q : TreeN} (u : Word (Child q)) (A B : TreeN → QStar) :
    omegaCylinderPair q (TreeN.succ (Word.depth u)) (omegaHaarBlockValue u A) (omegaHaarBlockValue u B) =
      omegaSectorCylinderWeight q (TreeN.succ (Word.depth u)) * FinSum.sumC q (fun c => A c.idx * B c.idx) := by
  let n := TreeN.succ (Word.depth u)
  let L := mapL (fun c : Child q => c::u) (Child.enum q)
  let f := fun w => omegaHaarBlockValue u A w * omegaHaarBlockValue u B w
  have hL : NodupL L := sectorNodupMap _ _ (fun c d h => (List.cons.inj h).1) (Child.nodup_enum q)
  have hsub : ∀ w, InL w L → InL w (omegaSectorWords q n) := by
    intro w hw
    obtain ⟨c,_,rfl⟩ := inL_mapL_inv hw
    exact omegaSectorWords_complete q (c::u)
  have hz : ∀ w, InL w (omegaSectorWords q n) → ¬ InL w L → f w = 𝟘 := by
    intro w _ hw
    change omegaHaarBlockValue u A w * omegaHaarBlockValue u B w = 𝟘
    rw [omegaHaarBlockValue_outside u A w hw,zero_mul]
  have hs := sumL_sub_carrier hL (omegaSectorWords_nodup q n) hsub hz
  unfold omegaCylinderPair
  rw [← omegaSectorWords_sum]
  change omegaSectorCylinderWeight q n * sumL (omegaSectorWords q n) f = _
  rw [← hs]
  unfold L
  rw [sectorSumMap,FinSum.sumC_eq_fold,← sumL_eq_sumList]
  apply congrArg (fun x : QStar => omegaSectorCylinderWeight q n * x)
  apply sumL_congr
  intro c _
  change omegaHaarBlockValue u A (c::u) * omegaHaarBlockValue u B (c::u) = _
  rw [omegaHaarBlockValue_child,omegaHaarBlockValue_child]

theorem omegaHaarBlockCode_pair_same {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (A B : TreeN → QStar) :
    omegaFiniteCylinderPair (omegaHaarBlockCode u A) (omegaHaarBlockCode u B) =
      omegaSectorCylinderWeight q (TreeN.succ (Word.depth u)) * FinSum.sumC q (fun c => A c.idx * B c.idx) := by
  rw [omegaFiniteCylinderPair_common hq (omegaHaarBlockCode u A) (omegaHaarBlockCode u B) TreeN.zero TreeN.zero rfl]
  change omegaCylinderPair q (TreeN.succ (Word.depth u))
    (omegaCylinderLevelExtend q (TreeN.succ (Word.depth u))
      (omegaCylinderLevelRestrict q (TreeN.succ (Word.depth u)) (omegaHaarBlockValue u A)))
    (omegaCylinderLevelExtend q (TreeN.succ (Word.depth u))
      (omegaCylinderLevelRestrict q (TreeN.succ (Word.depth u)) (omegaHaarBlockValue u B))) = _
  rw [omegaCylinderPair_eq_of_level q _ _ _ _ _ (omegaCylinderLevelExtend_restrict_at q _ _) (omegaCylinderLevelExtend_restrict_at q _ _)]
  exact omegaHaarBlockPair_exact u A B

theorem omegaHaarBlockCode_at_oldWord {q : TreeN} (u : Word (Child q)) (A : TreeN → QStar)
    (k : TreeN) (w : Word (Child q)) (h : Word.depth w = k+TreeN.succ (Word.depth u)) :
    omegaFiniteCylinderAt (omegaHaarBlockCode u A) k w = omegaHaarBlockValue u A (omegaCylinderOldWord k w) := by
  unfold omegaFiniteCylinderAt
  rw [omegaCylinderLiftMany_oldWord]
  change omegaCylinderLevelExtend q (TreeN.succ (Word.depth u))
    (omegaCylinderLevelRestrict q (TreeN.succ (Word.depth u)) (omegaHaarBlockValue u A)) (omegaCylinderOldWord k w) = _
  exact omegaCylinderLevelExtend_restrict_at q _ _ _ (omegaCylinderOldWord_exactDepth _ k w h)

theorem omegaShiftedHaarMode_boundary_level (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ b))) (A : TreeN → QStar) (k : TreeN)
    (w : Word (Child (TreeN.succ b))) (hw : Word.depth w = k+TreeN.succ (Word.depth u)) :
    omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root u) A (omegaSelectedWordNode TreeN.zero root w) =
      omegaFiniteCylinderAt (omegaHaarBlockCode u A) k w * (𝟙 + -omegaNoteDecay b (TreeN.succ k)) := by
  obtain ⟨s,t,hs,ht,he,ho⟩ := omegaHaarCylinder_split k (TreeN.succ (Word.depth u)) w hw
  rw [omegaHaarBlockCode_at_oldWord u A k w hw,ho]
  cases t with
  | nil => cases ht
  | cons c v =>
    have hd : Word.depth v = Word.depth u := congrArg (fun t : TreeN => match t with | [] => [] | _ :: t => t) ht
    by_cases hv : v = u
    · subst v
      rw [omegaHaarBlockValue_child]
      have h : w = appL (appL s [c]) u := by rw [appL_assoc]; exact he
      rw [h,omegaSelectedWordNode_appL,omegaShiftedHaarMode_selected]
      have hlen : Word.depth (appL s [c]) = TreeN.succ k := by
        rw [WordAlg.depth_appL,hs,TreeN.add_comm k (Word.depth [c])] <;> rfl
      rw [hlen,omegaSectorFirst_wordOmega_suffix s [] c] <;> rfl
    · have hnc : ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root u) (omegaSelectedWordNode TreeN.zero root w) := by
        intro h
        have h' : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root v) (omegaSelectedWordNode TreeN.zero root w) :=
          (omegaSelectedCone_iff_suffix TreeN.zero root v w).mpr ⟨appL s [c],by rw [appL_assoc]; exact he⟩
        exact hv (omegaHaarSameDepth_overlap root v u hd _ h' h)
      rw [omegaShiftedHaarMode_exterior b _ A _ hnc]
      change 𝟘 = (if v = u then A c.idx else 𝟘) * _
      rw [ite_eq_right hv,zero_mul]

end Rootless
end LocalStar
