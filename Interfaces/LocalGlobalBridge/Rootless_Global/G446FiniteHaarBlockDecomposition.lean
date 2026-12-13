import Rootless_Global.G445HaarFamilySpectralExtension
import Rootless_Global.G334FiniteSectorParameterForm

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def omegaHaarCodeAmplitude (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) : TreeN → QStar :=
  omegaFiniteSectorAmplitudeExtend b (fun c => p.fn (c::u))

theorem omegaHaarCodeAmplitude_at (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) (c : Child (TreeN.succ (TreeN.succ b))) :
    omegaHaarCodeAmplitude b p u c.idx = p.fn (c::u) := by
  exact congrFun (omegaFiniteSectorAmplitudeTable_extend b (fun c => p.fn (c::u))) c

theorem omegaHaarCodeAmplitude_balanced (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (h : OmegaHaarFiniteBalanced p) (u : Word (Child (TreeN.succ (TreeN.succ b)))) :
    FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => omegaHaarCodeAmplitude b p u c.idx) = 𝟘 := by
  let q := TreeN.succ (TreeN.succ b)
  have hg := congrFun (omegaCylinderLevelMean_restrict q (Word.depth u) p.fn) ⟨u,rfl⟩
  have he := hg.symm.trans (congrFun (h (Word.depth u)) ⟨u,rfl⟩)
  change omegaCylinderMean q p.fn u = 𝟘 at he
  unfold omegaCylinderMean at he
  have hqn : (natCast q : QStar) ≠ 𝟘 := ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ _))
  have hh := congrArg (fun t : QStar => natCast q * t) he
  rw [← mul_assoc, LocalStar.mul_inv_self hqn, one_mul, mul_zero] at hh
  exact (FinSum.sumC_congr (fun c => omegaHaarCodeAmplitude_at b p u c)).trans hh

def omegaHaarCoefficientList (q : TreeN) (p : FinPot q) : List (Word (Child q)) := (Tfull q p.dep).verts

theorem omegaHaarCoefficientList_nodup (q : TreeN) (p : FinPot q) : NodupL (omegaHaarCoefficientList q p) :=
  (Tfull q p.dep).nodup

theorem omegaHaarBlockValue_sum_nil (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b))) :
    sumL (omegaHaarCoefficientList _ p) (fun u => omegaHaarBlockValue u (omegaHaarCodeAmplitude b p u) []) = 𝟘 := by
  exact sumL_eq_zero (fun _ _ => rfl)

theorem omegaHaarBlockValue_sum_cons (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (c : Child (TreeN.succ (TreeN.succ b))) (v : Word (Child (TreeN.succ (TreeN.succ b)))) :
    sumL (omegaHaarCoefficientList _ p) (fun u => omegaHaarBlockValue u (omegaHaarCodeAmplitude b p u) (c::v)) = p.fn (c::v) := by
  let L := omegaHaarCoefficientList _ p
  have he : sumL L (fun u => omegaHaarBlockValue u (omegaHaarCodeAmplitude b p u) (c::v)) =
      sumL L (fun u => pt v u * p.fn (c::u)) := by
    apply sumL_congr
    intro u _
    change (if v = u then omegaHaarCodeAmplitude b p u c.idx else 𝟘) = pt v u * p.fn (c::u)
    by_cases h : v = u
    · subst u
      rw [ite_eq_left rfl, pt_self, one_mul, omegaHaarCodeAmplitude_at]
    · rw [ite_eq_right h, pt_ne (fun e => h e.symm), zero_mul]
  rw [he]
  by_cases hm : TreeN.PathLE (Word.depth v) p.dep
  · exact sumL_pt_mem (omegaHaarCoefficientList_nodup _ p) ((Tfull_mem p.dep v).mpr hm) _
  · have hn : ¬ InL v L := fun hv => hm ((Tfull_mem p.dep v).mp hv)
    rw [sumL_pt_not_mem (omegaHaarCoefficientList_nodup _ p) hn]
    cases TreeN.le_or_lt (Word.depth v) p.dep with
    | inl h => exact (hm h).elim
    | inr h =>
      apply Eq.symm
      apply p.vanishFrom
      change TreeN.PathLE (TreeN.succ p.dep) (TreeN.succ (Word.depth v))
      exact succ_le_succ' (TreeN.le_of_lt h)

def omegaHaarBlockPotSum {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (A : Word (Child q) → TreeN → QStar) : List (Word (Child q)) → FinPot q
  | [] => FinPot.zero
  | u::L => (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))).add (omegaHaarBlockPotSum hq A L)

theorem omegaHaarBlockPotSum_values {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (A : Word (Child q) → TreeN → QStar) (L : List (Word (Child q)))
    (h : ∀ u, InL u L → FinSum.sumC q (fun c => A u c.idx) = 𝟘) (w : Word (Child q)) :
    (omegaHaarBlockPotSum hq A L).fn w = sumL L (fun u => omegaHaarBlockValue u (A u) w) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    change (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))).fn w + (omegaHaarBlockPotSum hq A L).fn w = _
    rw [omegaHaarBlockCodePot_values hq u (A u) (h u (Or.inl rfl)), ih (fun v hv => h v (Or.inr hv))]
    rfl

theorem omegaHaarConstantCodePot_nil (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar) :
    (omegaCylinderCodePot hq (omegaHaarConstantCode q a)).fn [] = a := by
  change omegaCylinderLevelExtend q TreeN.zero (fun _ => a) [] = a
  exact omegaCylinderLevelExtend_restrict_at q TreeN.zero (fun _ => a) [] rfl

theorem omegaHaarConstantCodePot_cons (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar)
    (c : Child q) (v : Word (Child q)) :
    (omegaCylinderCodePot hq (omegaHaarConstantCode q a)).fn (c::v) = 𝟘 := by
  change omegaCylinderLevelExtend q TreeN.zero (fun _ => a) (c::v) = 𝟘
  unfold omegaCylinderLevelExtend
  apply dite_eq_right
  intro e
  change TreeN.succ (Word.depth v) = TreeN.zero at e
  cases e

theorem omegaBalancedPot_block_decomposition (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b))) (h : OmegaHaarFiniteBalanced p) :
    FinPot.Eqv ((omegaCylinderCodePot hq (omegaHaarConstantCode _ (p.fn []))).add
      (omegaHaarBlockPotSum hq (omegaHaarCodeAmplitude b p) (omegaHaarCoefficientList _ p))) p := by
  intro w
  change (omegaCylinderCodePot hq (omegaHaarConstantCode _ (p.fn []))).fn w +
    (omegaHaarBlockPotSum hq (omegaHaarCodeAmplitude b p) (omegaHaarCoefficientList _ p)).fn w = p.fn w
  rw [omegaHaarBlockPotSum_values hq _ _ (fun u _ => omegaHaarCodeAmplitude_balanced b p h u)]
  cases w with
  | nil => rw [omegaHaarConstantCodePot_nil, omegaHaarBlockValue_sum_nil, add_zero]
  | cons c v => rw [omegaHaarConstantCodePot_cons, omegaHaarBlockValue_sum_cons, zero_add]

end Rootless
end LocalStar
