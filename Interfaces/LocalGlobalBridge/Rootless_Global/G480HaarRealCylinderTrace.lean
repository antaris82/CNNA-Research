import Rootless_Global.G479HaarRealLiftCylinderControl
import Rootless_Global.G448HarmonicLiftDirichlet

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaRealTraceCylinderCode {q : TreeN} (H : TreeN) (f : Word (Child q) → QStar) : OmegaFiniteCylinderCode q :=
  ⟨H,omegaCylinderLevelRestrict q H f⟩

def omegaRealTraceCylinderEmbed {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (H : TreeN)
    (f : Word (Child q) → QStar) : OmegaHaarCompletion q hq :=
  Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq (omegaRealTraceCylinderCode H f))

def OmegaRealCylinderTraceOf {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (x : OmegaHaarCompletion q hq) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ H, TreeN.PathLE N H → ∃ f : Word (Child q) → QStar,
    cdist2 x (omegaRealTraceCylinderEmbed hq H f) ≤ TreeR.ofQ (epsq k) ∧
    omegaRealCylinderPair q H (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -TreeR.ofQ (f w))
      (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -TreeR.ofQ (f w)) ≤ TreeR.ofQ (epsq k)

theorem omegaRealTraceCylinderEmbed_distance {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (H : TreeN)
    (f g : Word (Child q) → QStar) :
    cdist2 (omegaRealTraceCylinderEmbed hq H f) (omegaRealTraceCylinderEmbed hq H g) =
      omegaRealCylinderPair q H (fun w => TreeR.ofQ (f w) + -TreeR.ofQ (g w))
        (fun w => TreeR.ofQ (f w) + -TreeR.ofQ (g w)) := by
  let C := omegaRealTraceCylinderCode H f
  let D := omegaRealTraceCylinderCode H g
  unfold omegaRealTraceCylinderEmbed
  rw [Energy.cdist2_embed,omegaCylinderCodePot_sq_difference_at hq C D TreeN.zero TreeN.zero rfl]
  have he : (fun w => TreeR.ofQ (f w) + -TreeR.ofQ (g w)) = fun w => TreeR.ofQ (f w + -g w) := by
    funext w
    rw [TreeR.ofQ_add,TreeR.ofQ_neg]
  rw [he,omegaRealCylinderPair_ofQ]
  apply congrArg TreeR.ofQ
  apply omegaCylinderPair_eq_of_level
  all_goals
    intro w hw
    change omegaFiniteCylinderAt C TreeN.zero w + -omegaFiniteCylinderAt D TreeN.zero w = f w + -g w
    change omegaCylinderLevelExtend q H (omegaCylinderLevelRestrict q H f) w +
      -omegaCylinderLevelExtend q H (omegaCylinderLevelRestrict q H g) w = _
    rw [omegaCylinderLevelExtend_restrict_at q H f w hw,omegaCylinderLevelExtend_restrict_at q H g w hw]

theorem omegaRealCylinder_sub_triangle_eps {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (H k : TreeN)
    (f g h : Word (Child q) → TreeR QStar)
    (h₁ : omegaRealCylinderPair q H (fun w => f w + -g w) (fun w => f w + -g w) ≤ TreeR.ofQ (epsq (TreeN.succ k)))
    (h₂ : omegaRealCylinderPair q H (fun w => g w + -h w) (fun w => g w + -h w) ≤ TreeR.ofQ (epsq (TreeN.succ k))) :
    omegaRealCylinderPair q H (fun w => f w + -h w) (fun w => f w + -h w) ≤ TreeR.ofQ (epsq k) := by
  have he : (fun w => f w + -h w) = fun w => (f w + -g w) + (g w + -h w) := by
    funext w
    rw [← add_assoc,add_assoc (f w),neg_add_cancel,add_zero]
  rw [he]
  apply TreeR.le_trans (omegaRealCylinderPair_triangle q H hq _ _)
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₁)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₂)
  apply TreeR.le_trans hb
  have ht : omegaRealTwo = TreeR.ofQ (𝟙 + 𝟙 : QStar) := by rw [TreeR.ofQ_add,TreeR.ofQ_one] <;> rfl
  rw [ht,← TreeR.ofQ_mul,← TreeR.ofQ_add]
  exact TreeR.ofQ_le_ofQ (two_epsq_le k)

theorem omegaRealCylinder_sub_reverse {q : TreeN} (H : TreeN) (f g : Word (Child q) → TreeR QStar) :
    omegaRealCylinderPair q H (fun w => f w + -g w) (fun w => f w + -g w) =
    omegaRealCylinderPair q H (fun w => g w + -f w) (fun w => g w + -f w) := by
  have he : (fun w => f w + -g w) = fun w => -(g w + -f w) := by
    funext w
    rw [neg_add,neg_neg,add_comm]
  rw [he,omegaRealCylinderPair_neg_self]

theorem omegaRealCylinderTrace_unique {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (x y : OmegaHaarCompletion q hq)
    (hx : OmegaRealCylinderTraceOf hq root U x) (hy : OmegaRealCylinderTraceOf hq root U y) : x = y := by
  apply Energy.eq_of_cdist2_eq_zero
  apply Energy.cdist2_eq_zero_of_le
  intro k
  let l := TreeN.succ (TreeN.succ (TreeN.succ k))
  obtain ⟨N,hN⟩ := hx l
  obtain ⟨M,hM⟩ := hy l
  let H := TreeN.maxN N M
  obtain ⟨f,hf,hU⟩ := hN H (TreeN.le_maxN_left N M)
  obtain ⟨g,hg,hV⟩ := hM H (TreeN.le_maxN_right N M)
  have hab : cdist2 (omegaRealTraceCylinderEmbed hq H f) (omegaRealTraceCylinderEmbed hq H g) ≤
      TreeR.ofQ (epsq (TreeN.succ (TreeN.succ k))) := by
    rw [omegaRealTraceCylinderEmbed_distance]
    apply omegaRealCylinder_sub_triangle_eps hq H (TreeN.succ (TreeN.succ k)) (fun w => TreeR.ofQ (f w))
      (fun w => U (omegaSelectedWordNode TreeN.zero root w)) (fun w => TreeR.ofQ (g w))
    · rw [omegaRealCylinder_sub_reverse H (fun w => TreeR.ofQ (f w)) (fun w => U (omegaSelectedWordNode TreeN.zero root w))]
      exact hU
    · exact hV
  have hg' : cdist2 (omegaRealTraceCylinderEmbed hq H g) y ≤ TreeR.ofQ (epsq l) := by
    rw [Energy.cdist2_comm (omegaRealTraceCylinderEmbed hq H g) y]
    exact hg
  have hg'' : cdist2 (omegaRealTraceCylinderEmbed hq H g) y ≤ TreeR.ofQ (epsq (TreeN.succ k)) :=
    Energy.le_epsq_mono (Energy.le_epsq_mono hg' (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ (TreeN.succ k)))))
      (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ k)))
  have hf' : cdist2 x (omegaRealTraceCylinderEmbed hq H f) ≤ TreeR.ofQ (epsq (TreeN.succ (TreeN.succ k))) :=
    Energy.le_epsq_mono hf (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ (TreeN.succ k))))
  have h := Energy.cdist2_tri_eps (k := TreeN.succ k) hf' hab
  exact Energy.cdist2_tri_eps (k := k) h hg''

end Rootless
end LocalStar
