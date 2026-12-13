import Rootless_Global.G415FiniteCylinderCoherence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaFiniteCylinderPairAt {q : TreeN} (C D : OmegaFiniteCylinderCode q) (k l : TreeN) : QStar :=
  omegaCylinderPair q (k+C.depth) (omegaFiniteCylinderAt C k) (omegaFiniteCylinderAt D l)

theorem omegaFiniteCylinderPairAt_refine {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaFiniteCylinderCode q) (k l t : TreeN) :
    omegaFiniteCylinderPairAt C D (t+k) (t+l) = omegaFiniteCylinderPairAt C D k l := by
  unfold omegaFiniteCylinderPairAt omegaFiniteCylinderAt
  rw [TreeN.add_assoc, omegaCylinderLiftMany_add, omegaCylinderLiftMany_add]
  exact omegaCylinderPair_liftMany q (k+C.depth) t hq _ _

theorem omegaFiniteCylinderPairAt_independent {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaFiniteCylinderCode q) (k l i j : TreeN)
    (h : k+C.depth = l+D.depth) (g : i+C.depth = j+D.depth) :
    omegaFiniteCylinderPairAt C D k l = omegaFiniteCylinderPairAt C D i j := by
  have he : i+l = k+j := by
    apply TreeN.add_right_cancel (k := D.depth)
    calc
      (i+l)+D.depth = i+(l+D.depth) := TreeN.add_assoc _ _ _
      _ = i+(k+C.depth) := congrArg (fun t => i+t) h.symm
      _ = (i+k)+C.depth := (TreeN.add_assoc _ _ _).symm
      _ = (k+i)+C.depth := congrArg (fun t => t+C.depth) (TreeN.add_comm i k)
      _ = k+(i+C.depth) := TreeN.add_assoc _ _ _
      _ = k+(j+D.depth) := congrArg (fun t => k+t) g
      _ = (k+j)+D.depth := (TreeN.add_assoc _ _ _).symm
  rw [← omegaFiniteCylinderPairAt_refine hq C D k l i, ← omegaFiniteCylinderPairAt_refine hq C D i j k,
    TreeN.add_comm i k, he]

def omegaFiniteCylinderPair {q : TreeN} (C D : OmegaFiniteCylinderCode q) : QStar :=
  omegaFiniteCylinderPairAt C D D.depth C.depth

theorem omegaFiniteCylinderPair_common {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaFiniteCylinderCode q) (k l : TreeN) (h : k+C.depth = l+D.depth) :
    omegaFiniteCylinderPair C D = omegaFiniteCylinderPairAt C D k l :=
  omegaFiniteCylinderPairAt_independent hq C D D.depth C.depth k l (TreeN.add_comm _ _) h

theorem omegaFiniteCylinderPair_comm {q : TreeN} (C D : OmegaFiniteCylinderCode q) :
    omegaFiniteCylinderPair C D = omegaFiniteCylinderPair D C := by
  unfold omegaFiniteCylinderPair omegaFiniteCylinderPairAt
  rw [TreeN.add_comm D.depth C.depth, omegaCylinderPair_comm]

theorem omegaFiniteCylinderPair_left_congr {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D E : OmegaFiniteCylinderCode q) (h : OmegaFiniteCylinderEquiv C D) :
    omegaFiniteCylinderPair C E = omegaFiniteCylinderPair D E := by
  obtain ⟨k,l,h⟩ := h
  have hr := omegaFiniteCylinderEqAt_refine C D k l E.depth h
  have hCE : (E.depth+k)+C.depth = (k+C.depth)+E.depth := by
    rw [TreeN.add_assoc, TreeN.add_comm E.depth (k+C.depth)]
  have hDE : (E.depth+l)+D.depth = (k+C.depth)+E.depth := hr.1.symm.trans hCE
  rw [omegaFiniteCylinderPair_common hq C E _ _ hCE, omegaFiniteCylinderPair_common hq D E _ _ hDE]
  unfold omegaFiniteCylinderPairAt
  rw [← hr.1]
  exact omegaCylinderPair_eq_of_level q _ _ _ _ _ hr.2 (fun _ _ => rfl)

theorem omegaFiniteCylinderPair_right_congr {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D E : OmegaFiniteCylinderCode q) (h : OmegaFiniteCylinderEquiv D E) :
    omegaFiniteCylinderPair C D = omegaFiniteCylinderPair C E := by
  rw [omegaFiniteCylinderPair_comm C D, omegaFiniteCylinderPair_comm C E]
  exact omegaFiniteCylinderPair_left_congr hq D E C h

def OmegaFiniteCylinderQuotient (q : TreeN) := Quot (@OmegaFiniteCylinderEquiv q)

def omegaFiniteCylinderQuotientPair (q : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    OmegaFiniteCylinderQuotient q → OmegaFiniteCylinderQuotient q → QStar :=
  Quot.lift (fun C => Quot.lift (omegaFiniteCylinderPair C)
    (fun D E h => omegaFiniteCylinderPair_right_congr hq C D E h)) (by
      intro C D h
      funext x
      induction x using Quot.inductionOn with
      | _ E => exact omegaFiniteCylinderPair_left_congr hq C D E h)

theorem omegaFiniteCylinderPair_self {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (C : OmegaFiniteCylinderCode q) :
    omegaFiniteCylinderPair C C = omegaCylinderLevelPair q C.depth C.data C.data := by
  rw [omegaFiniteCylinderPair_common hq C C TreeN.zero TreeN.zero rfl]
  rfl

theorem omegaFiniteCylinderQuotientPair_nonneg (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C : OmegaFiniteCylinderQuotient q) : 𝟘 ≤ omegaFiniteCylinderQuotientPair q hq C C := by
  induction C using Quot.inductionOn with
  | _ C =>
    change 𝟘 ≤ omegaFiniteCylinderPair C C
    rw [omegaFiniteCylinderPair_self hq]
    exact omegaCylinderLevelPair_nonneg q C.depth hq C.data

theorem omegaCylinderLiftMany_zero (q k : TreeN) :
    omegaCylinderLiftMany (q := q) k (fun _ => 𝟘) = fun _ => 𝟘 := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change omegaCylinderLiftOne (omegaCylinderLiftMany k (fun _ => 𝟘)) = _
    rw [ih]
    funext w
    cases w <;> rfl

theorem omegaFiniteCylinderAt_zero (q n k : TreeN) :
    omegaFiniteCylinderAt (OmegaFiniteCylinderCode.mk n (fun _ => (𝟘 : QStar)) : OmegaFiniteCylinderCode q) k = fun _ => 𝟘 := by
  unfold omegaFiniteCylinderAt
  have he : omegaCylinderLevelExtend q n (fun _ => 𝟘) = fun _ => 𝟘 := by
    funext w
    unfold omegaCylinderLevelExtend
    by_cases h : Word.depth w = n
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
  rw [he, omegaCylinderLiftMany_zero]

def omegaFiniteCylinderQuotientZero (q : TreeN) : OmegaFiniteCylinderQuotient q :=
  Quot.mk _ (OmegaFiniteCylinderCode.mk TreeN.zero (fun _ => 𝟘))

theorem omegaFiniteCylinderQuotientPair_definite (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C : OmegaFiniteCylinderQuotient q) (h : omegaFiniteCylinderQuotientPair q hq C C = 𝟘) :
    C = omegaFiniteCylinderQuotientZero q := by
  induction C using Quot.inductionOn with
  | _ C =>
    change omegaFiniteCylinderPair C C = 𝟘 at h
    rw [omegaFiniteCylinderPair_self hq] at h
    have hz := omegaCylinderLevelPair_definite q C.depth hq C.data h
    apply Quot.sound
    refine ⟨TreeN.zero,C.depth,?_,?_⟩
    · exact (TreeN.add_zero C.depth).symm
    · intro w hw
      cases C with
      | mk n f =>
        change f = (fun _ => 𝟘) at hz
        subst f
        change omegaFiniteCylinderAt (OmegaFiniteCylinderCode.mk n (fun _ => 𝟘) : OmegaFiniteCylinderCode q) TreeN.zero w =
          omegaFiniteCylinderAt (OmegaFiniteCylinderCode.mk TreeN.zero (fun _ => 𝟘) : OmegaFiniteCylinderCode q) n w
        rw [omegaFiniteCylinderAt_zero, omegaFiniteCylinderAt_zero]

end Rootless
end LocalStar
