import Rootless_Global.G426TrackedCylinderTrace

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaCylinderPair_square_zero_on_level (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) (h : omegaCylinderPair q n f f = 𝟘) :
    ∀ w, Word.depth w = n → f w = 𝟘 := by
  let g := omegaCylinderLevelRestrict q n f
  have he : omegaCylinderPair q n f f = omegaCylinderLevelPair q n g g :=
    omegaCylinderPair_eq_of_level q n _ _ _ _
      (fun w hw => (omegaCylinderLevelExtend_restrict_at q n f w hw).symm)
      (fun w hw => (omegaCylinderLevelExtend_restrict_at q n f w hw).symm)
  have hz := omegaCylinderLevelPair_definite q n hq g (he.symm.trans h)
  intro w hw
  exact congrArg (fun k : OmegaCylinderLevelData q n => k ⟨w,hw⟩) hz

theorem omegaFiniteCylinderPair_separates (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaFiniteCylinderCode q)
    (h : ∀ E : OmegaFiniteCylinderCode q, omegaFiniteCylinderPair C E = omegaFiniteCylinderPair D E) :
    OmegaFiniteCylinderEquiv C D := by
  let n := D.depth+C.depth
  let f := omegaFiniteCylinderAt C D.depth
  let g := omegaFiniteCylinderAt D C.depth
  have he : D.depth+C.depth = C.depth+D.depth := TreeN.add_comm _ _
  have hCC : omegaFiniteCylinderPair C C = omegaCylinderPair q n f f :=
    omegaFiniteCylinderPair_common hq C C D.depth D.depth rfl
  have hCD : omegaFiniteCylinderPair C D = omegaCylinderPair q n f g :=
    omegaFiniteCylinderPair_common hq C D D.depth C.depth he
  have hDD : omegaFiniteCylinderPair D D = omegaCylinderPair q n g g := by
    calc
      _ = omegaCylinderPair q (C.depth+D.depth) g g := omegaFiniteCylinderPair_common hq D D C.depth C.depth rfl
      _ = omegaCylinderPair q n g g := congrArg (fun j => omegaCylinderPair q j g g) he.symm
  have h1 : omegaCylinderPair q n f f = omegaCylinderPair q n f g :=
    hCC.symm.trans ((h C).trans ((omegaFiniteCylinderPair_comm D C).trans hCD))
  have h2 : omegaCylinderPair q n f g = omegaCylinderPair q n g g := hCD.symm.trans ((h D).trans hDD)
  have hz : omegaCylinderPair q n (fun w => f w + -g w) (fun w => f w + -g w) = 𝟘 := by
    rw [omegaCylinderPair_sub_self q n f g,h1,h2,add_neg_cancel,zero_add,neg_add_cancel]
  refine ⟨D.depth,C.depth,he,?_⟩
  intro w hw
  exact eq_of_add_neg_eq_zero (omegaCylinderPair_square_zero_on_level q n hq _ hz w hw)

theorem omegaFiniteCylinderEmbed_injective (q : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    Function.Injective (omegaFiniteCylinderEmbed q hq) := by
  intro C D
  induction C using Quot.inductionOn with
  | _ C =>
    induction D using Quot.inductionOn with
    | _ D =>
      intro h
      apply Quot.sound
      apply omegaFiniteCylinderPair_separates q hq C D
      intro E
      let c : OmegaFiniteCylinderQuotient q := Quot.mk _ C
      let d : OmegaFiniteCylinderQuotient q := Quot.mk _ D
      let e : OmegaFiniteCylinderQuotient q := Quot.mk _ E
      change omegaFiniteCylinderEmbed q hq c = omegaFiniteCylinderEmbed q hq d at h
      apply TreeR.ofQ_injective
      calc
        TreeR.ofQ (omegaFiniteCylinderPair C E) = cpair (omegaFiniteCylinderEmbed q hq c) (omegaFiniteCylinderEmbed q hq e) :=
          (omegaFiniteCylinderEmbed_pair q hq c e).symm
        _ = cpair (omegaFiniteCylinderEmbed q hq d) (omegaFiniteCylinderEmbed q hq e) := congrArg (fun x => cpair x (omegaFiniteCylinderEmbed q hq e)) h
        _ = TreeR.ofQ (omegaFiniteCylinderPair D E) := omegaFiniteCylinderEmbed_pair q hq d e

end Rootless
end LocalStar
