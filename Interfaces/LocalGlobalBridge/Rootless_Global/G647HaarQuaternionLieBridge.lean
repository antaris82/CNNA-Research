import Rootless_Global.G646HaarBivectorLieGeneration

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r175QuatPlus {K : Type} [Add K] [Neg K] (z : K) (B : Cliff.Biv K) : Quat.H4 K :=
  ⟨z,B.b12+B.b34,B.b13+ -B.b24,B.b14+B.b23⟩

def r175QuatMinus {K : Type} [Add K] [Neg K] (z : K) (B : Cliff.Biv K) : Quat.H4 K :=
  ⟨z,B.b12+ -B.b34,B.b13+B.b24,B.b14+ -B.b23⟩

theorem r175QuatPlus_bracket_cert : Quat.checkH
    (Quat.hbr (-PE.one) (r175QuatPlus PE.zero Cliff.sB) (r175QuatPlus PE.zero Cliff.sC6))
    (Quat.addH (r175QuatPlus PE.zero (Cliff.bbrG PE.one PE.one PE.one PE.one Cliff.sB Cliff.sC6))
      (r175QuatPlus PE.zero (Cliff.bbrG PE.one PE.one PE.one PE.one Cliff.sB Cliff.sC6)))=true := by decide +kernel

theorem r175QuatPlus_bracket (B C : r175Biv) :
    Quat.hbr (-𝟙) (r175QuatPlus 𝟘 B) (r175QuatPlus 𝟘 C) =
      Quat.addH (r175QuatPlus 𝟘 (r175Bracket B C)) (r175QuatPlus 𝟘 (r175Bracket B C)) :=
  Quat.eqH_of_check (lookup (Cliff.bToL B ++ Cliff.bToL C)) r175QuatPlus_bracket_cert

theorem r175QuatMinus_bracket_cert : Quat.checkH
    (Quat.hbr PE.one (r175QuatMinus PE.zero Cliff.sB) (r175QuatMinus PE.zero Cliff.sC6))
    (Quat.addH (r175QuatMinus PE.zero (Cliff.bbrG PE.one PE.one PE.one PE.one Cliff.sB Cliff.sC6))
      (r175QuatMinus PE.zero (Cliff.bbrG PE.one PE.one PE.one PE.one Cliff.sB Cliff.sC6)))=true := by decide +kernel

theorem r175QuatMinus_bracket (B C : r175Biv) :
    Quat.hbr 𝟙 (r175QuatMinus 𝟘 B) (r175QuatMinus 𝟘 C) =
      Quat.addH (r175QuatMinus 𝟘 (r175Bracket B C)) (r175QuatMinus 𝟘 (r175Bracket B C)) :=
  Quat.eqH_of_check (lookup (Cliff.bToL B ++ Cliff.bToL C)) r175QuatMinus_bracket_cert

theorem r175QuaternionAction_cert : Quat.checkH
    (Quat.addH (r175ToHamilton (Cliff.actG PE.one PE.one PE.one PE.one Cliff.sB Cliff.sYv))
      (r175ToHamilton (Cliff.actG PE.one PE.one PE.one PE.one Cliff.sB Cliff.sYv)))
    (Quat.negH (Quat.addH (Quat.hmulS PE.one (r175QuatPlus PE.zero Cliff.sB) (r175ToHamilton Cliff.sYv))
      (Quat.hmulS PE.one (r175ToHamilton Cliff.sYv) (r175QuatMinus PE.zero Cliff.sB))))=true := by decide +kernel

theorem r175QuaternionAction (B : r175Biv) (x : R175Coordinates) :
    Quat.addH (r175ToHamilton (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B x)) (r175ToHamilton (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B x)) =
      Quat.negH (Quat.addH (Quat.hmulS 𝟙 (r175QuatPlus 𝟘 B) (r175ToHamilton x))
        (Quat.hmulS 𝟙 (r175ToHamilton x) (r175QuatMinus 𝟘 B))) := by
  have h := Quat.eqH_of_check (lookup (Cliff.bToL B ++ ([𝟘,𝟘,𝟘,𝟘,𝟘,𝟘] ++ Cliff.vToL x))) r175QuaternionAction_cert
  exact h

theorem r175QuaternionAction_global (p : OmegaNode TreeN.zero) (F : R175Frame p) (B : r175Biv) (U : R174Vector p) :
    let x := r175Coords p F U
    let y := r175Coords p F (r175BivAction p F B U)
    Quat.addH (r175ToHamilton y) (r175ToHamilton y) =
      Quat.negH (Quat.addH (Quat.hmulS 𝟙 (r175QuatPlus 𝟘 B) (r175ToHamilton x))
        (Quat.hmulS 𝟙 (r175ToHamilton x) (r175QuatMinus 𝟘 B))) := by
  dsimp only
  unfold r175BivAction
  rw [r175Coords_embed]
  exact r175QuaternionAction B (r175Coords p F U)

theorem r175Centralizer_cert : Cliff.checkB
    (Cliff.bbrG PE.one PE.one PE.one PE.one (Cliff.addB r175PEE12 r175PEE34) Cliff.sB)
    ⟨PE.zero,vv i3+vv i2,(-vv i1)+vv i4,(-vv i1)+vv i4,-(vv i3+vv i2),PE.zero⟩=true := by decide +kernel

theorem r175Centralizer_formula (B : r175Biv) : r175Bracket (Cliff.addB r175E12 r175E34) B =
    ⟨𝟘,B.b14+B.b23,(-B.b13)+B.b24,(-B.b13)+B.b24,-(B.b14+B.b23),𝟘⟩ :=
  Cliff.eqB_of_check (lookup (Cliff.bToL B)) r175Centralizer_cert

theorem r175Centralizer_iff (B : r175Biv) : r175Bracket (Cliff.addB r175E12 r175E34) B=Cliff.zeroB 𝟘 ↔ r175U2Member B := by
  rw [r175Centralizer_formula]
  constructor
  · intro h
    have h1 := congrArg Cliff.Biv.b13 h
    have h2 := congrArg Cliff.Biv.b23 h
    change B.b14+B.b23=𝟘 at h1
    change (-B.b13)+B.b24=𝟘 at h2
    rw [add_comm] at h2
    exact ⟨(CRing.eq_of_add_neg_eq_zero h2).symm,(CRing.neg_eq_of_add_eq_zero h1).symm⟩
  · intro h
    apply Cliff.biv_ext
    · rfl
    · change B.b14+B.b23=𝟘
      rw [h.2,add_neg_cancel]
    · change (-B.b13)+B.b24=𝟘
      rw [h.1,neg_add_cancel]
    · change (-B.b13)+B.b24=𝟘
      rw [h.1,neg_add_cancel]
    · change -(B.b14+B.b23)=𝟘
      rw [h.2,add_neg_cancel,neg_zero]
    · rfl

end Rootless
end LocalStar
