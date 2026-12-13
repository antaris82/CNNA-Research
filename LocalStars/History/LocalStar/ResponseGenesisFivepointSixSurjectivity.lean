module

public import LocalStar.ResponseGenesisFivepointSixAction

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

section Formal
variable {S : Type} [Add S] [Mul S] [Neg S]

def b22oFormalDecode (k : S) (B : Cliff.Biv S) : Cliff.Biv S :=
  let D := b22iRawDecode B
  ⟨D.b12, D.b13, D.b23, k * D.b14, k * D.b24, k * D.b34⟩

def b22oFormalSix (z h r k : S) (B : Cliff.Biv S) : Cliff.Biv S :=
  b22iSixFormula z h r (b22oFormalDecode k B)

def b22oFormalReconstruct (z h r k : S) (B : Cliff.Biv S) : Cliff.Biv S :=
  Cliff.addB (b22hBoostFormula z h B)
    (Cliff.smulB k (b22hRotFormula z r B))

end Formal

def b22oSymHalf : PE := vv i6
def b22oSymRot : PE := vv i7
def b22oSymInv : PE := vv i8

theorem b22o_right_inverse_cert :
    Cliff.checkB
      (b22oFormalSix PE.zero b22oSymHalf b22oSymRot b22oSymInv Cliff.sB)
      (b22oFormalReconstruct PE.zero b22oSymHalf b22oSymRot b22oSymInv Cliff.sB) = true := by
  decide +kernel

theorem b22o_six_reconstruct (B : Cliff.Biv QStar) :
    b22iSixSum (b22iDecode B) = b22hReconstruct B := by
  have h := Cliff.eqB_of_check (K := QStar)
    (lookup [B.b12, B.b13, B.b23, B.b14, B.b24, B.b34,
      hf, b22gRotFactor, inv b21LorentzD1])
    b22o_right_inverse_cert
  change
    b22oFormalSix (𝟘 : QStar) hf b22gRotFactor (inv b21LorentzD1) B =
      b22oFormalReconstruct (𝟘 : QStar) hf b22gRotFactor
        (inv b21LorentzD1) B at h
  have hL : b22iSixSum (b22iDecode B) =
      b22oFormalSix (𝟘 : QStar) hf b22gRotFactor (inv b21LorentzD1) B := by
    rw [b22i_six_formula]
    rfl
  have hR : b22oFormalReconstruct (𝟘 : QStar) hf b22gRotFactor
      (inv b21LorentzD1) B = b22hReconstruct B := by
    unfold b22oFormalReconstruct b22hReconstruct
    unfold b22hBoostSum b22hRotSum
    rw [b22g_rot12_coordinates, b22g_rot13_coordinates,
      b22g_rot23_coordinates]
    rfl
  exact hL.trans (h.trans hR)

theorem b22o_six_right_inverse (B : Cliff.Biv QStar) :
    b22iSixSum (b22iDecode B) = B := by
  rw [b22o_six_reconstruct]
  exact b22h_reconstruct_all B

theorem b22o_six_bijective :
    (∀ c d : Cliff.Biv QStar, b22iSixSum c = b22iSixSum d → c = d) ∧
    (∀ B : Cliff.Biv QStar, ∃ c : Cliff.Biv QStar, b22iSixSum c = B) := by
  constructor
  · exact b22i_six_coeff_unique
  · intro B
    exact ⟨b22iDecode B, b22o_six_right_inverse B⟩

theorem b22o_skew_frame_surjective (N : Cliff.LinV)
    (hN : Cliff.SkewV b21LorentzD1 b21LorentzD2
      b21LorentzD3 b21LorentzD4 N) :
    ∃ X : Op four,
      LieGen b22mMixedFam X ∧
        (∀ v : Cliff.V4 QStar, b22jFrameAct X v = N.fn v) := by
  rcases b21_lorentz_biv_bijective with ⟨_, _, surj⟩
  rcases surj N hN with ⟨B, hB⟩
  refine ⟨b22mActualSixSum (b22iDecode B),
    b22m_actual_six_mem (b22iDecode B), ?_⟩
  intro v
  rw [b22n_actual_six_action, b22o_six_right_inverse]
  have hV := congrArg (fun M : Cliff.LinV => M.fn v) hB
  exact hV

end PLie
end LocalStar
