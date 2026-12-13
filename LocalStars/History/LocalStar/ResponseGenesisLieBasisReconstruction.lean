module

public import LocalStar.ResponseGenesisActualLieRotations

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open Zorn PolyId

section Formulas
variable {S : Type} [Add S] [Mul S] [Neg S]

def b22hBoostFormula (z h : S) (B : Cliff.Biv S) : Cliff.Biv S :=
  Cliff.addB
    (Cliff.addB
      (Cliff.smulB (-(B.b12 + B.b13)) ⟨-h, -h, z, -h, z, z⟩)
      (Cliff.smulB (-B.b12 + B.b14) ⟨-h, h, z, h, z, z⟩))
    (Cliff.smulB (-B.b13 + B.b14) ⟨h, -h, z, h, z, z⟩)

def b22hRotFormula (z r : S) (B : Cliff.Biv S) : Cliff.Biv S :=
  Cliff.addB
    (Cliff.addB
      (Cliff.smulB (B.b23 + B.b24 + B.b34) ⟨z, z, r, z, r, z⟩)
      (Cliff.smulB (-B.b23 + B.b24 + B.b34) ⟨z, z, -r, z, z, r⟩))
    (Cliff.smulB (-B.b23 + B.b24 + -B.b34) ⟨z, z, z, z, r, -r⟩)

end Formulas

def b22hSymH : PE := vv i6

theorem b22h_boost_cert :
    Cliff.checkB
      (b22hBoostFormula PE.zero b22hSymH Cliff.sB)
      ⟨(b22hSymH + b22hSymH) * Cliff.sB.b12,
       (b22hSymH + b22hSymH) * Cliff.sB.b13, PE.zero,
       (b22hSymH + b22hSymH) * Cliff.sB.b14, PE.zero, PE.zero⟩ = true := by
  decide +kernel

theorem b22h_rot_cert :
    Cliff.checkB
      (b22hRotFormula PE.zero b22hSymH Cliff.sB)
      ⟨PE.zero, PE.zero, (b22hSymH + b22hSymH) * Cliff.sB.b23,
       PE.zero, (b22hSymH + b22hSymH) * Cliff.sB.b24,
       (b22hSymH + b22hSymH) * Cliff.sB.b34⟩ = true := by
  decide +kernel

def b22hBoostSum (B : Cliff.Biv QStar) : Cliff.Biv QStar :=
  Cliff.addB
    (Cliff.addB
      (Cliff.smulB (-(B.b12 + B.b13)) b22Biv1)
      (Cliff.smulB (-B.b12 + B.b14) b22Biv2))
    (Cliff.smulB (-B.b13 + B.b14) b22Biv3)

def b22hRotSum (B : Cliff.Biv QStar) : Cliff.Biv QStar :=
  Cliff.addB
    (Cliff.addB
      (Cliff.smulB (B.b23 + B.b24 + B.b34) b22Rot12)
      (Cliff.smulB (-B.b23 + B.b24 + B.b34) b22Rot13))
    (Cliff.smulB (-B.b23 + B.b24 + -B.b34) b22Rot23)

theorem b22h_boost_scaled (B : Cliff.Biv QStar) :
    b22hBoostSum B =
      ⟨(hf + hf) * B.b12, (hf + hf) * B.b13, 𝟘,
       (hf + hf) * B.b14, 𝟘, 𝟘⟩ := by
  have h := Cliff.eqB_of_check (K := QStar)
    (lookup [B.b12, B.b13, B.b23, B.b14, B.b24, B.b34, hf])
    b22h_boost_cert
  change b22hBoostSum B =
    ⟨(hf + hf) * B.b12, (hf + hf) * B.b13, 𝟘,
     (hf + hf) * B.b14, 𝟘, 𝟘⟩ at h
  exact h

theorem b22h_rot_scaled (B : Cliff.Biv QStar) :
    b22hRotSum B =
      ⟨𝟘, 𝟘, (b22gRotFactor + b22gRotFactor) * B.b23,
       𝟘, (b22gRotFactor + b22gRotFactor) * B.b24,
       (b22gRotFactor + b22gRotFactor) * B.b34⟩ := by
  have h := Cliff.eqB_of_check (K := QStar)
    (lookup [B.b12, B.b13, B.b23, B.b14, B.b24, B.b34,
      b22gRotFactor]) b22h_rot_cert
  change b22hRotFormula (𝟘 : QStar) b22gRotFactor B =
    ⟨𝟘, 𝟘, (b22gRotFactor + b22gRotFactor) * B.b23,
     𝟘, (b22gRotFactor + b22gRotFactor) * B.b24,
     (b22gRotFactor + b22gRotFactor) * B.b34⟩ at h
  unfold b22hRotSum
  rw [b22g_rot12_coordinates, b22g_rot13_coordinates,
    b22g_rot23_coordinates]
  exact h

theorem b22h_twice_half : hf + hf = (𝟙 : QStar) := by
  calc
    hf + hf = (𝟙 + 𝟙) * hf := by rw [right_distrib, one_mul]
    _ = 𝟙 := two_hf

theorem b22h_twice_rot :
    b22gRotFactor + b22gRotFactor = b21LorentzD1 := by
  calc
    b22gRotFactor + b22gRotFactor =
        (((hf + hf) * hf) * b21LorentzD1) +
          (((hf + hf) * hf) * b21LorentzD1) := rfl
    _ = (hf * b21LorentzD1) + (hf * b21LorentzD1) := by
      rw [b22h_twice_half, one_mul]
    _ = (hf + hf) * b21LorentzD1 := (right_distrib _ _ _).symm
    _ = b21LorentzD1 := by rw [b22h_twice_half, one_mul]

theorem b22h_inv_rot_cancel (x : QStar) :
    inv b21LorentzD1 * ((b22gRotFactor + b22gRotFactor) * x) = x := by
  rw [b22h_twice_rot]
  exact inv_mul_mul_self (K := QStar) (b13y_diagonal_ne_zero q1)

theorem b22h_boost_reconstructed (B : Cliff.Biv QStar) :
    b22hBoostSum B = ⟨B.b12, B.b13, 𝟘, B.b14, 𝟘, 𝟘⟩ := by
  rw [b22h_boost_scaled, b22h_twice_half]
  simp only [one_mul]

theorem b22h_rot_reconstructed (B : Cliff.Biv QStar) :
    Cliff.smulB (inv b21LorentzD1) (b22hRotSum B) =
      ⟨𝟘, 𝟘, B.b23, 𝟘, B.b24, B.b34⟩ := by
  rw [b22h_rot_scaled]
  apply Cliff.biv_ext
  · change inv b21LorentzD1 * 𝟘 = 𝟘
    exact mul_zero _
  · change inv b21LorentzD1 * 𝟘 = 𝟘
    exact mul_zero _
  · change inv b21LorentzD1 *
      ((b22gRotFactor + b22gRotFactor) * B.b23) = B.b23
    exact b22h_inv_rot_cancel _
  · change inv b21LorentzD1 * 𝟘 = 𝟘
    exact mul_zero _
  · change inv b21LorentzD1 *
      ((b22gRotFactor + b22gRotFactor) * B.b24) = B.b24
    exact b22h_inv_rot_cancel _
  · change inv b21LorentzD1 *
      ((b22gRotFactor + b22gRotFactor) * B.b34) = B.b34
    exact b22h_inv_rot_cancel _

def b22hReconstruct (B : Cliff.Biv QStar) : Cliff.Biv QStar :=
  Cliff.addB (b22hBoostSum B)
    (Cliff.smulB (inv b21LorentzD1) (b22hRotSum B))

theorem b22h_reconstruct_all (B : Cliff.Biv QStar) :
    b22hReconstruct B = B := by
  unfold b22hReconstruct
  rw [b22h_boost_reconstructed, b22h_rot_reconstructed]
  apply Cliff.biv_ext
  · change B.b12 + 𝟘 = B.b12
    exact add_zero _
  · change B.b13 + 𝟘 = B.b13
    exact add_zero _
  · change 𝟘 + B.b23 = B.b23
    exact zero_add _
  · change B.b14 + 𝟘 = B.b14
    exact add_zero _
  · change 𝟘 + B.b24 = B.b24
    exact zero_add _
  · change 𝟘 + B.b34 = B.b34
    exact zero_add _

theorem b22h_skew_reconstruct (N : Cliff.LinV)
    (hN : Cliff.SkewV b21LorentzD1 b21LorentzD2
      b21LorentzD3 b21LorentzD4 N) :
    ∃ B : Cliff.Biv QStar, b21LorentzBivAction (b22hReconstruct B) = N := by
  rcases b21_lorentz_biv_bijective with ⟨_, _, surj⟩
  rcases surj N hN with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rw [b22h_reconstruct_all]
  exact hB

end PLie
end LocalStar
