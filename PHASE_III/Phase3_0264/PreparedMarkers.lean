import Phase3_0264.TagFiniteAgreement
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm CNNA.OmegaCellTreeN CNNA.ContactTreeN CNNA.TagTransport CNNA.TagSeparation
namespace CNNA.PreparedMarkers
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r173RotationOne
local notation "addH" => omegaHaarCompletion_add
local notation "o" => TreeN.zero

variable (p : N) (c : Site)

def prepared (a : TreeZ) : H p :=
    addH p (ContactSelection.witness p c (stride a)) (left p c (next (stride a)))

theorem right_read (a : TreeZ) : rtag p c (stride a) (prepared p c a)=U := by
    have h := ContactSelection.initial_tag p c (stride a)
    unfold rtag cell probe prepared at *
    dsimp only at h ⊢
    rw [omegaHaarCompletion_pair_add_left,lr,add_zero,
        omegaHaarCompletion_pair_add_left,lr,add_zero]
    exact h

theorem left_read (a : TreeZ) : ltag p c (stride a) (prepared p c a)=U := by
    unfold ltag cell probe prepared ContactSelection.witness
    dsimp only
    rw [add_zero,add_zero]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        rl,left_off p c (center_ne_next (stride a)),rl,left_self,zero_add,zero_add,zero_add,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        rl,left_off p c (center_ne_next2 (stride a)),rl,left_off p c (next_ne_next2 (stride a)),
        zero_add,zero_add,zero_add]
    rfl

private theorem next_inj {a j : TreeZ} (h : next (stride a)=next (stride j)) : a=j :=
    stride_injective (CRing.add_right_cancel h)

private theorem next_ne_next2_grid (a j : TreeZ) : next (stride a) ≠ next2 (stride j) := by
    intro h
    exact stride_ne_next a j (CRing.add_right_cancel h)

theorem right_off_grid (a j : TreeZ) (hj : j≠a) :
        rtag p c (stride j) (prepared p c a)=(𝟘,𝟘) := by
    have h₁ : next (stride a) ≠ next (stride j) := fun e => hj (next_inj e).symm
    unfold rtag cell probe prepared ContactSelection.witness
    change (B p _ (right p c (next (stride j))), B p _ (right p c (next2 (stride j)))) = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        right_off p c (stride_ne_next a j),lr,right_off p c h₁,lr,zero_add,zero_add,zero_add,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        right_off p c (stride_ne_next2 a j),lr,right_off p c (next_ne_next2_grid a j),lr,
        zero_add,zero_add,zero_add]

theorem left_off_grid (a j : TreeZ) (hj : j≠a) :
        ltag p c (stride j) (prepared p c a)=(𝟘,𝟘) := by
    have h₁ : next (stride a) ≠ next (stride j) := fun e => hj (next_inj e).symm
    unfold ltag cell probe prepared ContactSelection.witness
    dsimp only
    rw [add_zero,add_zero]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        rl,left_off p c (stride_ne_next a j),rl,left_off p c h₁,zero_add,zero_add,zero_add,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        rl,left_off p c (stride_ne_next2 a j),rl,left_off p c (next_ne_next2_grid a j),
        zero_add,zero_add,zero_add]

private theorem zero_norm : D ((𝟘,𝟘) : C)=𝟘 := by
    unfold r173RotationNorm
    rw [zero_mul,zero_add]

theorem right_support (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (a j : TreeZ)
        (n : TreeN) (hw : TrailR w j n) :
        D (rtag p c (stride j) (run p c w L (prepared p c a) n)) =
        (if j=a+TreeZ.ofN n then 𝟙 else 𝟘) := by
    by_cases hj : j=a+TreeZ.ofN n
    · rw [ite_eq_left hj]
      rw [hj] at hw ⊢
      rw [right_marker p c w L hL _ a n hw,right_read]
      exact r173Rotation_one_unit
    · rw [ite_eq_right hj]
      apply right_localized p c w L hL _ a j n hw _ hj
      intro i hi
      rw [right_off_grid p c a i hi,zero_norm]

theorem left_support (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (a j : TreeZ)
        (n : TreeN) (hw : TrailL w j n) :
        D (ltag p c (stride j) (run p c w L (prepared p c a) n)) =
        (if j=a+ -(TreeZ.ofN n) then 𝟙 else 𝟘) := by
    by_cases hj : j=a+ -(TreeZ.ofN n)
    · rw [ite_eq_left hj]
      rw [hj] at hw ⊢
      rw [left_marker p c w L hL _ a n hw,left_read]
      exact r173Rotation_one_unit
    · rw [ite_eq_right hj]
      apply left_localized p c w L hL _ a j n hw _ hj
      intro i hi
      rw [left_off_grid p c a i hi,zero_norm]

end CNNA.PreparedMarkers
