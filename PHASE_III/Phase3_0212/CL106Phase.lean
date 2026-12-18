import Phase3_0200.FoilNativeFlow
-- CL-106 (claim 7664d8ce0410446488033018bc2bb342): accepted candidate file candidates/CL-106/7664d8ce0410446488033018bc2bb342/CL106Phase.lean, body verbatim; integrated as native module Phase3_0212.CL106Phase.

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "F" => TreeR QStar
local notation "Z" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "J" => r173RotationInv
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion

def c106Cross (z w : Z) : Z := M z (J w)

theorem c106_cross_norm (z w : Z) : D (c106Cross z w) = D z*D w := by
    unfold c106Cross
    rw [r173Rotation_norm_mul]
    change D z*(w.1*w.1+(-w.2)*(-w.2)) = _
    rw [neg_mul_neg]
    rfl

theorem c106_conj_mul (z w : Z) : J (M z w) = M (J z) (J w) := by
    apply Prod.ext
    · change z.1*w.1 + -(z.2*w.2) = z.1*w.1 + -((-z.2)*(-w.2))
      rw [neg_mul_neg]
    · change -(z.2*w.1+z.1*w.2) = (-z.2)*w.1+z.1*(-w.2)
      rw [neg_add, neg_mul, mul_neg]

theorem c106_mul_conj (z : Z) : M z (J z) = (D z,𝟘) := by
    apply Prod.ext
    · change z.1*z.1 + -(z.2*(-z.2)) = z.1*z.1+z.2*z.2
      rw [mul_neg, neg_neg]
    · change z.2*z.1+z.1*(-z.2) = 𝟘
      rw [mul_comm z.2 z.1, mul_neg, add_neg_cancel]

theorem c106_mul_four (a b c d : Z) : M (M a b) (M c d) = M (M a c) (M b d) := by
    rw [r173Rotation_mul_assoc, r173Rotation_mul_assoc, ← r173Rotation_mul_assoc b,
        r173Rotation_mul_comm b c, r173Rotation_mul_assoc c]

theorem c106_cross_common_unit (q z w : Z) (hq : r173RotationUnit q) :
    c106Cross (M q z) (M q w) = c106Cross z w := by
    unfold c106Cross
    rw [c106_conj_mul, c106_mul_four, r173Rotation_mul_inv q hq,
        r173Rotation_mul_comm r173RotationOne, r173Rotation_mul_one]

def c106ActualRead (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) (z : Z) : Z :=
    ffFoilAdjacentRead p b c
      (omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) n
         (ffFoilAdjacentChart p b c z.1 z.2))

theorem c106_actual_read (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) (z : Z) :
    c106ActualRead p b c n z = M (r240Powers (ffFoilAdjacentCoord b) n) z := by
    exact ff_foil_adjacent_actual_read p b c n z.1 z.2

theorem c106_power_unit (q : Z) (hq : r173RotationUnit q) (n : TreeN) :
    r173RotationUnit (r240Powers q n) := by
    induction n with
    | nil => exact r173Rotation_one_unit
    | cons u n ih =>
        cases u
        exact r173Rotation_mul_unit q (r240Powers q n) hq ih

theorem c106_actual_common (p : N) (b : TreeN) (c e : Child (r248Arity b)) (n : TreeN) (z w : Z) :
    c106Cross (c106ActualRead p b c n z) (c106ActualRead p b e n w) = c106Cross z w := by
    rw [c106_actual_read, c106_actual_read]
    apply c106_cross_common_unit
    apply c106_power_unit
    exact r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b c)

theorem c106_actual_common_real (p : N) (b : TreeN) (c e : Child (r248Arity b)) (n : TreeN) (z w : Z) :
    (c106Cross (c106ActualRead p b c n z) (c106ActualRead p b e n w)).1 = z.1*w.1+z.2*w.2 := by
    rw [c106_actual_common]
    change z.1*w.1 + -(z.2*(-w.2)) = _
    rw [mul_neg, neg_neg]

theorem c106_actual_common_imag (p : N) (b : TreeN) (c e : Child (r248Arity b)) (n : TreeN) (z w : Z) :
    (c106Cross (c106ActualRead p b c n z) (c106ActualRead p b e n w)).2 = z.2*w.1+ -(z.1*w.2) := by
    rw [c106_actual_common]
    change z.2*w.1 + z.1*(-w.2) = _
    rw [mul_neg]

theorem c106_scalar_norm (a : F) : D ((a,𝟘) : Z) = a*a := by
    change a*a+𝟘*𝟘 = _
    rw [zero_mul, add_zero]

theorem c106_scalar_mul (a b : F) : M (a,𝟘) (b,𝟘) = (a*b,𝟘) := by
    apply Prod.ext
    · change a*b + -(𝟘*𝟘) = a*b
      rw [zero_mul, neg_zero, add_zero]
    · change 𝟘*b+a*𝟘 = 𝟘
      rw [zero_mul, mul_zero, add_zero]

theorem c106_quotient_with_inverse {ι : Type} (z w : ι → Z) (i : ι) (d : F)
    (hi : d*D (z i) = 𝟙) (hn : D (w i) = D (z i))
    (hrow : ∀ j, c106Cross (z j) (z i) = c106Cross (w j) (w i)) :
    let q := M (d,𝟘) (c106Cross (w i) (z i))
    r173RotationUnit q ∧ ∀ j, M q (z j) = w j := by
    dsimp only
    constructor
    · unfold r173RotationUnit
      rw [r173Rotation_norm_mul, c106_scalar_norm, c106_cross_norm, hn,
          ← mul_mul_mul_comm, hi, mul_one]
    · intro j
      have hh := hrow j
      unfold c106Cross at hh ⊢
      rw [r173Rotation_mul_assoc, r173Rotation_mul_assoc (w i), r173Rotation_mul_comm (J (z i)),
          hh, ← r173Rotation_mul_assoc (w i), r173Rotation_mul_comm (w i) (w j),
          r173Rotation_mul_assoc (w j), c106_mul_conj, r173Rotation_mul_comm (w j),
          ← r173Rotation_mul_assoc, c106_scalar_mul, hn, hi]
      change M r173RotationOne (w j) = w j
      rw [r173Rotation_mul_comm r173RotationOne, r173Rotation_mul_one]

theorem c106_quotient_apart {ι : Type} (z w : ι → Z) (i : ι) (h : TreeR.ApartW (D (z i)))
    (hn : D (w i) = D (z i))
    (hrow : ∀ j, c106Cross (z j) (z i) = c106Cross (w j) (w i)) :
    ∃ q, r173RotationUnit q ∧ ∀ j, M q (z j) = w j := by
    let d := TreeR.rinv (D (z i)) h
    have hi : d * D (z i) = 𝟙 := by
        rw [mul_comm]
        exact TreeR.mul_rinv (D (z i)) h
    exact ⟨_, c106_quotient_with_inverse z w i d hi hn hrow⟩

theorem c106_quotient_positive_witness {ι : Type} (z w : ι → Z)
    (hbudget : ∃ i, 𝟘 < D (z i))
    (hdiag : ∀ i, D (w i) = D (z i))
    (hcross : ∀ i j, c106Cross (z j) (z i) = c106Cross (w j) (w i)) :
    ∃ q, r173RotationUnit q ∧ ∀ j, M q (z j) = w j := by
    obtain ⟨i,hi⟩ := hbudget
    obtain ⟨h⟩ := TreeR.nonempty_apartW_of_apart (Or.inr hi)
    exact c106_quotient_apart z w i h (hdiag i) (hcross i)

end LocalStar.Rootless
