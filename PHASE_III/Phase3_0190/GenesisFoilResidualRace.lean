import Phase3_0189.GenesisDRPExclusiveRecord
import Phase3_0172.GenesisBilateralBuffer

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero

private theorem foil_two_ne_zero : ((𝟙 : F)+𝟙) ≠ 𝟘 := by
  intro h
  have ht := TreeR.add_lt_add_right (𝟙 : F) (TreeR.zero_lt_one (K := QStar))
  rw [zero_add,h] at ht
  exact TreeR.not_lt_of_le (TreeR.le_of_lt TreeR.zero_lt_one) ht

theorem ff_foil_affine_antipodal_dark (r v : F) (hp : r+v = 𝟘) (hm : r + -v = 𝟘) :
    r = 𝟘 ∧ v = 𝟘 := by
  have hh : r+r = 𝟘 := by
    calc
      r+r = (r+v)+(r + -v) := by rw [add_add_add_comm,add_neg_cancel,add_zero]
      _ = 𝟘 := by rw [hp,hm,add_zero]
  have hz : ((𝟙 : F)+𝟙)*r = 𝟘 := by rw [right_distrib,one_mul,hh]
  have hr : r = 𝟘 := by
    apply TreeR.eq_of_not_not_eq
    intro hn
    exact TreeR.mul_ne_zero' foil_two_ne_zero hn hz
  rw [hr,zero_add] at hp
  exact ⟨hr,hp⟩

theorem ff_foil_affine_native_dark (p : N) (r v : H p)
    (hp : A p r v = Z p) (hm : A p r (S p (-𝟙) v) = Z p) : r = Z p ∧ v = Z p := by
  have hh (z : H p) : B p z r = 𝟘 ∧ B p z v = 𝟘 := by
    have h₁ := congrArg (B p z) hp
    have h₂ := congrArg (B p z) hm
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_zero_right] at h₁
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,
      omegaHaarCompletion_pair_zero_right] at h₂
    exact ff_foil_affine_antipodal_dark _ _ h₁ h₂
  constructor
  · apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_zero_right]
    exact (hh z).1
  · apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_zero_right]
    exact (hh z).2

theorem ff_foil_residual_dark_offset (p : N) (T : H p → H p) (L : OmegaHaarAnchorIndex)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ r x, T (S p r x) = S p r (T x)) (r v : H p)
    (hp : P p L (T (A p r v)) = Z p)
    (hm : P p L (T (A p r (S p (-𝟙) v))) = Z p) :
    P p L (T r) = Z p ∧ P p L (T v) = Z p := by
  rw [ha,omegaHaarCompletion_reminimize_add] at hp
  rw [ha,hs,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale] at hm
  exact ff_foil_affine_native_dark p _ _ hp hm

theorem ff_foil_residual_calibrated_sum_both (p : N) (T : H p → H p) (L R : OmegaHaarAnchorIndex)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ a x, T (S p a x) = S p a (T x)) (r u v : H p)
    (hu : P p L (T (A p r u)) ≠ Z p ∧ P p R (T (A p r u)) = Z p)
    (hv : P p L (T (A p r v)) = Z p ∧ P p R (T (A p r v)) ≠ Z p)
    (hun : P p R (T (A p r (S p (-𝟙) u))) = Z p)
    (hvn : P p L (T (A p r (S p (-𝟙) v))) = Z p) :
    ¬ FFDRPExactlyOne (P p L (T (A p r (A p u v))) ≠ Z p)
      (P p R (T (A p r (A p u v))) ≠ Z p) := by
  obtain ⟨hl,hlv⟩ := ff_foil_residual_dark_offset p T L ha hs r v hv.1 hvn
  obtain ⟨hr,hru⟩ := ff_foil_residual_dark_offset p T R ha hs r u hu.2 hun
  have hlu := hu.1
  have hrv := hv.2
  rw [ha,omegaHaarCompletion_reminimize_add,hl,omegaHaarCompletion_zero_add] at hlu
  rw [ha,omegaHaarCompletion_reminimize_add,hr,omegaHaarCompletion_zero_add] at hrv
  have h := ff_drp_linear_records_both p T L R ha u v ⟨hlu,hru⟩ ⟨hlv,hrv⟩
  have hlmix : P p L (T (A p r (A p u v))) = P p L (T (A p u v)) := by
    rw [ha r (A p u v),omegaHaarCompletion_reminimize_add,hl,omegaHaarCompletion_zero_add]
  have hrmix : P p R (T (A p r (A p u v))) = P p R (T (A p u v)) := by
    rw [ha r (A p u v),omegaHaarCompletion_reminimize_add,hr,omegaHaarCompletion_zero_add]
  rw [hlmix,hrmix]
  exact h.2.2

theorem ff_foil_nonzero_scaled_vector (p : N) (a : F) (x : H p) (ha : a ≠ 𝟘) (hx : x ≠ Z p) :
    S p a x ≠ Z p := by
  intro h
  apply hx
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hh := congrArg (B p z) h
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right] at hh
  rw [omegaHaarCompletion_pair_zero_right]
  apply TreeR.eq_of_not_not_eq
  intro hn
  exact TreeR.mul_ne_zero' ha hn hh

theorem ff_foil_residual_calibrated_mix_both (p : N) (T : H p → H p) (L R : OmegaHaarAnchorIndex)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ a x, T (S p a x) = S p a (T x)) (r u v : H p)
    (hu : P p L (T (A p r u)) ≠ Z p ∧ P p R (T (A p r u)) = Z p)
    (hv : P p L (T (A p r v)) = Z p ∧ P p R (T (A p r v)) ≠ Z p)
    (hun : P p R (T (A p r (S p (-𝟙) u))) = Z p)
    (hvn : P p L (T (A p r (S p (-𝟙) v))) = Z p)
    (a b : F) (hna : a ≠ 𝟘) (hnb : b ≠ 𝟘) :
    P p L (T (A p r (A p (S p a u) (S p b v)))) ≠ Z p ∧
      P p R (T (A p r (A p (S p a u) (S p b v)))) ≠ Z p := by
  obtain ⟨hl,hlv⟩ := ff_foil_residual_dark_offset p T L ha hs r v hv.1 hvn
  obtain ⟨hr,hru⟩ := ff_foil_residual_dark_offset p T R ha hs r u hu.2 hun
  have hlu := hu.1
  have hrv := hv.2
  rw [ha,omegaHaarCompletion_reminimize_add,hl,omegaHaarCompletion_zero_add] at hlu
  rw [ha,omegaHaarCompletion_reminimize_add,hr,omegaHaarCompletion_zero_add] at hrv
  constructor
  · simp only [ha,hs,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      hl,hlv,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
    exact ff_foil_nonzero_scaled_vector p a _ hna hlu
  · simp only [ha,hs,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      hr,hru,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    exact ff_foil_nonzero_scaled_vector p b _ hnb hrv

def ffFoilRaceCell (p v : N) (b : TreeN) (c : Child (r248Arity b)) (a d : F) : H p :=
  A p (S p a (ffBufferMode p v b (ffBufferWord b c o)))
      (S p d (ffBufferMode p v b (ffBufferWord b c (s o))))

theorem ff_foil_race_cell_energy (p v : N) (b : TreeN) (c : Child (r248Arity b)) (a d : F) :
    E p (ffFoilRaceCell p v b c a d) = a*a+d*d := by
  have hg := ff_buffer_arm_gram p v b c
  have h₀ := hg.1 o
  have h₁ := hg.1 (s o)
  have h₂ := hg.2 o (s o) (Ne.symm (TreeN.succ_ne_zero o))
  have h₃ := hg.2 (s o) o (TreeN.succ_ne_zero o)
  unfold ffFoilRaceCell
  rw [← omegaHaarCompletion_pair_self]
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,h₀,h₁,h₂,h₃,
    mul_zero,mul_one,add_zero,zero_add]

theorem ff_foil_race_cells_read (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (h : c.idx ≠ d.idx) (a e f k : F) :
    let x := A p (ffFoilRaceCell p v b c a e) (ffFoilRaceCell p v b d f k)
    P p (ffBufferRead v b c) x = ffFoilRaceCell p v b c a e ∧
      P p (ffBufferRead v b d) x = ffFoilRaceCell p v b d f k := by
  dsimp only
  constructor
  · unfold ffFoilRaceCell
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      ff_buffer_read_same,ff_buffer_read_cross p v b c d h,omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_add_zero]
  · unfold ffFoilRaceCell
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      ff_buffer_read_same,ff_buffer_read_cross p v b d c (Ne.symm h),omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_zero_add]

theorem ff_foil_race_cells_orthogonal (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (h : c ≠ d) (a e f k : F) :
    B p (ffFoilRaceCell p v b c a e) (ffFoilRaceCell p v b d f k) = 𝟘 := by
  unfold ffFoilRaceCell
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    ff_buffer_arms_orthogonal p v b c d h,mul_zero,add_zero]

theorem ff_foil_race_cells_total_energy (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (h : c ≠ d) (a e f k : F) :
    E p (A p (ffFoilRaceCell p v b c a e) (ffFoilRaceCell p v b d f k)) =
      (a*a+e*e)+(f*f+k*k) := by
  let x := ffFoilRaceCell p v b c a e
  let y := ffFoilRaceCell p v b d f k
  have hxy : B p x y = 𝟘 := ff_foil_race_cells_orthogonal p v b c d h a e f k
  have hyx : B p y x = 𝟘 := by rw [omegaHaarCompletion_pair_comm,hxy]
  calc
    E p (A p x y) = E p x+E p y := by
      rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hxy,hyx,add_zero,zero_add,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    _ = (a*a+e*e)+(f*f+k*k) := by
      change E p (ffFoilRaceCell p v b c a e)+E p (ffFoilRaceCell p v b d f k) = _
      rw [ff_foil_race_cell_energy,ff_foil_race_cell_energy]

private def wrP : PE := PE.var o
private def qrP : PE := PE.var (s o)
private theorem race_cert : polyCheck
    ((PE.one + -qrP)*wrP + -(qrP*(PE.one + -wrP))) (wrP + -qrP) = true := by decide +kernel

theorem ff_foil_race_cross_identity (w q : F) :
    (𝟙 + -q)*w + -(q*(𝟙 + -w)) = w + -q :=
  polyCheck_sound (ρ := lookup [w,q]) race_cert

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_affine_antipodal_dark
#print axioms LocalStar.Rootless.ff_foil_affine_native_dark
#print axioms LocalStar.Rootless.ff_foil_residual_dark_offset
#print axioms LocalStar.Rootless.ff_foil_residual_calibrated_sum_both
#print axioms LocalStar.Rootless.ff_foil_nonzero_scaled_vector
#print axioms LocalStar.Rootless.ff_foil_residual_calibrated_mix_both
#print axioms LocalStar.Rootless.ff_foil_race_cell_energy
#print axioms LocalStar.Rootless.ff_foil_race_cells_read
#print axioms LocalStar.Rootless.ff_foil_race_cells_orthogonal
#print axioms LocalStar.Rootless.ff_foil_race_cells_total_energy
#print axioms LocalStar.Rootless.ff_foil_race_cross_identity
