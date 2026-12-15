import Bridge.Holonomy.HolonomyContrast
import Rootless_Global.G689HaarHolonomyEndpoint
-- CL-39 (claim 3ab7a935d9544b1c86d84ce981d1ef16): accepted candidate HolonomyCarrier.lean, body verbatim; integrated as comparison module Bridge.Holonomy.HolonomyCarrier.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy
open TField TOField ListOps TreeR

namespace CNNAComparison

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "V" => R174Vector
local notation "P" => omegaHaarCompletion_pair

def holonomyComplexChart (p : N) (A B C D : V p) (z : ℂ × ℂ) : V p :=
    omegaHaarCompletion_add p
      (r169Frame p A B (realInput z.1.re) (realInput z.1.im))
      (r169Frame p C D (realInput z.2.re) (realInput z.2.im))

theorem holonomy_chart_pair (p : N) (A B C D : V p)
    (hAB : r170OrthonormalFrame p A B) (hCD : r170OrthonormalFrame p C D)
    (hcross : ∀ U, r171FrameMember p A B U → P p U C = 𝟘 ∧ P p U D = 𝟘)
    (z w : ℂ × ℂ) :
    realValue (P p (holonomyComplexChart p A B C D z) (holonomyComplexChart p A B C D w)) =
      (holonomyPacketPair z w).re := by
    let a (z : ℂ × ℂ) := r169Frame p A B (realInput z.1.re) (realInput z.1.im)
    let b (z : ℂ × ℂ) := r169Frame p C D (realInput z.2.re) (realInput z.2.im)
    have hz (u v : ℂ × ℂ) : P p (a u) (b v) = 𝟘 := by
      obtain ⟨hl,hr⟩ := hcross (a u) ⟨_,_,rfl⟩
      change P p (a u) (r169Frame p C D _ _) = 𝟘
      rw [r169Frame_pair_right, hl, hr, CSR.mul_zero, CSR.mul_zero, CSR.add_zero]
    have hzw : P p (b z) (a w) = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans (hz w z)
    change realValue (P p (omegaHaarCompletion_add p (a z) (b z))
      (omegaHaarCompletion_add p (a w) (b w))) = _
    rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right, hz z w, hzw, CSR.add_zero, CSR.zero_add]
    dsimp only [a,b]
    rw [r169Frame_pair p A B 𝟙 𝟙 hAB.1 hAB.2.1 hAB.2.2,
      r169Frame_pair p C D 𝟙 𝟙 hCD.1 hCD.2.1 hCD.2.2]
    simp only [CSR.one_mul, real_add, real_mul, realInput_spec, holonomyPacketPair,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

theorem holonomy_chart_injective (p : N) (A B C D : V p)
    (hAB : r170OrthonormalFrame p A B) (hCD : r170OrthonormalFrame p C D)
    (hcross : ∀ U, r171FrameMember p A B U → P p U C = 𝟘 ∧ P p U D = 𝟘) :
    Function.Injective (holonomyComplexChart p A B C D) := by
    intro z w hh
    have test (u : ℂ × ℂ) : (holonomyPacketPair z u).re = (holonomyPacketPair w u).re := by
      rw [← holonomy_chart_pair p A B C D hAB hCD hcross z u,
        ← holonomy_chart_pair p A B C D hAB hCD hcross w u, hh]
    apply Prod.ext
    · apply Complex.ext
      · simpa only [holonomyPacketPair, _root_.mul_one, MulZeroClass.mul_zero, _root_.add_zero, Complex.star_def,
          Complex.conj_re] using test (1,0)
      · simpa only [holonomyPacketPair, MulZeroClass.mul_zero, _root_.add_zero, Complex.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
          MulZeroClass.mul_zero, _root_.mul_one, zero_sub, neg_neg] using test (Complex.I,0)
    · apply Complex.ext
      · simpa only [holonomyPacketPair, _root_.mul_one, MulZeroClass.mul_zero, _root_.zero_add, Complex.star_def,
          Complex.conj_re] using test (0,1)
      · simpa only [holonomyPacketPair, MulZeroClass.mul_zero, _root_.zero_add, Complex.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
          MulZeroClass.mul_zero, _root_.mul_one, zero_sub, neg_neg] using test (0,Complex.I)

theorem holonomy_phase_moves (p v : N) (c : TreeN) (M : r173Marking c)
    (H : R165Endo p) (hne : H (r173MarkingA p v c M) ≠ r173MarkingA p v c M)
    (A B : V p) (hF : r170OrthonormalFrame p A B)
    (hm : ∀ U, r171FrameMember p A B U ↔ r173MarkingMember p v c M U)
    (q : r173RotationCoord)
    (h : ∀ x y : R175Scalar,
      H (r169Frame p A B x y) = r173RotationAction p A B q (r169Frame p A B x y)) :
    holonomyPhase q ≠ 1 := by
    intro hz
    have hr : q.1 = 𝟙 := real_injective ((congrArg Complex.re hz).trans real_one.symm)
    have hi : q.2 = 𝟘 := real_injective ((congrArg Complex.im hz).trans real_zero.symm)
    obtain ⟨x,y,hxy⟩ := (hm _).mpr (r173MarkingA_mem p v c M)
    apply hne
    rw [hxy,h,r173RotationAction_coordinates p A B q hF,hr,hi,CSR.one_mul,CSR.zero_mul,CRing.neg_zero,CSR.add_zero,CSR.zero_mul,CSR.one_mul,CSR.zero_add]

theorem holonomy_native_active_coordinates (p : N) (A B : V p) (hF : r170OrthonormalFrame p A B)
    (q : r173RotationCoord) (z : ℂ) :
    r173RotationAction p A B q (r169Frame p A B (realInput z.re) (realInput z.im)) =
      r169Frame p A B (realInput ((holonomyPhase q)*z).re) (realInput ((holonomyPhase q)*z).im) := by
    rw [r173RotationAction_coordinates p A B q hF]
    congr 1
    · apply real_injective
      rw [real_add,real_neg,real_mul,real_mul,realInput_spec,realInput_spec,realInput_spec,Complex.mul_re]
      rfl
    · apply real_injective
      rw [real_add,real_mul,real_mul,realInput_spec,realInput_spec,realInput_spec,Complex.mul_im]
      change realValue q.2 * z.re + realValue q.1 * z.im =
        realValue q.1 * z.im + realValue q.2 * z.re
      exact add_comm _ _

theorem holonomy_marked_relative_contrast (p v : N) (c : TreeN) (M : r173Marking c)
    (H : R165Endo p) (hH : r173Holonomy p v c M H)
    (hne : H (r173MarkingA p v c M) ≠ r173MarkingA p v c M) :
    ∃ A B : V p, ∃ e f : OmegaOrientedEdge TreeN.zero, ∃ q : r173RotationCoord,
      let C := r163EdgeUnit p e
      let D := r163EdgeUnit p f
      let chart := holonomyComplexChart p A B C D
      let phase := holonomyPhase q
      r170OrthonormalFrame p C D ∧ Complex.normSq phase = 1 ∧
      (∀ z w, realValue (P p (chart z) (chart w)) = (holonomyPacketPair z w).re) ∧
      (∀ w, holonomyPhaseTransport phase (0,w) = (0,w)) ∧
      (∀ z : ℂ, H (r169Frame p A B (realInput z.re) (realInput z.im)) =
        r169Frame p A B (realInput (phase*z).re) (realInput (phase*z).im)) ∧
      0 < 1 - Complex.normSq (holonomyPacketPair holonomyBalancedPacket
        (holonomyPhaseTransport phase holonomyBalancedPacket)) := by
    obtain ⟨A,B,e,f,hAB,hCD,hmem,hcross,hrot⟩ :=
      holonomy_marked_frame_with_actual_reference p v c M
    obtain ⟨q,hq,hr⟩ := hrot H hH
    have hu := holonomy_phase_normSq q hq
    refine ⟨A,B,e,f,q,hCD,hu,?_,holonomy_transport_fixed_reference _,?_,?_⟩
    · exact holonomy_chart_pair p A B _ _ hAB hCD
        (fun U hU => hcross U ((hmem U).mp hU))
    · intro z
      rw [hr]
      exact holonomy_native_active_coordinates p A B hAB q z
    · exact holonomy_relative_contrast_pos _ hu (holonomy_phase_moves p v c M H hne A B hAB hmem q hr)

end

end CNNAComparison
