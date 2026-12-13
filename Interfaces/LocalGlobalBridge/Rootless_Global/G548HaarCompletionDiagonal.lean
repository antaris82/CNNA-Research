import Rootless_Global.G546HaarTrackedEnergyCompletion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarProbeTriangle_eps (A B W : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (k : TreeN)
    (ha : omegaRealEnergyOn (fun v => A v + -W v) F ≤ TreeR.ofQ (eps (TreeN.succ (TreeN.succ k))))
    (hb : omegaRealEnergyOn (fun v => B v + -W v) F ≤ TreeR.ofQ (eps (TreeN.succ (TreeN.succ k)))) :
    omegaRealEnergyOn (fun v => A v + -B v) F ≤ TreeR.ofQ (eps k) := by
  have hh := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ha)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)
  rw [omegaRealFourEps_shift k] at hh
  exact TreeR.le_trans (omegaRealEnergyOn_difference_triangle A B W F) hh

def omegaHaarNamedDiagonalStage (p : OmegaNode TreeN.zero) (A : TreeN → OmegaHaarNamedEnergyCauchy p)
    (n : TreeN) : OmegaHaarNamedStage := (A n).stage ((A n).modulus n)

theorem omegaHaarNamedDiagonalStage_error (p : OmegaNode TreeN.zero) (A : TreeN → OmegaHaarNamedEnergyCauchy p)
    (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyLimit p (A n)).potential v +
      -(omegaHaarNamedStage_pinned p (omegaHaarNamedDiagonalStage p A n)).potential v) F ≤ TreeR.ofQ (eps n) :=
  omegaHaarNamedEnergyLimit_error p (A n) n ((A n).modulus n) (TreeN.le_refl _) F hF

def omegaHaarNamedDiagonalMod (μ : TreeN → TreeN) (k : TreeN) : TreeN :=
  let j := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))
  TreeN.maxN (μ j) j

def omegaHaarNamedDiagonal (p : OmegaNode TreeN.zero) (A : TreeN → OmegaHaarNamedEnergyCauchy p)
    (μ : TreeN → TreeN) (h : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit p (A n)) μ) :
    OmegaHaarNamedEnergyCauchy p where
  stage := omegaHaarNamedDiagonalStage p A
  modulus := omegaHaarNamedDiagonalMod μ
  cauchy := by
    intro k n m hn hm F hF
    let i := TreeN.succ (TreeN.succ k)
    let j := TreeN.succ (TreeN.succ i)
    change TreeN.PathLE (TreeN.maxN (μ j) j) n at hn
    change TreeN.PathLE (TreeN.maxN (μ j) j) m at hm
    let X := (omegaHaarNamedEnergyLimit p (A n)).potential
    let Y := (omegaHaarNamedEnergyLimit p (A m)).potential
    let x := (omegaHaarNamedStage_pinned p (omegaHaarNamedDiagonalStage p A n)).potential
    let y := (omegaHaarNamedStage_pinned p (omegaHaarNamedDiagonalStage p A m)).potential
    have hx : omegaRealEnergyOn (fun v => x v + -X v) F ≤ TreeR.ofQ (eps j) := by
      rw [omegaHaarEnergyDifference_symm x X]
      exact TreeR.le_trans (omegaHaarNamedDiagonalStage_error p A n F hF)
        (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_of_maxN_le_right hn)))
    have hy : omegaRealEnergyOn (fun v => y v + -Y v) F ≤ TreeR.ofQ (eps j) := by
      rw [omegaHaarEnergyDifference_symm y Y]
      exact TreeR.le_trans (omegaHaarNamedDiagonalStage_error p A m F hF)
        (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_of_maxN_le_right hm)))
    have hxy : omegaRealEnergyOn (fun v => X v + -Y v) F ≤ TreeR.ofQ (eps j) :=
      h j n m (TreeN.le_of_maxN_le_left hn) (TreeN.le_of_maxN_le_left hm) F hF
    have h1 := omegaHaarProbeTriangle_eps y X Y F i hy hxy
    have h2 : omegaRealEnergyOn (fun v => x v + -X v) F ≤ TreeR.ofQ (eps i) :=
      TreeR.le_trans hx (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_trans
        (TreeN.le_of_lt (TreeN.lt_succ_self i)) (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ i))))))
    exact omegaHaarProbeTriangle_eps x y X F k h2 h1

theorem omegaHaarNamedDiagonal_outerBound (p : OmegaNode TreeN.zero) (A : TreeN → OmegaHaarNamedEnergyCauchy p)
    (μ : TreeN → TreeN) (h : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit p (A n)) μ)
    (k n : TreeN) (hn : TreeN.PathLE (omegaHaarNamedDiagonalMod μ (TreeN.succ (TreeN.succ k))) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyLimit p (omegaHaarNamedDiagonal p A μ h)).potential v +
      -(omegaHaarNamedEnergyLimit p (A n)).potential v) F ≤ TreeR.ofQ (eps k) := by
  let i := TreeN.succ (TreeN.succ k)
  let j := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ i)))
  let D := omegaHaarNamedDiagonal p A μ h
  let L := (omegaHaarNamedEnergyLimit p D).potential
  let X := (omegaHaarNamedEnergyLimit p (A n)).potential
  let x := (omegaHaarNamedStage_pinned p (omegaHaarNamedDiagonalStage p A n)).potential
  have hL : omegaRealEnergyOn (fun v => L v + -x v) F ≤ TreeR.ofQ (eps i) :=
    omegaHaarNamedEnergyLimit_error p D i n hn F hF
  have hx : omegaRealEnergyOn (fun v => X v + -x v) F ≤ TreeR.ofQ (eps i) := by
    apply TreeR.le_trans (omegaHaarNamedDiagonalStage_error p A n F hF)
    apply TreeR.ofQ_le_ofQ
    have h1 : TreeN.PathLE i j := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self i))
      (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ i)))
        (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ (TreeN.succ i))))
          (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ (TreeN.succ (TreeN.succ i)))))))
    change TreeN.PathLE (TreeN.maxN (μ j) j) n at hn
    exact eps_le_eps (TreeN.le_trans h1 (TreeN.le_of_maxN_le_right hn))
  exact omegaHaarProbeTriangle_eps L X x F k hL hx

theorem omegaHaarNamedDiagonal_strong (p : OmegaNode TreeN.zero) (A : TreeN → OmegaHaarNamedEnergyCauchy p)
    (μ : TreeN → TreeN) (h : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit p (A n)) μ) :
    OmegaPinnedRealStrongConverges (fun n => omegaHaarNamedEnergyLimit p (A n))
      (omegaHaarNamedEnergyLimit p (omegaHaarNamedDiagonal p A μ h)) := by
  intro k
  exact ⟨omegaHaarNamedDiagonalMod μ (TreeN.succ (TreeN.succ k)),
    fun n hn F hF => omegaHaarNamedDiagonal_outerBound p A μ h k n hn F hF⟩

def OmegaHaarCompletionConverges (p : OmegaNode TreeN.zero) (A : TreeN → OmegaHaarNamedEnergyCompletion p)
    (L : OmegaHaarNamedEnergyCompletion p) : Prop :=
  OmegaPinnedRealStrongConverges (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n))
    (omegaHaarNamedEnergyCompletion_pinned p L)

theorem omegaHaarCompletion_limit_unique (p : OmegaNode TreeN.zero) (A : TreeN → OmegaHaarNamedEnergyCompletion p)
    (L M : OmegaHaarNamedEnergyCompletion p) (hL : OmegaHaarCompletionConverges p A L)
    (hM : OmegaHaarCompletionConverges p A M) : L = M :=
  omegaHaarNamedEnergyCompletion_pinned_injective p
    (omegaPinnedRealStrongLimit_unique _ _ _ hL hM)

theorem omegaHaarCompletion_complete_of_named (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN)
    (h : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ)
    (B : TreeN → OmegaHaarNamedEnergyCauchy p) (hB : ∀ n, omegaHaarNamedEnergy_class p (B n) = A n) :
    ∃ L : OmegaHaarNamedEnergyCompletion p, OmegaHaarCompletionConverges p A L := by
  have he : (fun n => omegaHaarNamedEnergyLimit p (B n)) = fun n => omegaHaarNamedEnergyCompletion_pinned p (A n) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned p) (hB n)
  have hb : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit p (B n)) μ := by
    rw [he]
    exact h
  refine ⟨omegaHaarNamedEnergy_class p (omegaHaarNamedDiagonal p B μ hb),?_⟩
  unfold OmegaHaarCompletionConverges
  rw [← he]
  exact omegaHaarNamedDiagonal_strong p B μ hb

end Rootless
end LocalStar
