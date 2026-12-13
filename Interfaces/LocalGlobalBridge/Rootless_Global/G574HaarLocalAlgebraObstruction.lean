import Rootless_Global.G572HaarSpectralCliffordPlane
import LocalStar.ZornProperties
import LocalStar.ComplexStructure

open CSR CRing TField TOField ListOps TreeR FinSum

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarZorn_no_faithful_composition (p : OmegaNode TreeN.zero)
    (f : LocalStar.Zorn.Z4 → (OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p))
    (hm : ∀ x y u, f (LocalStar.Zorn.zmul x y) u = f x (f y u)) : ¬ Function.Injective f := by
  intro hi
  obtain ⟨x,y,z,hne⟩ := LocalStar.Zorn.not_associative
  apply hne
  apply hi
  funext u
  rw [hm,hm,hm,hm]


theorem omegaHaarLocalMandatory_coordinates {b : TreeN} (i j : Child b) (hij : i ≠ j) (x : CV b) :
    cact (comp (comm (respR (pairSel i j)) (respR (single i)))) x i = -x j ∧
    cact (comp (comm (respR (pairSel i j)) (respR (single i)))) x j = x i := by
  have hi : pairSel i j i = true := single_sub_pairSel i j i (single_self i)
  have hj : pairSel i j j = true := by
    change (single i j || single j j) = true
    rw [single_ne (fun h => hij h.symm),single_self] <;> rfl
  constructor
  · rw [comp_RR_eq,cact_cwedge,dot_ind_single,dot_ind_pairSel hij]
    change ind (pairSel i j i) * x i + -(ind (single i i) * (x i + x j)) = -x j
    rw [hi,single_self,ind_true,one_mul,one_mul,neg_add,← add_assoc,add_neg_cancel,zero_add]
  · rw [comp_RR_eq,cact_cwedge,dot_ind_single,dot_ind_pairSel hij]
    change ind (pairSel i j j) * x i + -(ind (single i j) * (x i + x j)) = x i
    rw [hj,single_ne (fun h => hij h.symm),ind_true,ind_false,one_mul,zero_mul,neg_zero,add_zero]

def omegaHaarLocalPlaneMap (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) {b : TreeN} (i j : Child b) (x : CV b) :
    OmegaHaarNamedEnergyCompletion p := omegaHaarSpectralPlane p a d r U (TreeR.ofQ (x i)) (TreeR.ofQ (x j))

theorem omegaHaarLocalPlaneMap_intertwines (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙)
    {b : TreeN} (i j : Child b) (hij : i ≠ j) (x : CV b) :
    omegaHaarLocalPlaneMap p a d r U i j (cact (comp (comm (respR (pairSel i j)) (respR (single i)))) x) =
      omegaHaarSpectralComplex p a d r (omegaHaarLocalPlaneMap p a d r U i j x) := by
  unfold omegaHaarLocalPlaneMap
  rw [(omegaHaarLocalMandatory_coordinates i j hij x).1,(omegaHaarLocalMandatory_coordinates i j hij x).2,
    TreeR.ofQ_neg,omegaHaarSpectralPlane_complex p a d r l U h hr]

theorem omegaHaarLocalPlaneMap_twoCoordinate_injective (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙)
    (hne : U ≠ omegaHaarCompletion_zero p) {b : TreeN} (i j : Child b) (x y : CV b)
    (hx : ∀ k, k ≠ i → k ≠ j → x k = 𝟘) (hy : ∀ k, k ≠ i → k ≠ j → y k = 𝟘)
    (he : omegaHaarLocalPlaneMap p a d r U i j x = omegaHaarLocalPlaneMap p a d r U i j y) : x = y := by
  have hxy := omegaHaarSpectralPlane_coordinates_injective p a d r l U h hr hne _ _ _ _ he
  have hi := TreeR.ofQ_injective hxy.1
  have hj := TreeR.ofQ_injective hxy.2
  funext k
  cases Child.decEq k i with
  | isTrue e => rw [e,hi]
  | isFalse ei =>
    cases Child.decEq k j with
    | isTrue e => rw [e,hj]
    | isFalse ej => rw [hx k ei ej,hy k ei ej]

end Rootless
end LocalStar
