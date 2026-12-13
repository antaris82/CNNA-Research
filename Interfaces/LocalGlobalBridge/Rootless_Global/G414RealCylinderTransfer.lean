import Rootless_Global.G406RealFiniteNames
import Rootless_Global.G0j49FiniteEdgeEnergyConvergence
import Rootless_Global.G396RealExteriorAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaReal_hasCauchyName (x : TreeR QStar) : ∃ c : TOField.CSeq QStar, TreeR.mkR c = x := by
  induction x using TreeR.ind_mkR with
  | h c => exact ⟨c,rfl⟩

theorem omegaRealCylinderPair_converges (q n : TreeN)
    (f g : TreeN → Word (Child q) → TreeR QStar) (F G : Word (Child q) → TreeR QStar)
    (hf : ∀ w, InL w (omegaSectorWords q n) → TreeR.ConvergesTo (fun k => f k w) (F w))
    (hg : ∀ w, InL w (omegaSectorWords q n) → TreeR.ConvergesTo (fun k => g k w) (G w)) :
    TreeR.ConvergesTo (fun k => omegaRealCylinderPair q n (f k) (g k)) (omegaRealCylinderPair q n F G) := by
  unfold omegaRealCylinderPair
  exact TreeR.converges_mul (omegaRealConverges_constant _) (omegaRealListSum_converges _ _ _
    (fun w hw => TreeR.converges_mul (hf w hw) (hg w hw)))

theorem omegaRealCylinder_rootDifference_window_bound (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar) (n : TreeN) :
    omegaRealCylinderPair q n (fun w => U root + -U (omegaSelectedWordNode TreeN.zero root w))
      (fun w => U root + -U (omegaSelectedWordNode TreeN.zero root w)) ≤
        TreeR.ofQ (omegaSectorWindowWeight q TreeN.zero n) *
          omegaRealEnergyOn U (omegaSectorWindowEdges q TreeN.zero root TreeN.zero n) := by
  let A := omegaSectorWindowEdges q TreeN.zero root TreeN.zero n
  let W := mapL (omegaSelectedWordNode TreeN.zero root) (omegaSectorWords q n)
  let P := mapL Prod.fst A
  let T := mapL (fun e : OmegaOrientedEdge TreeN.zero => omegaStep TreeN.zero e.1 e.2) A
  let S := root :: appL W (appL P T)
  obtain ⟨C,hC⟩ := omegaRealFiniteNames S U
  let V : TreeN → OmegaNode TreeN.zero → QStar := fun k x => (C x).seq k
  have hval : ∀ x, InL x S → TreeR.ConvergesTo (fun k => TreeR.ofQ (V k x)) (U x) := by
    intro x hx
    have h := TreeR.ofQ_seq_converges (C x)
    rw [hC x hx] at h
    exact h
  have hroot := hval root (Or.inl rfl)
  let f := fun (k : TreeN) (w : Word (Child q)) => TreeR.ofQ (V k root) + -TreeR.ofQ (V k (omegaSelectedWordNode TreeN.zero root w))
  let F := fun (w : Word (Child q)) => U root + -U (omegaSelectedWordNode TreeN.zero root w)
  have hf : ∀ w, InL w (omegaSectorWords q n) → TreeR.ConvergesTo (fun k => f k w) (F w) := by
    intro w hw
    exact TreeR.converges_add hroot (TreeR.converges_neg
      (hval _ (Or.inr (inL_appL_left (appL P T) (inL_mapL _ hw)))))
  have hE : TreeR.ConvergesTo (fun k => omegaRealEnergyOn (fun x => TreeR.ofQ (V k x)) A)
      (omegaRealEnergyOn U A) := by
    apply omegaRealEnergyOn_pointwise_converges
    intro e he
    exact ⟨hval _ (Or.inr (inL_appL_right W (inL_appL_left T (inL_mapL Prod.fst he)))),
      hval _ (Or.inr (inL_appL_right W (inL_appL_right P
        (inL_mapL (fun e : OmegaOrientedEdge TreeN.zero => omegaStep TreeN.zero e.1 e.2) he))))⟩
  apply omegaConverges_le_of_pointwise (fun k => omegaRealCylinderPair q n (f k) (f k))
    (fun k => TreeR.ofQ (omegaSectorWindowWeight q TreeN.zero n) *
      omegaRealEnergyOn (fun x => TreeR.ofQ (V k x)) A) _ _
    (omegaRealCylinderPair_converges q n f f F F hf hf)
    (TreeR.converges_mul (omegaRealConverges_constant _) hE)
  intro k
  have he : f k = fun w => TreeR.ofQ (V k root + -V k (omegaSelectedWordNode TreeN.zero root w)) := by
    funext w
    dsimp only [f]
    rw [TreeR.ofQ_add, TreeR.ofQ_neg]
  rw [he, omegaRealCylinderPair_ofQ, omegaRealEnergyOn_ofQ, ← TreeR.ofQ_mul]
  exact TreeR.ofQ_le_ofQ (omegaSectorCylinder_rootDifference_local q hq TreeN.zero root (V k) n)

theorem omegaRealCylinderPair_constant (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : TreeR QStar) : omegaRealCylinderPair q n (fun _ => a) (fun _ => b) = a*b := by
  unfold omegaRealCylinderPair
  have he : SComplex.sumRL (omegaSectorWords q n) (fun _ => a*b) =
      (a*b) * SComplex.sumRL (omegaSectorWords q n) (fun _ => TreeR.ofQ (𝟙 : QStar)) := by
    rw [← SComplex.sumRL_mul_left]
    apply SComplex.sumRL_congr
    intro w _
    rw [TreeR.ofQ_one, mul_one]
  rw [he, SComplex.sumRL_ofQ, omegaSectorWords_sum, omegaWordLevelSum_const, mul_one,
    mul_left_comm (TreeR.ofQ (omegaSectorCylinderWeight q n)) (a*b), ← TreeR.ofQ_mul]
  unfold omegaSectorCylinderWeight
  rw [inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)), TreeR.ofQ_one, mul_one]

theorem omegaRealCylinder_root_square_triangle (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : TreeR QStar) (f : Word (Child q) → TreeR QStar) :
    a*a ≤ omegaRealTwo * omegaRealCylinderPair q n (fun w => a + -f w) (fun w => a + -f w) +
      omegaRealTwo * omegaRealCylinderPair q n f f := by
  rw [← omegaRealCylinderPair_constant q n hq a a]
  unfold omegaRealCylinderPair
  have h := SComplex.sumRL_le (f := fun _ => a*a)
    (g := fun w => omegaRealTwo * ((a + -f w)*(a + -f w)) + omegaRealTwo * (f w*f w))
    (omegaSectorWords q n) (fun w _ => by
      have ht := omegaReal_square_triangle (a + -f w) (f w)
      rw [LocalStar.sub_add_cancel'] at ht
      exact ht)
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (omegaSectorCylinderWeight_nonneg q hq n)) h
  rw [SComplex.sumRL_add, SComplex.sumRL_mul_left omegaRealTwo, SComplex.sumRL_mul_left omegaRealTwo, left_distrib,
    mul_left_comm (TreeR.ofQ (omegaSectorCylinderWeight q n)) omegaRealTwo,
    mul_left_comm (TreeR.ofQ (omegaSectorCylinderWeight q n)) omegaRealTwo] at hh
  exact hh

end Rootless
end LocalStar
