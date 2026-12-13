import Phase3_0131.WindowEnergy
import Phase3_0002.Approximation
import Phase3_0130.DiagonalWindow

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => p3ebIncrement o
local notation "D" => omegaHaarCompletion_difference o
local notation "E" => omegaHaarCompletion_energy o

theorem p3ei_window_pythagoras (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (x : H) :
    E x = E (W a d x) + E (D x (W a d x)) :=
  (p3_projection_energy_split o (W a d) (p3eb_increment_selfAdjoint o a d)
    (p3eb_increment_idem o a d h) x).symm

theorem p3ei_window_energy_le (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (x : H) : E (W a d x) ≤ E x :=
  p3b_projection_contraction o (W a d) (p3eb_increment_selfAdjoint o a d)
    (p3eb_increment_idem o a d h) x

theorem p3ei_window_energy_deficit (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (x : H) :
    E x + -(E (W a d x)) = E (D x (W a d x)) := by
  calc
    _ = (E (W a d x) + E (D x (W a d x))) + -(E (W a d x)) :=
      congrArg (fun y : TreeR QStar => y + -(E (W a d x))) (p3ei_window_pythagoras o a d h x)
    _ = _ := by rw [add_right_comm (E (W a d x)) (E (D x (W a d x))), add_neg_cancel,zero_add]

theorem p3ei_diagonal_energy_exhaustion (x : H) (k : TreeN) :
    ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      E (W (p3egHostInner n) (p3egHostOuter n) x) ≤ E x ∧
      E x ≤ E (W (p3egHostInner n) (p3egHostOuter n) x) +
        (TreeR.ofQ (eps (K := QStar) k) + TreeR.ofQ (eps (K := QStar) k)) := by
  obtain ⟨N,hN⟩ := p3egHost_diagonal_exhaustion o x k
  refine ⟨N,fun n hn => ⟨p3ei_window_energy_le o _ _ (p3egHost_diagonal_nested n) x,?_⟩⟩
  calc
    E x = E (W (p3egHostInner n) (p3egHostOuter n) x) +
        E (D x (W (p3egHostInner n) (p3egHostOuter n) x)) :=
      p3ei_window_pythagoras o _ _ (p3egHost_diagonal_nested n) x
    _ ≤ _ := TreeR.add_le_add (TreeR.le_refl _) (hN n hn)

theorem p3ei_same_arity_energy_exhaustion (x : H) (k : TreeN) :
    ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      E (W (p3dotIn n) (p3dotOut n) x) ≤ E x ∧
      E x ≤ E (W (p3dotIn n) (p3dotOut n) x) +
        (TreeR.ofQ (eps (K := QStar) k) + TreeR.ofQ (eps (K := QStar) k)) := by
  obtain ⟨N,hN⟩ := p3dot_diagonal_response_exhaustion o x k
  refine ⟨N,fun n hn => ⟨p3ei_window_energy_le o _ _ (p3dot_window_anchor_order n) x,?_⟩⟩
  calc
    E x = E (W (p3dotIn n) (p3dotOut n) x) +
        E (D x (W (p3dotIn n) (p3dotOut n) x)) :=
      p3ei_window_pythagoras o _ _ (p3dot_window_anchor_order n) x
    _ ≤ _ := TreeR.add_le_add (TreeR.le_refl _) (hN n hn)

theorem p3ei_unit_window_weight (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (x : H) (hx : E x = 𝟙) :
    𝟘 ≤ E (W a d x) ∧ E (W a d x) ≤ 𝟙 ∧
      E (W a d x) + E (D x (W a d x)) = 𝟙 := by
  refine ⟨omegaHaarCompletion_energy_nonneg o _,?_,?_⟩
  · rw [← hx]
    exact p3ei_window_energy_le o a d h x
  · exact (p3ei_window_pythagoras o a d h x).symm.trans hx

theorem p3ei_centered_energy_transport (c t : TreeZ) (n : TreeN) (x : H) :
    E (p3ehCenteredWindow o (c + -t) n (p3selTransport t o x)) =
      E (p3ehCenteredWindow o c n x) := by
  rw [← p3eh_centered_transport o c t n x,
    ← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self,
    p3sel_transport_pair]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ei_window_pythagoras
#print axioms LocalStar.Rootless.p3ei_window_energy_le
#print axioms LocalStar.Rootless.p3ei_window_energy_deficit
#print axioms LocalStar.Rootless.p3ei_diagonal_energy_exhaustion
#print axioms LocalStar.Rootless.p3ei_same_arity_energy_exhaustion
#print axioms LocalStar.Rootless.p3ei_unit_window_weight
#print axioms LocalStar.Rootless.p3ei_centered_energy_transport
