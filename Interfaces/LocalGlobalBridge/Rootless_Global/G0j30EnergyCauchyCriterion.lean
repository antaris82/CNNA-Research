import Rootless_Global.G0j29GlobalExactEnergyGap
import TreeAnalysis.CompletenessScope

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

structure OmegaFreeTerminalChain where
  terminals : TreeN → List (OmegaNode TreeN.zero)
  data : OmegaNode TreeN.zero → QStar
  potential : TreeN → OmegaNode TreeN.zero → QStar
  energy : TreeN → QStar
  nonempty : ∀ n, ∃ v, InL v (terminals n)
  nested : ∀ n m, TreeN.PathLE n m →
    ∀ v, InL v (terminals n) → InL v (terminals m)
  optimal : ∀ n, OmegaFiniteFreeResponse (terminals n) data (potential n) (energy n)

theorem omegaChain_nested_exact_gap (C : OmegaFreeTerminalChain)
    {n m : TreeN} (hnm : TreeN.PathLE n m) :
    ∃ G : QStar,
      OmegaExactPrimitiveEnergy TreeN.zero
        (fun v => C.potential m v + -C.potential n v) G ∧
      C.energy m = C.energy n + G := by
  exact omegaFiniteFreeResponse_nested_exact_gap_exists
    (C.terminals n) (C.terminals m) (C.nonempty n) (C.nested n m hnm)
    C.data C.data (C.potential n) (C.potential m)
    (by intro _ _; rfl) (C.energy n) (C.energy m)
    (C.optimal n) (C.optimal m)

theorem omegaChain_energy_mono (C : OmegaFreeTerminalChain)
    {n m : TreeN} (hnm : TreeN.PathLE n m) : C.energy n ≤ C.energy m := by
  exact omegaFiniteFreeEnergy_mono (C.terminals n) (C.terminals m)
    C.data (C.nested n m hnm) (C.energy n) (C.energy m)
    ⟨C.potential n, C.optimal n⟩ ⟨C.potential m, C.optimal m⟩

def OmegaChainScalarTailMod (C : OmegaFreeTerminalChain)
    (μ : TreeN → TreeN) : Prop :=
  ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE n m →
    C.energy m ≤ C.energy n + eps (K := QStar) k

def OmegaChainPrimitiveTailMod (C : OmegaFreeTerminalChain)
    (μ : TreeN → TreeN) : Prop :=
  ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE n m →
    ∃ G : QStar,
      OmegaExactPrimitiveEnergy TreeN.zero
        (fun v => C.potential m v + -C.potential n v) G ∧
      G ≤ eps (K := QStar) k

theorem omegaChain_primitiveTailMod_iff_scalarTailMod
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN) :
    OmegaChainPrimitiveTailMod C μ ↔ OmegaChainScalarTailMod C μ := by
  constructor
  · intro h k n m hkn hnm
    obtain ⟨G, hG, hGe⟩ := h k n m hkn hnm
    have hgap : C.energy m = C.energy n + G :=
      omegaFiniteFreeResponse_nested_exact_gap
        (C.terminals n) (C.terminals m) (C.nonempty n)
        (C.nested n m hnm) C.data C.data (C.potential n) (C.potential m)
        (by intro _ _; rfl) (C.energy n) (C.energy m) G
        (C.optimal n) (C.optimal m) hG
    rw [hgap]
    exact TOField.add_le_add_left (C.energy n) hGe
  · intro h k n m hkn hnm
    obtain ⟨G, hG, hgap⟩ := omegaChain_nested_exact_gap C hnm
    refine ⟨G, hG, ?_⟩
    apply TOField.le_of_add_le_add_left (z := C.energy n)
    rw [← hgap]
    exact h k n m hkn hnm

theorem omegaChain_scalarTailMod_iff_isModulus
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN) :
    OmegaChainScalarTailMod C μ ↔ TOField.IsModulus C.energy μ := by
  constructor
  · intro h k n m hn hm
    have htotal : TreeN.PathLE n m ∨ TreeN.PathLE m n := by
      cases TreeN.le_or_lt n m with
      | inl hnm => exact Or.inl hnm
      | inr hmn => exact Or.inr (TreeN.le_of_lt hmn)
    cases htotal with
    | inl hnm =>
      have hUpper : C.energy m ≤ C.energy n + eps (K := QStar) k :=
        h k n m hn hnm
      have hdiff : C.energy m + -C.energy n ≤ eps (K := QStar) k :=
        TOField.sub_le_of_le_add (by rw [add_comm]; exact hUpper)
      have hpos : 𝟘 ≤ C.energy m + -C.energy n :=
        TOField.sub_nonneg_of_le (omegaChain_energy_mono C hnm)
      have habs : abs (C.energy m + -C.energy n) ≤ eps (K := QStar) k := by
        rw [TOField.abs_of_zero_le hpos]
        exact hdiff
      calc
        abs (C.energy n + -C.energy m) =
            abs (-(C.energy m + -C.energy n)) := by rw [CRing.neg_sub']
        _ = abs (C.energy m + -C.energy n) := TOField.abs_neg _
        _ ≤ eps (K := QStar) k := habs
    | inr hmn =>
      have hUpper : C.energy n ≤ C.energy m + eps (K := QStar) k :=
        h k m n hm hmn
      have hdiff : C.energy n + -C.energy m ≤ eps (K := QStar) k :=
        TOField.sub_le_of_le_add (by rw [add_comm]; exact hUpper)
      have hpos : 𝟘 ≤ C.energy n + -C.energy m :=
        TOField.sub_nonneg_of_le (omegaChain_energy_mono C hmn)
      rw [TOField.abs_of_zero_le hpos]
      exact hdiff
  · intro h k n m hn hnm
    have hm : TreeN.PathLE (μ k) m := TreeN.le_trans hn hnm
    have hdiff : C.energy m + -C.energy n ≤ eps (K := QStar) k :=
      TOField.le_of_abs_le (h k m n hm hn)
    have hbound : C.energy m ≤ eps (K := QStar) k + C.energy n :=
      TOField.le_add_of_sub_le hdiff
    rw [add_comm] at hbound
    exact hbound

theorem omegaChain_energyCauchy_iff_isModulus
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN) :
    OmegaChainPrimitiveTailMod C μ ↔ TOField.IsModulus C.energy μ := by
  exact (omegaChain_primitiveTailMod_iff_scalarTailMod C μ).trans
    (omegaChain_scalarTailMod_iff_isModulus C μ)

theorem omegaChain_energy_real_limit_of_mod
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) :
    ∃ L : TreeR QStar,
      TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L := by
  have hScalar : TOField.IsModulus C.energy μ :=
    (omegaChain_energyCauchy_iff_isModulus C μ).mp hμ
  let c : TOField.CSeq QStar := ⟨C.energy, μ, hScalar⟩
  exact ⟨TreeR.mkR c, TreeR.ofQ_seq_converges c⟩

theorem omegaChain_energy_real_limit_unique
    (C : OmegaFreeTerminalChain) (L M : TreeR QStar)
    (hL : TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L)
    (hM : TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) M) :
    L = M := TreeR.limit_unique hL hM

end Rootless
end LocalStar
