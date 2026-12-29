import ChordGenerator
import ParallelClockEnergy

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordGeneratorBank
open ChordGenerator ParallelClockWord ParallelClockEnergy
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "twoF" => ((𝟙 : F)+𝟙)

def coefficient (r : F) (k : TreeN) : F :=
  ((r*tick k)*(r*tick k))*(twoF*twoF*ofQ (ffGapAdjacent k))

theorem chartAt_energy (p u : N) (i k : TreeN) (c : Child (r248Arity k)) (x y : F) :
    E p (chartAt p u i k c x y) = x*x+y*y := by
  unfold chartAt
  rw [omegaHaarCompletion_energy_rebase,← omegaHaarCompletion_pair_self,
    ff_foil_adjacent_chart_pair]

theorem local_scaled_defect (p u : N) (i k : TreeN) (c : Child (r248Arity k))
    (x y r : F) :
    E p (S p r (D p (double p (actualBlock u i k c) (chartAt p u i k c x y))
      (chartAt p u i k c (x+tick k*y) (y + -(tick k*x))))) =
      coefficient r k * E p (chartAt p u i k c x y) := by
  rw [chartAt_energy]
  let v := siblingRoot u i
  let z := ffFoilAdjacentChart v k c x y
  let w := ffFoilAdjacentChart v k c (x+tick k*y) (y + -(tick k*x))
  change E p (S p r (D p (omegaHaarCompletion_responseIterate p
      (r249Base v k) (r249Deep v k (s k) [c]) (s TreeN.one)
      (omegaHaarCompletion_rebase v p z)) (omegaHaarCompletion_rebase v p w))) = _
  rw [← omegaHaarCompletion_responseIterate_rebase,← omegaHaarCompletion_rebase_difference,
    ← omegaHaarCompletion_rebase_scale,omegaHaarCompletion_energy_rebase,
    omegaHaarCompletion_energy_scale]
  change _ = _
  rw [actual_tangent_defect]
  unfold coefficient
  exact PolyId.polyCheck_sound (ρ := PolyId.lookup [r,tick k,twoF*twoF*ofQ (ffGapAdjacent k),x*x+y*y]) (show
    PolyId.polyCheck ((PolyId.PE.var o*PolyId.PE.var o)*
      ((PolyId.PE.var (s o)*PolyId.PE.var (s o))*PolyId.PE.var (s (s o))*PolyId.PE.var (s (s (s o)))))
      ((PolyId.PE.var o*PolyId.PE.var (s o))*(PolyId.PE.var o*PolyId.PE.var (s o))*
        PolyId.PE.var (s (s o))*PolyId.PE.var (s (s (s o)))) = true by decide +kernel)

private theorem diff_add_four (p : N) (a b c d : H p) :
    D p (A p a b) (A p c d) = A p (D p a c) (D p b d) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  rw [neg_add,add_add_add_comm]

private theorem scaled_bank_diff (p : N) (f g : Block → H p) (bs : List Block) (r : F) :
    S p r (D p (bank p f bs) (bank p g bs)) =
      bank p (fun b => S p r (D p (f b) (g b))) bs := by
  induction bs with
  | nil =>
    rw [bank,bank,bank,(omegaHaarCompletion_difference_zero_iff p _ _).2 rfl]
    rw [← omegaHaarCompletion_scale_zero p (Z p),omegaHaarCompletion_scale_mul,mul_zero,
      omegaHaarCompletion_scale_zero]
  | cons b bs ih =>
    rw [bank,bank,bank,diff_add_four,omegaHaarCompletion_scale_add,ih]

private theorem weights_bound (p : N) (f g : Block → H p) (bs : List Block) (δ : F)
    (he : ∀ b ∈ bs, E p (f b) ≤ δ*E p (g b)) :
    weights p f bs ≤ δ*weights p g bs := by
  induction bs with
  | nil => rw [weights,weights,mul_zero]; exact TreeR.le_refl _
  | cons b bs ih =>
      rw [weights,weights,left_distrib]
      exact TreeR.add_le_add (he b (List.mem_cons_self ..))
        (ih (fun c hc => he c (List.mem_cons_of_mem _ hc)))

theorem common_scaled_bank (p : N) (bs : List Block) (hs : separated bs)
    (f g : Block → H p) (hf : ∀ b ∈ bs, inBlock p b (f b))
    (hg : ∀ b ∈ bs, inBlock p b (g b)) (r δ : F)
    (he : ∀ b ∈ bs, E p (S p r (D p (double p b (f b)) (g b))) ≤ δ*E p (f b)) :
    E p (S p r (D p (run p bs (bank p f bs)) (bank p g bs))) ≤ δ*E p (bank p f bs) := by
  have hx := shared_bank_exact p bs hs TreeN.one f hf
  change run p bs (bank p f bs) = bank p (fun b => double p b (f b)) bs at hx
  rw [hx,scaled_bank_diff,bank_energy p f bs hs hf]
  have hi : ∀ b ∈ bs, inBlock p b (S p r (D p (double p b (f b)) (g b))) := by
    intro b hb
    have h₁ := double_keeps p b (f b) (hf b hb)
    have h₂ := hg b hb
    unfold inBlock at h₁ h₂ ⊢
    rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_difference,h₁,h₂]
  rw [bank_energy p _ bs hs hi]
  exact weights_bound p _ f bs δ he

theorem common_chart_generator (p u : N) (bs : List Block) (hs : separated bs)
    (f g : Block → H p) (r δ : F)
    (h : ∀ b ∈ bs, ∃ (i k : TreeN) (c : Child (r248Arity k)) (x y : F),
      b = actualBlock u i k c ∧
      f b = chartAt p u i k c x y ∧
      g b = chartAt p u i k c (x+tick k*y) (y + -(tick k*x)) ∧
      coefficient r k ≤ δ) :
    E p (S p r (D p (run p bs (bank p f bs)) (bank p g bs))) ≤ δ*E p (bank p f bs) := by
  apply common_scaled_bank p bs hs f g
  · intro b hb
    obtain ⟨i,k,c,x,y,hb',hf,hg,_⟩ := h b hb
    rw [hf,hb']
    exact chart_enclosed p u i k c x y
  · intro b hb
    obtain ⟨i,k,c,x,y,hb',hf,hg,_⟩ := h b hb
    rw [hg,hb']
    exact chart_enclosed p u i k c _ _
  · intro b hb
    obtain ⟨i,k,c,x,y,hb',hf,hg,hd⟩ := h b hb
    rw [hf,hg,hb',local_scaled_defect]
    rw [mul_comm _ (E p (chartAt p u i k c x y)),mul_comm δ]
    exact TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p _) hd

end LocalStar.Rootless.ChordGeneratorBank
