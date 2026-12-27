import Phase3_0271.UniformGain
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit CNNA.PaperETrain
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u

def early (i : Bool) (k : TreeN) := (Substep.first (feed i) k).1
def late (i : Bool) (k : TreeN) := (Substep.second (feed i) k).1
def tally (i : Bool) (k : TreeN) := (run 𝟘 (feed i) k).1

theorem late_eq (i : Bool) (k : TreeN) :
    (book i false k).1 = (book i true k).1 + late i k := by
  have he : early i k + late i k =
      (countStep (run 𝟘 (feed i) k).2 (feed i k)).1 := by
    cases i
    · exact congrArg Prod.fst (native_refinement apparatus.out k).1
    · exact congrArg Prod.fst (native_refinement apparatus.out k).2
  change tally i k + _ = (tally i k + early i k) + late i k
  rw [TreeN.add_assoc,he]

private theorem bit (r w : Quad) : (countStep r w).1=o ∨ (countStep r w).1=u := by
  letI := decideGEOne (qadd r w)
  unfold countStep
  by_cases h : 𝟙 ≤ eval (qadd r w)
  · rw [ite_eq_left h]
    exact Or.inr rfl
  · rw [ite_eq_right h]
    exact Or.inl rfl

theorem eb (i : Bool) (k : TreeN) : early i k = o ∨ early i k = u := bit _ _
theorem lb (i : Bool) (k : TreeN) : late i k = o ∨ late i k = u := bit _ _

variable {p : N} {g : FFLateralSite} {q : C} {K : F} {n a k : TreeN}
  {i : Bool} {Y : TreeN → F}

theorem before_input (p : N) (q : C) (n : TreeN) (i : Bool) (a t : TreeN) (ht : L t a) :
    integrate p q n i a t = 𝟘 := by
  induction t with
  | nil => rfl
  | cons d t ih =>
    cases d
    have h := ih (TreeN.le_trans (TreeN.le_succ t) ht)
    obtain ⟨b,hb⟩ := TreeN.exists_of_le ht
    have hc : ffDRPRecordCoordinates p apparatus (state p q n (s t)) i a = 𝟘 := by
      rw [hb,TreeN.add_comm]
      exact quiet p q n (s t) b i
    rw [integrate,← packet_sample,hc,h,dose,zero_mul,zero_mul,zero_add]

theorem startup (hk : 𝟘 ≤ K) (hy : Y = integrate p q n i a) (g : FFLateralSite)
    (t : TreeN) (ht : L t a) : At p g price K Y t o := by
  have hu (b : TreeN) (hb : L b a) : Y b ≤ (num o+𝟙)*price := by
    rw [hy,before_input p q n i a b hb,show num o = 𝟘 from rfl,zero_add,one_mul]
    exact TreeR.le_of_lt price_pos
  induction t with
  | nil => exact ⟨trivial,rfl,hu o (TreeN.zero_le a)⟩
  | cons d t ih =>
    cases d
    exact (dark hk (ih (TreeN.le_trans (TreeN.le_succ t) ht)) (hu (s t) ht)).2

def Exact (p : N) (g : FFLateralSite) (K : F) (Y : TreeN → F) (i : Bool) (a k : TreeN) :=
  let v := output p g price K Y
  let t := tick k + a
  v t = Ready p g ∧ v (s t) = Ready p g ∧
  v (s (s t)) = symbol p g (early i k) ∧ v (s (s (s t))) = symbol p g (late i k)

theorem one_block (hs : Spaced q K n) (hy : Y = integrate p q (s n) i a)
    (hk : L k n) (h : At p g price K Y (tick k + a) (tally i k)) :
    Exact p g K Y i a k ∧ At p g price K Y (tick (s k)+a) (tally i (s k)) := by
  have hkn : L (s k) (s n) := TreeN.PathLE.succ_le _ _ hk
  obtain ⟨h₁,h₂,h₃,h₄⟩ := substeps p q hkn i
  dsimp only at h₁ h₂ h₃ h₄
  have hd (t : TreeN) : Y (t+a) = stock p q (s n) t i := by rw [hy,delay]
  let t := tick k + a
  have ha : Y (s t) = Y t := by
    unfold t
    rw [← TreeN.succ_add,hd,hd,h₁]
  have hb : Y (s (s t)) = Y t := by
    unfold t
    rw [← TreeN.succ_add,← TreeN.succ_add,hd,hd,h₂]
  obtain ⟨e₁,h'⟩ := dark hs.1 h (by rw [ha]; exact h.2.2)
  have hub := h.2.2
  rw [← hb] at hub
  obtain ⟨e₂,h''⟩ := dark hs.1 h' hub
  obtain ⟨he,ge⟩ := hs.2 k hk i true
  obtain ⟨hl,gl⟩ := hs.2 k hk i false
  have hE : Y (s (s (s t))) = num (tally i k + early i k)*price+price*balance q i true k := by
    unfold t
    rw [← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add,hd,h₃]
    exact he.1.symm
  have hL : Y (s (s (s (s t)))) = num ((book i true k).1 + late i k)*price+price*balance q i false k := by
    unfold t
    rw [← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add,hd,
      ← tick_step,h₄,← late_eq]
    exact hl.1.symm
  obtain ⟨e₃,h'''⟩ := respond hs.1 h'' (eb i k) hE he.2.2 ge
  have hm : At p g price K Y (s (s (s t))) (book i true k).1 := h'''
  obtain ⟨e₄,ht⟩ := respond hs.1 hm (lb i k) hL hl.2.2 gl
  rw [← late_eq] at ht
  refine ⟨⟨e₁,e₂,e₃,e₄⟩,?_⟩
  rw [tick_step,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add]
  exact ht

theorem boundary (hs : Spaced q K n) (hy : Y = integrate p q (s n) i a)
    (g : FFLateralSite) (hk : L k (s n)) :
    At p g price K Y (tick k+a) (tally i k) := by
  induction k with
  | nil => exact startup hs.1 hy g a (TreeN.le_refl _)
  | cons d k ih =>
    cases d
    have h := TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hk)
    exact (one_block hs hy h (ih (TreeN.le_trans h (TreeN.le_succ n)))).2

theorem exact_block (hs : Spaced q K n) (hy : Y = integrate p q (s n) i a)
    (g : FFLateralSite) (hk : L k n) : Exact p g K Y i a k :=
  (one_block hs hy hk (boundary hs hy g (TreeN.le_trans hk (TreeN.le_succ n)))).1

end CNNA.PaperEActivation
