import UniformGain
import ActualReturns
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
open CNNA.PaperECalibration
local notation "D" => c109Half

theorem ideal_spec (i e : Bool) (k : TreeN) :
    LocalGate.Spec 𝟙 (crossing ideal i e k) (book i e k).1 (balance ideal i e k) := by
  have ht : tends (fun _ => ideal) ideal :=
    ⟨omegaRealConverges_constant _,omegaRealConverges_constant _⟩
  obtain ⟨a,ha⟩ := unit_cell ht i e k
  exact ha a (TreeN.le_refl _)

private theorem shrink_K {K : F} (hk : 𝟘 ≤ K) :
    ∃ e : F, 𝟘 < e ∧ e < 𝟙 ∧ K*price*(e+(e+e)) < 𝟙 := by
  have hg := TreeR.mul_le_mul_of_nonneg_left hk (TreeR.le_of_lt price_pos)
  rw [mul_zero] at hg
  have hp := ltplus hg (TreeR.zero_lt_one (K:=QStar))
  rw [zero_add] at hp
  obtain ⟨a,ha⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart _ 𝟘)
  have hu : 𝟘 < a := c109_pos_of_mul_pos hp (by rw [mul_comm,ha]; exact TreeR.zero_lt_one)
  obtain ⟨v,hv,hv',_⟩ := CNNA.PaperECalibration.shrink hu hu
  obtain ⟨e,he,he',he1⟩ := CNNA.PaperECalibration.shrink hv (TreeR.zero_lt_one (K:=QStar))
  have ee : e ≤ e+e := by
    have h := TreeR.add_le_add_right e (TreeR.le_of_lt he)
    rwa [zero_add] at h
  refine ⟨e,he,TreeR.lt_of_le_of_lt ee he1,?_⟩
  have h := TreeR.mul_lt_mul_of_pos_left hp (TreeR.lt_of_le_of_lt
    (TreeR.add_le_add (TreeR.le_trans ee (TreeR.le_of_lt he')) (TreeR.le_of_lt he')) hv')
  rw [ha,right_distrib,one_mul] at h
  have hu' := TreeR.add_le_add_right (K*price*(e+(e+e)))
    (TreeR.add_le_add (TreeR.le_of_lt he) (TreeR.add_le_add (TreeR.le_of_lt he) (TreeR.le_of_lt he)))
  rw [zero_add,zero_add,zero_add,add_comm (e+(e+e)) (K*price*_)] at hu'
  exact TreeR.lt_of_le_of_lt hu' h

theorem no_tail_margin (K : F) (hk : 𝟘 ≤ K) (N₀ : TreeN) :
    ¬∀ k, L N₀ k → ∀ i, TreeN.PathLT o (book i false k).1 →
      𝟙 ≤ K*(price * balance ideal i false k) := by
  intro h
  obtain ⟨e,he,he1,hK⟩ := shrink_K hk
  apply ReturnStep.together D c109_half_pos (s N₀) e he
  rintro ⟨p,m,hp,hn,hg,hx,hy⟩
  cases p with
  | nil => exact TreeN.not_lt_of_le (TreeN.zero_le (s N₀)) hp
  | cons r k =>
    cases r
    change TreeN.PathLT (s N₀) (s k) at hp
    change 𝟘 ≤ num (s k)*D + -num m at hn
    change ReturnStep.Tiny (num (s k)*D + -num m) e at hg
    have hkn := TreeN.le_trans (TreeN.le_succ N₀) (TreeN.le_of_lt_succ hp)
    have h1 := hx.negate.2
    rw [neg_add,neg_neg,add_comm] at h1
    have h2 := Stereo.shift_bound o (s k) e h1 hy.2 hy.negate.2
    have hz : Stereo.dev o = 𝟘 := by
      rw [Stereo.dev,turn_zero,CNNA.PaperEPrototype.increment,add_neg_cancel]
    rw [TreeN.zero_add,hz,zero_add] at h2
    have hm : TreeN.PathLT o m := by
      have hh : D*num (s (s o)) ≤ D*num (s k) := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
        (cast_le (TreeN.le_trans (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.zero_le N₀))) (TreeN.succ_le_of_lt hp)))
      rw [show s (s o) = u+u from rfl,TreeR.natR_add,TreeR.natR_one,left_distrib,mul_one,
        c109_half_double,mul_comm] at hh
      cases m with
      | nil =>
        have hb := hg.2
        rw [show ([] : TreeN) = o from rfl,TreeR.natR_zero,neg_zero,add_zero] at hb
        exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans hh hb) he1)
      | cons x m => cases x; exact TreeN.zero_lt_succ _
    have bound (i : Bool) : acc i ideal (s k) < num m := by
      have ha : acc i ideal (s k) + -num m ≤ e+(e+e) := by
        have hI : CNNA.PaperEPrototype.increment i ideal (turn ideal (s k)) ≤ e+e := by
          cases i
          · exact h2.1
          · rw [reverse_margin]
            have h3 := TreeR.add_le_add_right (-Stereo.dev (s k)) h2.2
            rw [zero_add,add_right_comm,add_neg_cancel,zero_add] at h3
            exact h3
        have ha := linear_form 𝟙 i (s k)
        rw [one_mul,one_mul,one_mul] at ha
        rw [ha,add_right_comm]
        exact TreeR.add_le_add hg.2 hI
      obtain ⟨hs,_,hr⟩ := ideal_spec i false k
      change num (book i false k).1 * 𝟙 + balance ideal i false k = acc i ideal (s k) at hs
      rw [mul_one] at hs
      rcases TreeN.le_or_lt m (book i false k).1 with hm'|hm'
      · have hb := h k hkn i (TreeN.lt_of_lt_of_le hm hm')
        rw [← mul_assoc] at hb
        have hw := TreeR.add_le_add_left (acc i ideal (s k)) (negative (cast_le hm'))
        have hp' := TreeR.mul_le_mul_of_nonneg_left hk (TreeR.le_of_lt price_pos)
        rw [mul_zero] at hp'
        exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans hb
          (TreeR.mul_le_mul_of_nonneg_left hp' (TreeR.le_trans hw ha))) hK)
      · have hw := TreeR.add_lt_add_right (num (book i false k).1) hr
        rw [add_comm,hs,add_comm,← successor] at hw
        exact TreeR.lt_of_lt_of_le hw (cast_le (TreeN.succ_le_of_lt hm'))
    have hl := TreeR.lt_trans (pluslt (bound false) (TreeR.le_refl _))
      (ltplus (TreeR.le_refl _) (bound true))
    rw [CNNA.PaperEPrototype.total_input,ideal_unit,mul_one] at hl
    have hh := TreeR.add_le_add (legap.mp hn) (legap.mp hn)
    rw [← left_distrib,c109_half_double,mul_one] at hh
    exact TreeR.not_lt_of_le hh hl

theorem no_global_gain (K : F) : ¬∀ n, Spaced ideal K n := by
  intro h
  exact no_tail_margin K (h o).1 o (fun k _ i _ => ((h k).2 k (TreeN.le_refl _) i false).2)

end CNNA.PaperEActivation
