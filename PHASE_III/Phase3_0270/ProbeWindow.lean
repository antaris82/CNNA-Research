import Phase3_0270.ProbeCut
import Phase3_0270.ProbeDark

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.PaperEActual
open CNNA.JointStep CNNA.JointReduction CNNA.FiniteGain CNNA.ReducedScores
open CNNA.SixArmBudget CNNA.SixArmDecision CNNA.EarlyInlet CNNA.ReducedDecision
open CNNA.BornApprox (restrictInput)
open CNNA.BornBoth (residual residual_add)
open CNNA.BornEscape (part embed)
open CNNA.BornLimit (change_limit)
namespace CNNA.PaperEProbe.Window

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "H" => c109Half
local notation "C" => SixArm.six
local notation "M" => r248Arity

theorem combined (p : N) (n : TreeN → TreeN) (j : TreeN) :
    E p (A p (finiteTail p n false j) (finiteTail p n true j)) =
      part p C (A p (Cut.full p n false j) (Cut.full p n true j)) (M j) (n j) := by
  let v := BornBoth.both p C j (rotor j) (M j + n j) (source p)
  have he : E p (residual p C (M j) v) + E p (restrictInput p C (M j) v) = E p v :=
    BornWindow.balance p C (M j) v
  have hv : E p v = r173RotationNorm (SixArm.bank p C v) +
      inputPrefix (SixArm.inlet p C v) (M j + n j) :=
    BornBoth.supported p C j (rotor j) (rotor_unit j) _ (source p)
  rw [← omegaHaarCompletion_pair_self p (restrictInput _ _ _ _),restrictInput,
    prefix_prepare_energy,hv,prefix_concat,add_left_comm (r173RotationNorm _)] at he
  unfold finiteTail
  rw [← residual_add]
  exact CRing.add_right_cancel he

theorem individual (p : N) (n : TreeN → TreeN) (j : TreeN) (d : Bool) :
    E p (finiteTail p n d j) = part p C (Cut.full p n d j) (M j) (n j) :=
  BornWindow.outside p (source p) (fun _ => C) M n d j

theorem finite_pair (p : N) (n : TreeN → TreeN) (j : TreeN) :
    polar p (cal p n j) (finiteTail p n true j) =
      B p (embed p C (Cut.full p n false j) (M j) (n j))
          (embed p C (Cut.full p n true j) (M j) (n j)) := by
  rw [BornBoth.pair_formula,polar,cal,combined,individual,individual]

theorem unit_source (p : N) :
    ConvergesTo (fun _ => r173RotationNorm (SixArm.bank p C (source p))) 𝟙 := by
  have he : r173RotationNorm (SixArm.bank p C (source p)) = 𝟙 := by
    unfold source
    rw [SixArm.prepared]
    change (𝟙 : F)*𝟙 + 𝟘*𝟘 = 𝟙
    rw [one_mul,zero_mul,add_zero]
  rw [he]
  exact omegaRealConverges_constant _

theorem gain_limit (p : N) (n : TreeN → TreeN) (a : F)
    (ha : ConvergesTo (fun j => gain j (n j)) a) :
    ConvergesTo (fun j => polar p (cal p n j) (finiteTail p n false j))
      (a*H + -((a*H)*(a*H))) ∧
    ConvergesTo (fun j => polar p (cal p n j) (finiteTail p n true j))
      (-((a*H)*(a*H))) := by
  have hm := BornEscape.short_survival M EarlyInlet.fast_gain
  have hl := BornEscape.deep_limit p (source p) (fun _ => C) M n false 𝟙 𝟙 a
    EarlyInlet.fast_deep (unit_source p) hm ha
  have hr := BornBoth.cross_limit p (source p) (fun _ => C) M n 𝟙 𝟙 a
    EarlyInlet.fast_deep (unit_source p) hm ha
  dsimp only at hr
  rw [one_mul,mul_one,mul_one] at hl
  rw [one_mul,mul_one] at hr
  refine ⟨?_,change_limit hr (finite_pair p n)⟩
  apply change_limit hl
  intro j
  rw [polar_eq,cal,omegaHaarCompletion_pair_self,individual]
  rfl

theorem long (p : N) (n : TreeN → TreeN) (hn : LongWindow n) :
    ConvergesTo (fun j => polar p (cal p n j) (finiteTail p n false j)) (H*H) ∧
    ConvergesTo (fun j => polar p (cal p n j) (finiteTail p n true j)) (-(H*H)) := by
  have hh : H*H+H*H=H := by rw [← left_distrib,c109_half_double,mul_one]
  have h := gain_limit p n 𝟙 (BornEscape.long_gain n hn)
  have hv : H + -(H*H) = H*H := by
    conv => lhs; lhs; rw [← hh]
    rw [add_assoc,add_neg_cancel,add_zero]
  rw [one_mul,hv] at h
  exact h

theorem cubic (p : N) :
    ConvergesTo (fun j => polar p (cal p cubicWindow j) (finiteTail p cubicWindow false j)) (H*H) ∧
    ConvergesTo (fun j => polar p (cal p cubicWindow j) (finiteTail p cubicWindow true j)) (-(H*H)) :=
  long p cubicWindow cubic_long_window

theorem short (p : N) :
    ConvergesTo (fun j => polar p (cal p M j) (finiteTail p M false j)) 𝟘 ∧
    ConvergesTo (fun j => polar p (cal p M j) (finiteTail p M true j)) 𝟘 := by
  have h := gain_limit p M 𝟘 EarlyInlet.fast_gain
  rw [zero_mul,zero_mul,neg_zero,zero_add] at h
  exact h


theorem weak_any (p : N) (n : TreeN → TreeN) (d : Bool) : Dark.Weak p (finiteTail p n d) := by
  intro v
  obtain ⟨w,hw⟩ := StreamSynthesis.synthesis p C (SixArm.bank p C v) _
    (StreamSynthesis.admissible_inlet p C v)
  obtain ⟨hb,ha,_⟩ := StreamSynthesis.limit_read p C _ _ w hw
  let z := fun j => omegaHaarCompletion_difference p w (restrictInput p C (M j) v)
  have he : ConvergesTo (fun j => E p (z j)) 𝟘 := by
    apply BornLimit.small (fun _ => omegaHaarCompletion_energy_nonneg _ _)
    intro k
    obtain ⟨m,hm⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hw k
    obtain ⟨i,hi⟩ := EarlyInlet.fast_deep m
    exact ⟨i,fun j hj => hm _ (hi j hj)⟩
  have he' := TreeR.converges_mul he (omegaRealConverges_constant (E p (source p)))
  rw [zero_mul] at he'
  apply BornLimit.sq_small _ he'
  intro j
  let l := M j + n j
  have hh : B p w (Cut.full p n d j) = B p v (Cut.full p n d j) := by
    unfold Cut.full
    rw [← BornEffect.self p C j _ (rotor_unit j),
      BornTerminal.ignore p C j _ (rotor_unit j) d v w hb ha,
      BornEffect.self p C j _ (rotor_unit j)]
  have hid : B p v (finiteTail p n d j) = B p (z j) (Cut.full p n d j) := by
    change B p v (residual p C (M j) (Cut.full p n d j)) = _
    rw [residual,omegaHaarCompletion_pair_difference_right]
    unfold z
    rw [omegaHaarCompletion_pair_difference_left,hh,BornWeak.adjoint]
  have hlim : E p (Cut.full p n d j) ≤ E p (source p) := by
    rw [← BornEffect.pythagoras p C j (rotor j) (rotor_unit j) d l (source p)]
    have hk := TreeR.add_le_add_left (E p (Cut.full p n d j))
      (omegaHaarCompletion_energy_nonneg p
        (omegaHaarCompletion_difference p (source p) (Cut.full p n d j)))
    rw [add_zero] at hk
    exact hk
  rw [hid]
  exact TreeR.le_trans (PaperEHidden.gram_bound p _ _)
    (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg _ _) hlim)

theorem no_mixed (p : N) (n : TreeN → TreeN) (d : Bool) (t : TreeN → TreeN) :
    ConvergesTo (fun j => PaperEHidden.mixed p PortBridge.apparatus TreeN.one (PaperEHidden.base p)
      (finiteTail p n d j) (TreeN.succ (TreeN.succ TreeN.two)+t j)) 𝟘 := by
  have h : ∀ _ : TreeN, (𝟙 : F)*𝟙 ≤ 𝟙 := by
    intro _
    rw [one_mul]
    exact TreeR.le_refl _
  exact Dark.moving_setup p _ (weak_any p n d) PortBridge.apparatus rfl TreeN.one
    (TreeN.zero_le _) (fun _ => 𝟙) (fun _ => 𝟙) 𝟙 h h t

end CNNA.PaperEProbe.Window
