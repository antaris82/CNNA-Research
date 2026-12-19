import Phase3_0218.CL216CompletionDynamics
import ConsolidatedR89.MetricConvergenceJBridge
-- CL-216 (claim 08b021c63d564728a3514d72c9fe085c): accepted candidate file candidates/CL-216/08b021c63d564728a3514d72c9fe085c/OutputStability.lean, body verbatim; integrated as native module Phase3_0218.CL216OutputStability; import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.CompletionDynamics.OutputStability

open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "dH" => r86C_haarDist
local notation "D" => r73HaarSqDist
local notation "cls" => omegaHaarNamedEnergy_class

theorem norm_nonexpansive (p : N) (T : H p → H p) (hT : Stable p T) (x y : H p) :
    dH p (T x) (T y) ≤ dH p x y := by
  apply r67C_le_of_sq_le _ _ (r86C_haarDist_nonneg p x y)
  rw [r86C_haarDist_square,r86C_haarDist_square]
  exact hT x y

theorem packet_error_global (p : N) (T U : H p → H p) (hT : Stable p T) (hU : Stable p U)
    (e : F) (hp : ∀ a : Packet, dH p (T (realize p a)) (U (realize p a)) ≤ e) (x : H p) :
    dH p (T x) (U x) ≤ e := by
  induction x using Quotient.ind with
  | _ X =>
      let x := cls p X
      change dH p (T x) (U x) ≤ e
      apply TreeR.le_of_forall_le_add_eps
      intro k
      let j := TreeN.succ k
      let a := sample p X (j+j)
      let y := realize p a
      let t := ofQ (eps (K := QStar) j)
      have hd : dH p y x ≤ t :=
        (r88C_metric_dyadic_threshold p y x j).2 (sample_error p X (j+j))
      have ht : dH p (T x) (T y) ≤ t := by
        apply TreeR.le_trans (norm_nonexpansive p T hT x y)
        rw [r87C_haarDist_comm p x y]
        exact hd
      have hu : dH p (U y) (U x) ≤ t :=
        TreeR.le_trans (norm_nonexpansive p U hU y x) hd
      have h₀ := r87C_haarDist_triangle p (T x) (T y) (U x)
      have h₁ := r87C_haarDist_triangle p (T y) (U y) (U x)
      have h₂ := TreeR.le_trans h₀ (TreeR.add_le_add_left _ h₁)
      have h₃ := TreeR.le_trans h₂ (TreeR.add_le_add ht (TreeR.add_le_add (hp a) hu))
      rw [← add_assoc,add_comm t e,add_assoc,show t+t = ofQ (eps (K := QStar) k) from by
          unfold t j
          rw [← TreeR.ofQ_add,eps_succ_add]] at h₃
      exact h₃

def accumulated (e : TreeN → F) : TreeN → F
  | [] => 𝟘
  | _ :: n => accumulated e n + e n

theorem accumulated_constant (e : F) (n : TreeN) :
    accumulated (fun _ => e) n = ofQ (natCast n : QStar)*e := by
  induction n with
  | nil => rw [accumulated]
           change (𝟘 : F) = ofQ (𝟘 : QStar)*e
           rw [TreeR.ofQ_zero,zero_mul]
  | cons c n ih =>
      cases c
      change accumulated (fun _ => e) n + e = ofQ ((𝟙 : QStar) + natCast n)*e
      rw [ih,TreeR.ofQ_add,TreeR.ofQ_one,right_distrib,one_mul,add_comm]

theorem orbit_error (p : N) (T U : H p → H p) (hT : Stable p T)
    (x y : H p) (e : TreeN → F) (he : ∀ n, dH p (T (run U y n)) (U (run U y n)) ≤ e n)
    (n : TreeN) : dH p (run T x n) (run U y n) ≤ dH p x y + accumulated e n := by
  induction n with
  | nil =>
      change dH p x y ≤ dH p x y + 𝟘
      rw [add_zero]
      exact TreeR.le_refl _
  | cons c n ih =>
      change dH p (T (run T x n)) (U (run U y n)) ≤ dH p x y + (accumulated e n + e n)
      have h₀ := r87C_haarDist_triangle p (T (run T x n)) (T (run U y n)) (U (run U y n))
      have h₁ := TreeR.le_trans (norm_nonexpansive p T hT _ _) ih
      have h₂ := TreeR.le_trans h₀ (TreeR.add_le_add h₁ (he n))
      rwa [add_assoc] at h₂

theorem orbit_uniform_budget (p : N) (T U : H p → H p) (hT : Stable p T)
    (x y : H p) (e : TreeN → F) (R : F)
    (he : ∀ n, dH p (T (run U y n)) (U (run U y n)) ≤ e n)
    (hR : ∀ n, accumulated e n ≤ R) (n : TreeN) :
    dH p (run T x n) (run U y n) ≤ dH p x y + R :=
  TreeR.le_trans (orbit_error p T U hT x y e he n) (TreeR.add_le_add_left _ (hR n))

theorem packet_rule_orbit_stability (p : N) (f g : Packet → OmegaHaarNamedEnergyCauchy p)
    (hf : Compatible p f) (hg : Compatible p g)
    (e : F) (hp : ∀ a : Packet, dH p (cls p (f a)) (cls p (g a)) ≤ e)
    (x y : H p) (n : TreeN) :
    dH p (run (extend p f hf) x n) (run (extend p g hg) y n) ≤
      dH p x y + ofQ (natCast n : QStar)*e := by
  have hb : ∀ v, dH p (extend p f hf v) (extend p g hg v) ≤ e := by
    apply packet_error_global p _ _ (extend_stable p f hf) (extend_stable p g hg) e _
    intro a
    rw [extend_exact,extend_exact]
    exact hp a
  rw [← accumulated_constant e n]
  exact orbit_error p _ _ (extend_stable p f hf) x y (fun _ => e) (fun k => hb (run (extend p g hg) y k)) n

theorem regional_models_orbit_stability (p : N) {I : Type} (src : I → H p)
    (f g : I → OmegaHaarNamedEnergyCauchy p)
    (hf : CrossBound p src f) (hg : CrossBound p src g)
    (cover : Packet → I) (hc : ∀ x, src (cover x) = realize p x)
    (e : F) (he : ∀ i, dH p (cls p (f i)) (cls p (g i)) ≤ e) :
    ∃ T U, Stable p T ∧ Stable p U ∧ (∀ i, T (src i) = cls p (f i)) ∧ (∀ i, U (src i) = cls p (g i)) ∧
      ∀ x y n, dH p (run T x n) (run U y n) ≤ dH p x y + ofQ (natCast n : QStar)*e := by
  obtain ⟨T,hT,hTf,_⟩ := (regional_extension_iff p src f cover hc).1 hf
  obtain ⟨U,hU,hUg,_⟩ := (regional_extension_iff p src g cover hc).1 hg
  refine ⟨T,U,hT,hU,hTf,hUg,?_⟩
  have hTU : ∀ v, dH p (T v) (U v) ≤ e := by
    apply packet_error_global p T U hT hU e _
    intro a
    rw [← hc a,hTf,hUg]
    exact he (cover a)
  intro x y n
  rw [← accumulated_constant e n]
  exact orbit_error p T U hT x y (fun _ => e) (fun k => hTU (run U y k)) n

local notation "addH" => omegaHaarCompletion_add
local notation "difH" => omegaHaarCompletion_difference
local notation "scaleH" => omegaHaarCompletion_scale
local notation "zeroH" => omegaHaarCompletion_zero
local notation "pairH" => omegaHaarCompletion_pair
local notation "energyH" => omegaHaarCompletion_energy

def translate (p : N) (v x : H p) : H p := addH p x v

theorem translate_isometry (p : N) (v x y : H p) :
    D p (translate p v x) (translate p v y) = D p x y := by
  have hh : difH p (translate p v x) (translate p v y) = difH p x y := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold translate
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,neg_add,add_assoc,
      ← add_assoc (pairH p w v),add_comm (pairH p w v) (-(pairH p w y)),
      add_assoc (-(pairH p w y)),add_neg_cancel,add_zero]
  unfold r73HaarSqDist
  rw [hh]

theorem translate_one_step (p : N) (v x : H p) :
    D p x (translate p v x) = energyH p v := by
  have hh : difH p (translate p v x) x = v := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold translate
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      add_comm (pairH p w x),add_assoc,add_neg_cancel,add_zero]
  rw [p3g_sqdist_symm]
  unfold r73HaarSqDist
  rw [hh]

theorem translate_run_zero (p : N) (v : H p) (n : TreeN) :
    run (translate p v) (zeroH p) n = scaleH p (ofQ (natCast n : QStar)) v := by
  induction n with
  | nil =>
      change zeroH p = scaleH p (ofQ (𝟘 : QStar)) v
      rw [TreeR.ofQ_zero,omegaHaarCompletion_scale_zero]
  | cons c n ih =>
      change translate p v (run (translate p v) (zeroH p) n) =
        scaleH p (ofQ ((𝟙 : QStar)+natCast n)) v
      change addH p (run (translate p v) (zeroH p) n) v = scaleH p (ofQ ((𝟙 : QStar)+natCast n)) v
      rw [ih,TreeR.ofQ_add,TreeR.ofQ_one,omegaHaarCompletion_scale_add_scalar,
        omegaHaarCompletion_scale_one,omegaHaarCompletion_add_comm p v]

theorem orbit_linear_drift_exact (p : N) (v : H p) (n : TreeN) :
    D p (run (fun x : H p => x) (zeroH p) n) (run (translate p v) (zeroH p) n) =
      let m := ofQ (natCast n : QStar)
      (m*m)*energyH p v := by
  have hz : run (fun x : H p => x) (zeroH p) n = zeroH p := by
    induction n with
    | nil => rfl
    | cons c n ih => exact ih
  rw [hz,translate_run_zero,p3g_sqdist_symm]
  have hh (u : H p) : difH p u (zeroH p) = u := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  unfold r73HaarSqDist
  rw [hh,omegaHaarCompletion_energy_scale]

end LocalStar.Rootless.CompletionDynamics.OutputStability

#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.norm_nonexpansive
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.packet_error_global
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.accumulated_constant
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.orbit_error
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.packet_rule_orbit_stability
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.regional_models_orbit_stability
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.orbit_uniform_budget
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.translate_isometry
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.translate_one_step
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.translate_run_zero
#print axioms LocalStar.Rootless.CompletionDynamics.OutputStability.orbit_linear_drift_exact
