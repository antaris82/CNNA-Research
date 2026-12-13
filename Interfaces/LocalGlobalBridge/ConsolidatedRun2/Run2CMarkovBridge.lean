/-
Run2 · Claude: combined kernel candidate for consolidated finding CO-MP.
Contents: verbatim copies of Run2DelayedRay.lean and B07PuncturedLine.lean (host-checked 17/17)
plus three new theorems at the end. Status: kandidat.
-/
import TreeAnalysis.RayFiniteStageCriterion
import Rootless_Global.G206MonotoneModulusScope
import LocalStar.RealTopologyBridge
import TreeAnalysis.ApartnessStrength

namespace Run2.DelayedRay


open LocalStar.Rootless

def delayedRay (p : TreeN → Bool) : RayOmega :=
  fun n => cond (p (TreeQ.findFirst p n)) n TreeN.zero

def Escapes (r : RayOmega) : Prop :=
  ∀ b : TreeN, ∃ n : TreeN, TreeN.PathLE b (r n)

theorem finite_iff_all_false (p : TreeN → Bool) :
    RayOmega.r204FiniteStage (delayedRay p) ↔ ∀ n : TreeN, p n = false := by
  constructor
  · intro h n
    obtain ⟨b, hb⟩ := (RayOmega.r204FiniteStage_iff_bounded _).mp h
    cases hn : p n with
    | false => rfl
    | true =>
      let m := TreeN.maxN b n
      have hm : p (TreeQ.findFirst p m) = true :=
        TreeR.found_of_true hn (TreeN.le_maxN_right b n)
      have hlt := hb m
      change TreeN.PathLT (cond (p (TreeQ.findFirst p m)) m TreeN.zero) b at hlt
      rw [hm] at hlt
      exact ((TreeN.not_lt_of_le (TreeN.le_maxN_left b n)) hlt).elim
  · intro h
    apply (RayOmega.r204FiniteStage_iff_bounded _).mpr
    refine ⟨TreeN.one, ?_⟩
    intro n
    change TreeN.PathLT (cond (p (TreeQ.findFirst p n)) n TreeN.zero) TreeN.one
    rw [h (TreeQ.findFirst p n)]
    exact TreeN.zero_lt_succ TreeN.zero

theorem escapes_iff_positive_test (p : TreeN → Bool) :
    Escapes (delayedRay p) ↔ ∃ n : TreeN, p n = true := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h TreeN.one
    cases hp : p (TreeQ.findFirst p n) with
    | true => exact ⟨TreeQ.findFirst p n, hp⟩
    | false =>
      change TreeN.PathLE TreeN.one (cond (p (TreeQ.findFirst p n)) n TreeN.zero) at hn
      rw [hp] at hn
      exact ((TreeN.not_lt_of_le hn) (TreeN.zero_lt_succ TreeN.zero)).elim
  · rintro ⟨n, hn⟩ b
    let m := TreeN.maxN b n
    have hm : p (TreeQ.findFirst p m) = true :=
      TreeR.found_of_true hn (TreeN.le_maxN_right b n)
    refine ⟨m, ?_⟩
    change TreeN.PathLE b (cond (p (TreeQ.findFirst p m)) m TreeN.zero)
    rw [hm]
    exact TreeN.le_maxN_left b n

theorem finite_or_escape_iff_energy_modulus (p : TreeN → Bool)
    (v : OmegaNode TreeN.zero) (c : TreeN) :
    (RayOmega.r204FiniteStage (delayedRay p) ∨ Escapes (delayedRay p)) ↔
      ∃ μ, TOField.IsModulus (omegaDelayedCutChain p v c).energy μ := by
  rw [finite_iff_all_false, escapes_iff_positive_test,
    omegaDelayedCutChain_modulus_iff_decision]
  exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

theorem finite_excluded_middle_iff_wlpo :
    (∀ p : TreeN → Bool,
      RayOmega.r204FiniteStage (delayedRay p) ∨ ¬ RayOmega.r204FiniteStage (delayedRay p)) ↔
      TreeR.WLPO := by
  constructor
  · intro h p
    rcases h p with hp | hp
    · exact Or.inl ((finite_iff_all_false p).mp hp)
    · exact Or.inr (fun ha => hp ((finite_iff_all_false p).mpr ha))
  · intro h p
    rcases h p with hp | hp
    · exact Or.inl ((finite_iff_all_false p).mpr hp)
    · exact Or.inr (fun hf => hp ((finite_iff_all_false p).mp hf))

theorem uniform_finite_or_escape_iff_lpo :
    (∀ p : TreeN → Bool,
      RayOmega.r204FiniteStage (delayedRay p) ∨ Escapes (delayedRay p)) ↔ TreeR.LPO := by
  constructor
  · intro h p
    rcases h p with hf | he
    · exact Or.inr ((finite_iff_all_false p).mp hf)
    · exact Or.inl ((escapes_iff_positive_test p).mp he)
  · intro h p
    rcases h p with he | hf
    · exact Or.inr ((escapes_iff_positive_test p).mpr he)
    · exact Or.inl ((finite_iff_all_false p).mpr hf)


/-- CO-MP, first half: on the delayed rays, "not finite ⇒ escapes" is exactly Markov's principle. -/
theorem not_finite_imp_escape_iff_markov :
    (∀ p : TreeN → Bool,
      ¬ RayOmega.r204FiniteStage (delayedRay p) → Escapes (delayedRay p)) ↔
      TreeR.MarkovPrinciple := by
  constructor
  · intro h p hnn
    apply (escapes_iff_positive_test p).mp
    apply h p
    intro hfin
    apply hnn
    intro ⟨n, hn⟩
    have hf := (finite_iff_all_false p).mp hfin n
    rw [hn] at hf
    exact Bool.noConfusion hf
  · intro hM p hnf
    apply (escapes_iff_positive_test p).mpr
    apply hM p
    intro hno
    apply hnf
    apply (finite_iff_all_false p).mpr
    intro n
    cases hpn : p n with
    | false => rfl
    | true => exact (hno ⟨n, hpn⟩).elim

end Run2.DelayedRay

namespace Run2.B07

variable {K : Type} [TOField K]


variable {K : Type} [TOField K]

/-- A single distinguishing interval-open neighbourhood detects real apartness. -/
theorem apart_iff_open_excludes (x y : TreeR K) :
    TreeR.RApart x y ↔
      ∃ U : TreeR K → Prop, (TreeR.realTopology K).IsOpen U ∧ U x ∧ ¬ U y := by
  constructor
  · intro h
    obtain ⟨U, V, hU, _, hx, hy, hd⟩ := TreeR.separate_of_apart h
    exact ⟨U, hU, hx, fun hUy => hd y hUy hy⟩
  · rintro ⟨U, hU, hx, hy⟩
    obtain ⟨a, b, hax, hxb, hab⟩ := (TreeR.isOpen_iff_intervals U).mp hU x hx
    cases TreeR.lt_cotrans y hax with
    | inr hyx => exact Or.inr hyx
    | inl hay =>
      cases TreeR.lt_cotrans y hxb with
      | inl hxy => exact Or.inl hxy
      | inr hyb => exact (hy (hab y hay hyb)).elim

/-- The interior of mere nonzeroness consists exactly of the invertible reals. -/
theorem unit_iff_interior_nonzero (x : TreeR K) :
    (∃ y, x * y = 𝟙) ↔
      ∃ U : TreeR K → Prop, (TreeR.realTopology K).IsOpen U ∧ U x ∧
        ∀ z, U z → z ≠ 𝟘 := by
  constructor
  · rintro ⟨y, hxy⟩
    obtain ⟨U, hU, hx, hzero⟩ :=
      (apart_iff_open_excludes x 𝟘).mp (TreeR.apart_of_mul_eq_one hxy)
    exact ⟨U, hU, hx, fun z hz ez => hzero (ez ▸ hz)⟩
  · rintro ⟨U, hU, hx, hsub⟩
    apply TreeR.exists_inv_of_apart
    exact (apart_iff_open_excludes x 𝟘).mpr ⟨U, hU, hx, fun hz => hsub 𝟘 hz rfl⟩

/-- Openness of the whole nonzero locus has exactly the project's Markov strength. -/
theorem punctured_line_open_iff_markov :
    (TreeR.realTopology K).IsOpen (fun x : TreeR K => x ≠ 𝟘) ↔ TreeR.MarkovPrinciple := by
  constructor
  · intro hopen
    apply (TreeR.inv_iff_markov (K := K)).mp
    intro x hx
    exact (unit_iff_interior_nonzero x).mpr
      ⟨fun z => z ≠ 𝟘, hopen, hx, fun _ hz => hz⟩
  · intro hM x hx
    have hunit := (TreeR.inv_iff_markov (K := K)).mpr hM x hx
    obtain ⟨U, hU, hxU, hsub⟩ := (unit_iff_interior_nonzero x).mp hunit
    obtain ⟨k, hk⟩ := hU x hxU
    exact ⟨k, fun z hz => hsub z (hk z hz)⟩


/-- CO-MP: openness of the punctured line is equivalent to the delayed-ray escape principle. -/
theorem punctured_line_open_iff_delayed_escape :
    (TreeR.realTopology K).IsOpen (fun x : TreeR K => x ≠ 𝟘) ↔
      ∀ p : TreeN → Bool,
        ¬ RayOmega.r204FiniteStage (Run2.DelayedRay.delayedRay p) →
          Run2.DelayedRay.Escapes (Run2.DelayedRay.delayedRay p) :=
  punctured_line_open_iff_markov.trans Run2.DelayedRay.not_finite_imp_escape_iff_markov.symm

end Run2.B07

#print axioms Run2.DelayedRay.not_finite_imp_escape_iff_markov
#print axioms Run2.B07.punctured_line_open_iff_delayed_escape
#print axioms Run2.B07.punctured_line_open_iff_markov
#print axioms Run2.DelayedRay.uniform_finite_or_escape_iff_lpo
#print axioms Run2.DelayedRay.finite_excluded_middle_iff_wlpo
