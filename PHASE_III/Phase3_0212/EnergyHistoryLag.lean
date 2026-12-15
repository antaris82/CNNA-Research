import Phase3_0184.GenesisDRPProtectedBridge
-- CL-92 (claim 081e924926c64561877073143c4eb8a2): accepted candidate EnergyHistoryLag.lean, body verbatim.

/-!
CL-92 (Paper E, EW-C3). The complete two-register energy history of the protected
rounds does not determine the signed lag. Adopted from the ChatGPT staging draft
`knowledge/reports/PAPER_E_CANDIDATES/2026-12-14/TemporalHistoryDraft.lean`; the
separation `-1 ≠ 1` is proved natively instead of being assumed.
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy

/-- The complete register-energy history: projected energy in register `b` after `n`
protected rounds. -/
def ffEWRegisterHistory (p : N) (g : FFLateralSite) (f : TreeN)
    (x : H p) : Bool → TreeN → F :=
  fun b n => E p (P p (ffDRPRegisterCut g b)
    (cnnaMemory_iter p (ffDRPProtectedRound p g f) n x))

/-- Native scalar separation in the completed reals over `QStar`. -/
theorem ff_ew_neg_one_ne_one : (-𝟙 : F) ≠ 𝟙 := by
  intro h
  rw [← TreeR.ofQ_one, ← TreeR.ofQ_neg] at h
  have hq := TreeR.ofQ_injective h
  have h2 : (𝟘 : QStar) < 𝟙 + 𝟙 := by
    have h1 := TOField.add_lt_add_right 𝟙 (TOField.zero_lt_one (K := QStar))
    rw [zero_add] at h1
    exact TOField.lt_trans TOField.zero_lt_one h1
  have h0 : (𝟙 : QStar) + 𝟙 = 𝟘 := by
    calc (𝟙 : QStar) + 𝟙 = 𝟙 + -𝟙 := by rw [hq]
      _ = 𝟘 := add_neg_cancel _
  rw [h0] at h2
  exact TOField.lt_irrefl _ h2

/-- The genuine and precursor witnesses have identical complete energy histories,
including the initial reads. -/
theorem ff_ew_register_history_equal (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (d : Bool) :
    ffEWRegisterHistory p g f (ffDRPRegisterGenuine p g d) =
      ffEWRegisterHistory p g f (ffDRPRegisterPrecursor p g d) := by
  funext b n
  exact ff_drp_register_all_energy_histories_match p g h f b d n

/-- At every successor horizon the two witnesses have signed lags `1` and `-1`. -/
theorem ff_ew_register_history_lags (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (d : Bool) (n : TreeN) :
    ffDRPRegisterLag p g f d
        (cnnaMemory_iter p (ffDRPProtectedRound p g f) (TreeN.succ n)
          (ffDRPRegisterGenuine p g d)) = 𝟙 ∧
      ffDRPRegisterLag p g f d
        (cnnaMemory_iter p (ffDRPProtectedRound p g f) (TreeN.succ n)
          (ffDRPRegisterPrecursor p g d)) = -𝟙 :=
  (ff_drp_register_same_energy_different_lag p g h f d d n).2

/-- No function of the complete register-energy history returns the actual signed lag
for all inputs, at any successor horizon. No separation hypothesis is assumed. -/
theorem ff_ew_lag_not_history_factor (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (d : Bool) (n : TreeN) :
    ¬ ∃ predict : (Bool → TreeN → F) → F,
      ∀ x : H p, predict (ffEWRegisterHistory p g f x) =
        ffDRPRegisterLag p g f d
          (cnnaMemory_iter p (ffDRPProtectedRound p g f) (TreeN.succ n) x) := by
  intro ⟨predict, hpredict⟩
  have he := ff_ew_register_history_equal p g h f d
  have hh := (hpredict (ffDRPRegisterGenuine p g d)).symm.trans
    ((congrArg predict he).trans (hpredict (ffDRPRegisterPrecursor p g d)))
  obtain ⟨hg, hp⟩ := ff_ew_register_history_lags p g h f d n
  rw [hg, hp] at hh
  exact ff_ew_neg_one_ne_one hh.symm

end LocalStar.Rootless
