import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy

def ffEWRegisterHistory (p : N) (g : FFLateralSite) (f : TreeN)
    (x : H p) : Bool → TreeN → F :=
  fun b n => E p (P p (ffDRPRegisterCut g b)
    (cnnaMemory_iter p (ffDRPProtectedRound p g f) n x))

theorem ff_ew_register_history_equal (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (d : Bool) :
    ffEWRegisterHistory p g f (ffDRPRegisterGenuine p g d) =
      ffEWRegisterHistory p g f (ffDRPRegisterPrecursor p g d) := by
  funext b n
  exact ff_drp_register_all_energy_histories_match p g h f b d n

theorem ff_ew_lag_not_history_factor (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (d : Bool) (n : TreeN)
    (hsep : (-𝟙 : F) ≠ 𝟙) :
    ¬ ∃ predict : (Bool → TreeN → F) → F,
      ∀ x : H p, predict (ffEWRegisterHistory p g f x) =
        ffDRPRegisterLag p g f d
          (cnnaMemory_iter p (ffDRPProtectedRound p g f) (TreeN.succ n) x) := by
  intro hex
  obtain ⟨predict,hpredict⟩ := hex
  let x := ffDRPRegisterGenuine p g d
  let y := ffDRPRegisterPrecursor p g d
  have he := ff_ew_register_history_equal p g h f d
  have hh := (hpredict x).symm.trans ((congrArg predict he).trans (hpredict y))
  have hl := ff_drp_register_same_energy_different_lag p g h f d d n
  dsimp only at hl
  change ffDRPRegisterLag p g f d
    (cnnaMemory_iter p (ffDRPProtectedRound p g f) (TreeN.succ n)
      (ffDRPRegisterGenuine p g d)) =
    ffDRPRegisterLag p g f d
    (cnnaMemory_iter p (ffDRPProtectedRound p g f) (TreeN.succ n)
      (ffDRPRegisterPrecursor p g d)) at hh
  rw [hl.2.1,hl.2.2] at hh
  exact hsep hh.symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_register_history_equal
#print axioms LocalStar.Rootless.ff_ew_lag_not_history_factor
