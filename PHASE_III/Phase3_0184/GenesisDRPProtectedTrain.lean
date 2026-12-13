import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "R" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize

def ffDRPStoredTrain (p : N) (g : FFLateralSite) (j : TreeN) : List (R × R) → H p
    | [] => Z p
    | a :: xs => A p (ffDRPStored p g a.1 a.2 j) (ffDRPStoredTrain p g (s (s j)) xs)

private theorem ff_drp_protected_round_zero (p : N) (g : FFLateralSite) (h : g.arity = o) (f : TreeN) :
    ffDRPProtectedRound p g f (Z p) = Z p := by
    have hh := ff_drp_protected_first_write p g h f (𝟘 : R) 𝟘
    simp only [ffDRPBank,ffDRPStored,add_zero,neg_zero,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_zero_add] at hh
    exact hh

theorem ff_drp_protected_train_advance (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f j : TreeN) (xs : List (R × R)) :
    ffDRPProtectedRound p g f (ffDRPStoredTrain p g (s (s j)) xs) =
      ffDRPStoredTrain p g (s (s (s (s j)))) xs := by
    induction xs generalizing j with
    | nil => exact ff_drp_protected_round_zero p g h f
    | cons a xs ih =>
      change ffDRPProtectedRound p g f (A p (ffDRPStored p g a.1 a.2 (s (s j)))
        (ffDRPStoredTrain p g (s (s (s (s j)))) xs)) =
        A p (ffDRPStored p g a.1 a.2 (s (s (s (s j)))))
          (ffDRPStoredTrain p g (s (s (s (s (s (s j)))))) xs)
      rw [ff_drp_protected_round_add,ff_drp_protected_retains p g h,ih (s (s j))]

theorem ff_drp_protected_train_write (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a d : R) (xs : List (R × R)) :
    ffDRPProtectedRound p g f (A p (ffDRPBank p g o [a+d,a + -d])
      (ffDRPStoredTrain p g (s (s o)) xs)) = ffDRPStoredTrain p g (s (s o)) ((a,d) :: xs) := by
    change ffDRPProtectedRound p g f (A p (ffDRPBank p g o [a+d,a + -d])
      (ffDRPStoredTrain p g (s (s o)) xs)) =
        A p (ffDRPStored p g a d (s (s o))) (ffDRPStoredTrain p g (s (s (s (s o)))) xs)
    rw [ff_drp_protected_round_add,ff_drp_protected_first_write p g h,
      ff_drp_protected_train_advance p g h]

theorem ff_drp_register_energy_origin_ambiguous (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a d : R) (j : TreeN) (b : Bool) :
    E p (P p (ffDRPRegisterCut g b) (ffDRPProtectedRound p g f (ffDRPBank p g o [a+d,a + -d]))) =
    E p (P p (ffDRPRegisterCut g b) (ffDRPProtectedRound p g f (ffDRPStored p g a d (s (s j))))) := by
    rw [ff_drp_protected_first_write p g h,ff_drp_protected_retains p g h]
    cases b
    · exact (ff_drp_protected_fixed_energy p g a d (s (s o))).1.trans
        (ff_drp_protected_fixed_energy p g a d (s (s (s (s j))))).1.symm
    · exact (ff_drp_protected_fixed_energy p g a d (s (s o))).2.trans
        (ff_drp_protected_fixed_energy p g a d (s (s (s (s j))))).2.symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffDRPStoredTrain
#print axioms LocalStar.Rootless.ff_drp_protected_train_advance
#print axioms LocalStar.Rootless.ff_drp_protected_train_write
#print axioms LocalStar.Rootless.ff_drp_register_energy_origin_ambiguous
