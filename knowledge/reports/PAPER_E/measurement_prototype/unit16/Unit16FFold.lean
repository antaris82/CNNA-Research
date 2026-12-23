import Unit16FCopy
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Cascade
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)

local notation "T" => (𝟙+𝟙:F)
local notation "lt" => TreeN.PathLT
local notation "num" => TreeR.natR (K := QStar)

open CNNA.PaperEUnit.Transport (both both_iso cascade_iso)

def swapFirstTwo (n : TreeN) (x : Bank p (s (s n))) : Bank p (s (s n)) :=
  ((x.1.1,x.2.1),(x.1.2,x.2.2))

theorem swap_iso (n : TreeN) :
    Iso p (s (s n)) (swapFirstTwo p n) (swapFirstTwo p n) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun x y => ?_⟩
  exact Transport.join_shuffle (form p n x.1.1 y.1.1) (form p n x.2.1 y.2.1)
    (form p n x.1.2 y.1.2) (form p n x.2.2 y.2.2)

def fold : (d : TreeN) → (Bank p (s u) → Bank p (s u)) →
    Bank p (s (s d)) → Bank p (s (s d))
  | [],op => op
  | _::d,op => swapFirstTwo p (s d) ∘ both p (s (s d)) (fold d op) ∘ swapFirstTwo p (s d)

theorem fold_iso (d : TreeN) {op back : Bank p (s u) → Bank p (s u)}
    (h : Iso p (s u) op back) : Iso p (s (s d)) (fold p d op) (fold p d back) := by
  induction d with
  | nil => exact h
  | cons i d ih =>
    cases i
    have he := cascade_iso (swap_iso p (s d)) (cascade_iso (both_iso p ih) (swap_iso p (s d)))
    exact he

theorem scale_dark (n : TreeN) (x : Bank p n) : scale p (𝟘,𝟘) n x = vac p n := by
  induction n with
  | nil =>
    change externalScalar p (𝟘,𝟘) x = (Z p,Z p)
    simp only [externalScalar,r169Frame,neg_zero,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_zero_add]
  | cons i n ih => exact Prod.ext (ih x.1) (ih x.2)

theorem iso_dark {n : TreeN} {op back : Bank p n → Bank p n}
    (h : Iso p n op back) : op (vac p n) = vac p n := by
  have he := h.scalar (𝟘,𝟘) (vac p n)
  rwa [scale_dark,scale_dark] at he

theorem fold_pad (d : TreeN) {op back : Bank p (s u) → Bank p (s u)}
    (h : Iso p (s u) op back) (x : Bank p (s u)) :
    fold p d op (pad p d x) = pad p d (op x) := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    cases i
    change swapFirstTwo p (s d)
      (fold p d op (pad p d x),fold p d op (vac p (s (s d)))) = _
    rw [ih,iso_dark p (fold_iso p d h)]
    rfl

end CNNA.PaperEUnit.Cascade
