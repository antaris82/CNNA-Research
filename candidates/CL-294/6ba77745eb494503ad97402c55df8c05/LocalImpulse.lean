import OmegaCellTreeN

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.OmegaCellTreeN CNNA.TreeCellCoordinates
namespace CNNA.LocalImpulse

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "G" => r173RotationUnit
local notation "U" => r173RotationOne
local notation "rad" => TreeZ.absN
local infix:50 " ≤ₚ " => TreeN.PathLE

variable (p : N) (c : CNNA.SixArm.Site)

def kick (k : TreeZ) (u : C) (x : H p) : H p := gate p c (-𝟙) u k x

theorem bond_cells (k : TreeZ) (x : H p) :
        probe p c (-𝟙) x k = ((cell p c x k).1,(cell p c x (k+ -𝟙)).2) := by
    apply Prod.ext
    · rfl
    · change B p x (left p c (k+ -𝟙)) = B p x (left p c ((k+ -𝟙)+𝟘))
      rw [CSR.add_zero]

theorem kick_local (k : TreeZ) (u : C) (x : H p) :
        ((cell p c (kick p c k u x) k).1,(cell p c (kick p c k u x) (k+ -𝟙)).2) =
        r173RotationMul u ((cell p c x k).1,(cell p c x (k+ -𝟙)).2) := by
    rw [← bond_cells,← bond_cells,kick,gate_same]

theorem kick_unaffected (k i : TreeZ) (u : C) (hu : G u) (x : H p)
        (hr : i ≠ k) (hl : i ≠ k+ -𝟙) :
        cell p c (kick p c k u x) i = cell p c x i := by
    have hq : i+𝟙 ≠ k := by
        intro e
        apply hl
        rw [← e,next_prev]
    have h₁ := congrArg Prod.fst (gate_off p c (-𝟙) u hu hr x)
    have h₂ := congrArg Prod.snd (gate_off p c (-𝟙) u hu hq x)
    rw [bond_cells,bond_cells,next_prev] at h₂
    exact Prod.ext h₁ h₂

theorem kick_support (J : TreeN) (k : TreeZ) (u : C) (hu : G u) (x : H p)
        (hs : supported J (cell p c x)) (hR : rad k ≤ₚ J) (hL : rad (k+ -𝟙) ≤ₚ J) :
        supported J (cell p c (kick p c k u x)) := by
    intro j h
    have hr : j ≠ k := fun e => TreeN.not_lt_of_le hR (e ▸ h)
    have hl : j ≠ k+ -𝟙 := fun e => TreeN.not_lt_of_le hL (e ▸ h)
    rw [kick_unaffected p c k j u hu x hr hl,hs j h]

theorem observed_after_kick (J T n : TreeN) (k : TreeZ) (u z : C)
        (hu : G u) (hz : G z) (x : H p)
        (hs : supported J (cell p c x)) (hR : rad k ≤ₚ J) (hL : rad (k+ -𝟙) ≤ₚ J)
        (hn : n ≤ₚ T) :
        let y := kick p c k u x
        let q := orbit p c (J+T) z U y n
        cell p c q = lattice z U (cell p c y) n ∧
        supported (J+n) (cell p c q) ∧ B p q q = B p x x := by
    dsimp only
    obtain ⟨h₁,h₂⟩ := whole_orbit p c J T z U hz r173Rotation_one_unit _
        (kick_support p c J k u hu x hs hR hL) n hn
    refine ⟨h₁,h₂,?_⟩
    rw [orbit_pair p c _ _ _ hz r173Rotation_one_unit,kick,gate_pair p c _ _ hu]

end CNNA.LocalImpulse
