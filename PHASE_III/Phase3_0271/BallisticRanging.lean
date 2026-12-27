import Phase3_0271.FrontDistance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.PaperEFront CNNA.PaperFNativeSampling
namespace CNNA.DotBallisticRanging

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "rad" => TreeZ.absN
local notation "Zₙ" => TreeZ.ofN

theorem first_iff_ballistic {p : N} {c : Site} {T R : H p → H p}
    (hh : Native p c U U T R) (q : C) (hq₁ : q.1 ≠ 𝟘) (hq₂ : q.2 ≠ 𝟘)
    (j i : TreeZ) (n : TreeN) :
    First p c (travel T (atom p c j q)) i n ↔ n = rad (i+ -j) := by
    have hu : U.1 ≠ 𝟘 := by
        change (𝟙 : F) ≠ 𝟘
        intro h
        have hp := TreeR.zero_lt_one (K := QStar)
        rw [h] at hp
        exact TreeR.lt_irrefl _ hp
    have hm : r173RotationMul U q = q := by
        rw [r173Rotation_mul_comm,r173Rotation_mul_one]
    have he : j+(i+ -j) = i := by rw [← add_assoc,add_comm j i,add_assoc,add_neg_cancel,add_zero]
    have h : First p c (travel T (atom p c j q)) i (rad (i+ -j)) := by
        cases TreeZ.sign (i+ -j) with
        | zero he' =>
            rw [he',add_zero] at he
            rw [he',← TreeZ.ofN_zero,TreeZ.absN_ofN,← he]
            constructor
            · intro k hk
              exact False.elim (TreeN.not_lt_of_le (.zero_le k) hk)
            · change cell p c (atom p c j q) j ≠ czero
              rw [atom_same]
              intro hq
              exact hq₁ (congrArg Prod.fst hq)
        | pos a he' =>
            rw [he'] at he
            rw [he',TreeZ.absN_ofN,← he]
            apply right_first hh _ _ _ (TreeN.zero_lt_succ _) hu hu
            rw [hm]
            exact hq₁
        | neg a he' =>
            rw [he'] at he
            rw [he',TreeZ.absN_neg,TreeZ.absN_ofN,← he]
            apply left_first hh _ _ _ (TreeN.zero_lt_succ _) hu hu
            rw [hm]
            exact hq₂
    exact ⟨fun hn => first_unique hn h,fun hn => hn.symm ▸ h⟩

theorem calibration_and_transport (p : N) (c : Site) :
    ∃ T R : H p → H p, Native p c U U T R ∧
    (∀ q : C, q.1 ≠ 𝟘 → q.2 ≠ 𝟘 → ∀ (j i : TreeZ) (n : TreeN),
        First p c (travel T (atom p c j q)) i n ↔ n = rad (i+ -j)) ∧
    (∀ (x : H p) (j : TreeZ) (n : TreeN), cell p c (travel T x n) j =
        ((cell p c x (j+ -Zₙ n)).1,(cell p c x (j+Zₙ n)).2)) := by
    obtain ⟨T,R,h,ht⟩ := ballistic_exists p c
    exact ⟨T,R,h,fun q hq₁ hq₂ => first_iff_ballistic h q hq₁ hq₂,ht⟩

end CNNA.DotBallisticRanging
