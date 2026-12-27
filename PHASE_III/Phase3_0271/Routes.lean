import Phase3_0271.FrontDistance
import Phase3_0271.Fold

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "Z" => TreeZ
local notation "zN" => TreeZ.ofN
local notation "num" => (TreeR.natR : TreeN → F)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "U" => r173RotationOne
local infix:50 " ≼ " => TreeZ.LE

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)

def paths (T : H p → H p) (j : Z) := travel T (atom p c j U)

def Routes (T : H p → H p) (m d : TreeN) : Prop :=
  let a := -zN (m+d)
  let b := zN (m+d)
  First p c (paths p c T 𝟘) a (m+d) ∧ First p c (paths p c T 𝟘) b (m+d) ∧
  First p c (paths p c T (-zN d)) a m ∧ First p c (paths p c T (-zN d)) b ((m+d)+d)

theorem routes (b : TreeN) :
    ∃ T R : H p → H p, Native p c (coin b) (coin b) T R ∧
    ∀ m d, TreeN.PathLT o m → Routes p c T m d := by
  obtain ⟨T,R,h,hs⟩ := native_exists p c b
  refine ⟨T,R,h,?_⟩
  intro m d hm
  have ha := TreeN.add_pos_left d hm
  obtain ⟨u,v⟩ := hs 𝟘 _ _ ha ha
  obtain ⟨w,z⟩ := hs (-zN d) _ _ (TreeN.add_pos_left d ha) hm
  rw [zero_add] at u v
  rw [TreeZ.ofN_add,add_comm (zN (m+d)),← add_assoc,neg_add_cancel,zero_add] at w
  rw [add_comm (-zN d),← neg_add,← TreeZ.ofN_add] at z
  exact ⟨v,u,z,w⟩

def Fixed (f : Z → F) (d : TreeN) := Causal f ∧ f (-zN d) = f 𝟘
def baseline (f : Z → F) (n : TreeN) := f (zN n) + -f (-zN n)

theorem shorter {f : Z → F} {d : TreeN} (h : Fixed f d) (m : TreeN) :
    baseline f (m+d) ≤ num m + num (m+d) := by
  have h₁ := (h.1 _ _ (TreeZ.neg_le_neg (TreeZ.ofN_le_ofN (TreeN.le_add_left d m)))).2
  have h₂ := (h.1 _ _ (zpos (m+d))).2
  rw [h.2,emb_neg,emb_neg,neg_neg,← natR_eq_ofZR,← natR_eq_ofZR,natR_add,
    add_comm (num m),← add_assoc,neg_add_cancel,zero_add] at h₁
  rw [emb_zero,neg_zero,add_zero,← natR_eq_ofZR] at h₂
  have t := TreeR.add_le_add h₁ h₂
  rw [add_comm (f (zN (m+d))),add_add_add_comm,add_neg_cancel,zero_add,add_comm (-f _)] at t
  exact t

theorem site_line (f : Z → F) (j : Z) {n k : TreeN} (h : TreeN.PathLT n k)
    (L : Lorentz) (z : V) :
    let point := fun i => frame L z (line (f j) (num i))
    interval (point n) (point k) = (num k + -num n)*(num k + -num n) ∧
    𝟘 < interval (point n) (point k) :=
  worldline _ _ _ (cast_lt h) L z

def pairAt (f : Z → F) (n a b : TreeN) (u v : F) (L : Lorentz) (z : V) : F :=
  interval (frame L z (line (f (-zN n)) (u + num a)))
    (frame L z (line (f (zN n)) (v + num b)))

theorem offsets (m d : TreeN) (u v : F) :
    (v + num (m+d)) + -(u + num (m+d)) = v + -u ∧
    (v + num ((m+d)+d)) + -(u + num m) = (v + -u)+(num d+num d) := by
  constructor
  · rw [neg_add,add_add_add_comm,add_neg_cancel,add_zero]
  · rw [neg_add,add_add_add_comm,natR_add,natR_add,add_assoc (num m),
      add_comm (num m),add_assoc _ (num m),add_neg_cancel,add_zero]

theorem signs {f : Z → F} {m d : TreeN} {u v e : F}
    (he : 𝟘 ≤ e) (lo : -e ≤ v + -u) (hi : v + -u ≤ e)
    (near : e < baseline f (m+d)) (far : baseline f (m+d)+e < num d+num d)
    (L : Lorentz) (z : V) :
    pairAt f (m+d) (m+d) (m+d) u v L z < 𝟘 ∧
    𝟘 < pairAt f (m+d) m ((m+d)+d) u v L z := by
  unfold pairAt
  rw [covariance,covariance]
  obtain ⟨p₁,p₂⟩ := offsets m d u v
  refine ⟨spacelike ?_ ?_,timelike (TreeR.lt_of_le_of_lt he near) ?_⟩
  · rw [p₁]
    exact TreeR.lt_of_lt_of_le (flip near) lo
  · rw [p₁]
    exact TreeR.lt_of_le_of_lt hi near
  · rw [p₂,add_comm (v + -u)]
    have t := TreeR.add_lt_add_right (-e) far
    rw [add_assoc,add_neg_cancel,add_zero] at t
    exact TreeR.lt_of_lt_of_le t (TreeR.add_le_add_left _ lo)

theorem experiment (b : TreeN) :
    ∃ T R : H p → H p, Native p c (coin b) (coin b) T R ∧
    ∀ (m d : TreeN) (f : Z → F) (u v e : F), TreeN.PathLT o m → Fixed f d →
    𝟘 ≤ e → -e ≤ v + -u → v + -u ≤ e →
    e < baseline f (m+d) → baseline f (m+d)+e < num d+num d →
    Routes p c T m d ∧ baseline f (m+d) ≤ num m + num (m+d) ∧
    ∀ (L : Lorentz) (z : V),
    pairAt f (m+d) (m+d) (m+d) u v L z < 𝟘 ∧
    𝟘 < pairAt f (m+d) m ((m+d)+d) u v L z := by
  obtain ⟨T,R,h,t⟩ := routes p c b
  exact ⟨T,R,h,fun m d _ _ _ _ hm hf he lo hi near far =>
    ⟨t m d hm,shorter hf m,signs he lo hi near far⟩⟩

end CNNA.PaperESpace
