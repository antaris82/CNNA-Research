import PreloadedBank

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
open CNNA.PaperETracking CNNA.DotSameInstrumentMix
namespace CNNA.PaperEAncillary

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "Y" => CNNA.PaperEActivation.drive
local notation "num" => (TreeR.natR : TreeN → F)

variable {p : N} {c : Site} {W T R : H p → H p}
  {q : C} {n a b : TreeN} {z j k : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}
local notation "J" => c109Half

def tape (p : N) (g : FFLateralSite) (K : F) (y : TreeN → F) (xs : List (H p)) :
    TreeN → List (H p)
  | [] => xs
  | _::t => fresh p g P K (y (s t)) (tape p g K y xs t) :: shift p g (tape p g K y xs t)

def initial (p : N) (g : FFLateralSite) (x : H p) (xs : Bool → List (H p)) (r : TreeN) :
    Bench p := ⟨x, xs, supply p g r⟩

def observe (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (q : C) (n : TreeN) (z : TreeZ) (xs : Bool → List (H p)) (t r : TreeN) :=
  travel (step p c g W K) (initial p g (launchAt p c q n z) xs (t+r)) t

theorem tape_depth (K : F) (y : TreeN → F) (xs : List (H p)) (t : TreeN) :
    depth p (tape p g K y xs t) = t + depth p xs := by
  have hm (l : List (H p)) : depth p (shift p g l) = depth p l := by
    induction l with
    | nil => rfl
    | cons v l ih => exact congrArg s ih
  induction t with
  | nil => rfl
  | cons d t ih =>
    cases d
    exact congrArg s ((hm _).trans ih)

theorem replay (hh : Native p c U U T R) (j k : TreeZ) (K : F) (q : C)
    (n : TreeN) (z : TreeZ) (xs : Bool → List (H p)) (t r : TreeN) :
    let V := recordStep p c T j k
    let x := launchAt p c q n z
    observe p c g V K q n z xs t r =
      ⟨travel V x t, fun i => tape p g K (Y p c V x i) (xs i) t, supply p g r⟩ := by
  dsimp only [observe]
  induction t generalizing r with
  | nil => rfl
  | cons d t ih =>
    cases d
    rw [show (UnitChild.only :: t : TreeN) = s t from rfl, TreeN.succ_add, ← TreeN.add_succ]
    change step p c g (recordStep p c T j k) K
      (travel _ (initial p g (launchAt p c q n z) xs (t+s r)) t) = _
    rw [ih]
    simp only [CNNA.PaperEActivation.step, tape_depth]
    let V := recordStep p c T j k
    let x := launchAt p c q n z
    have hb (i : Bool) : bank p c i (V (travel V x t)) o (s (t+depth p (xs i))) =
        Y p c V x i (s t) := padded_bank hh j k q n z i (s t) (depth p (xs i))
    dsimp only [V,x] at hb
    simp only [hb]
    rfl

variable {xs : List (H p)} {y : TreeN → F}

theorem tape_live (h : liveTape p g xs) (K : F) (y : TreeN → F) (t : TreeN) :
    liveTape p g (tape p g K y xs t) := by
  induction t with
  | nil => exact h
  | cons d t ih =>
    cases d
    exact ⟨contact_span p g K _ (.ready trivial) (fun _ => Or.inl trivial),(live_shift p g ih).1⟩

theorem tape_update (h : liveTape p g xs) (K : F) (y : TreeN → F) (t : TreeN) :
    mass p g (tape p g K y xs (s t)) =
      yield (K*(y (s t) + -((mass p g (tape p g K y xs t)+𝟙)*P))) + mass p g (tape p g K y xs t) := by
  change lamp p g (fresh p g P K (y (s t)) (tape p g K y xs t)) +
    mass p g (shift p g (tape p g K y xs t)) = _
  rw [(live_shift p g (tape_live g h K y t)).2,CNNA.PaperEActivation.fresh,fresh_lamp]

theorem mass_pos_or_zero (xs : List (H p)) : 𝟘 ≤ mass p g xs := by
  induction xs with
  | nil => exact TreeR.le_refl _
  | cons v vs ih => exact c109_add_nonneg (omegaHaarCompletion_energy_nonneg p _) ih

private theorem update_below {m r x : F} (hk : 𝟘 ≤ K) (hr : 𝟘 ≤ r) (ha : m ≤ x+r) :
    yield (K*(x+ -(m+P)))*P + m ≤ x + r := by
  apply TreeR.le_of_not_lt
  intro hn
  have hpos : (𝟘:F) ≤ x+ -(m+P) := by
    apply TreeR.le_of_not_lt
    intro hneg
    have hu := TreeR.mul_le_mul_of_nonneg_left hk (TreeR.le_of_lt hneg)
    rw [mul_zero] at hu
    rw [yield_zero hu,zero_mul,zero_add] at hn
    exact TreeR.not_lt_of_le ha hn
  have hp := TreeR.le_of_lt price_pos
  have hl := yield_within hk hp (c109_add_nonneg hp hpos)
  have alg : P + (x + -(m + P)) = x + -m := by
    rw [neg_add,← add_assoc x (-m) (-P),add_left_comm P (x + -m) (-P),add_neg_cancel,add_zero]
  rw [alg] at hl
  have he := TreeR.add_le_add_right m hl
  rw [add_assoc x,neg_add_cancel,add_zero] at he
  have hu := TreeR.add_le_add_left x hr
  rw [add_zero] at hu
  exact TreeR.not_lt_of_le (TreeR.le_trans he hu) hn

theorem tracking_with_tape (h : liveTape p g xs) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (h0 : y o = 𝟘) (hi : ∀ t, y t ≤ y (s t) ∧ y (s t) ≤ y t + P) (t : TreeN) :
    let m := mass p g (tape p g K y xs t)
    m * P ≤ y t + mass p g xs * P ∧ y t ≤ m * P + P := by
  have hp := TreeR.le_of_lt price_pos
  have hr := prod_nonneg (mass_pos_or_zero g xs) hp
  dsimp only
  induction t with
  | nil =>
    change mass p g xs * P ≤ y o + mass p g xs * P ∧ y o ≤ mass p g xs * P + P
    rw [h0,zero_add]
    exact ⟨TreeR.le_refl _,c109_add_nonneg hr hp⟩
  | cons d t ih =>
    cases d
    rw [show (UnitChild.only::t : TreeN) = s t from rfl, tape_update g h,right_distrib,
      right_distrib,one_mul]
    refine ⟨update_below hk hr (TreeR.le_trans ih.1 (TreeR.add_le_add_right _ (hi t).1)),?_⟩
    let m := mass p g (tape p g K y xs t)*P
    have hx : y (s t) + -(m + P) ≤ P := by
      have u := TreeR.le_trans (hi t).2 (TreeR.add_le_add_right P ih.2)
      have v := TreeR.add_le_add_right (-(m + P)) u
      rw [add_right_comm,add_neg_cancel,zero_add] at v
      exact v
    have w := yield_covers hk hp hg hx
    have v := TreeR.add_le_add_right (m + P) w
    rwa [add_assoc (y (s t)),neg_add_cancel,add_zero,← add_assoc] at v

end CNNA.PaperEAncillary
