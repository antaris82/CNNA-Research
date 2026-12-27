import Phase3_0271.DetectorPairTap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap

namespace CNNA.PaperECapture

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "S" => ffPairedLateralStep
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable (p : N) (c : Site)

def read (i : Bool) (a : TreeN) (x : H p) :=
  B p x (ffLateralOut p (if i then c.g.first else c.g.second) (s a))

theorem mode_fixed (g : FFLateralSite) (e : Child (r248Arity g.arity))
    (ho : e.idx ≠ g.out.idx) (hi : e.idx ≠ g.inlet.idx) (a : TreeN) :
    ffLateralLimit p g false (mode p g e a) = mode p g e a := by
  have he := ff_lateral_other_cut_fixed p g false e ho hi (mode p g e a)
  have hw : omegaHaarCompletion_reminimize p (ffBufferRead g.node g.arity e)
      (mode p g e a) = mode p g e a := ff_buffer_read_same p g.node g.arity e a
  rwa [hw] at he

theorem lanes_fixed (i : TreeZ) :
    S p c.g (right p c i) = right p c i ∧ S p c.g (left p c i) = left p c i := by
  unfold ffPairedLateralStep right left
  rw [mode_fixed p _ _ c.ko c.ki,mode_fixed p _ _ c.fo c.fi]
  exact ⟨mode_fixed p c.g.second c.k c.lo c.li _,mode_fixed p c.g.second c.l c.so c.si _⟩

theorem tap_fixed (j k : TreeZ) (x : H p)
    (hj : B p x (right p c j) = 𝟘) (hk : B p x (left p c k) = 𝟘)
    (hr : B p x (recR p c) = 𝟘) (hl : B p x (recL p c) = 𝟘) :
    tap p c j k x = x := by
  unfold tap tapR tapL
  rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ _ hj hr,
      r174AmbientRotation_fixed_of_orthogonal p _ _ _ _ hk hl]

theorem ports_fixed (j k i : TreeZ) :
    (i ≠ j → tap p c j k (right p c i) = right p c i) ∧
    (i ≠ k → tap p c j k (left p c i) = left p c i) := by
  have eR := recR_dark p c i
  have eL := recL_dark p c i
  unfold cell probe at eR eL
  rw [add_zero] at eR eL
  constructor
  · intro h
    refine tap_fixed p c j k _ (right_off p c h) (rl p c i k) ?_ ?_
    · exact (omegaHaarCompletion_pair_comm _ _ _).trans (congrArg Prod.fst eR)
    · exact (omegaHaarCompletion_pair_comm _ _ _).trans (congrArg Prod.fst eL)
  · intro h
    refine tap_fixed p c j k _ (lr p c i j) (left_off p c h) ?_ ?_
    · exact (omegaHaarCompletion_pair_comm _ _ _).trans (congrArg Prod.snd eR)
    · exact (omegaHaarCompletion_pair_comm _ _ _).trans (congrArg Prod.snd eL)

def Off (T W : H p → H p) (j k : TreeZ) : Prop :=
  ∀ x i, (i ≠ j → B p (W x) (right p c i) = B p (T x) (right p c i)) ∧
         (i ≠ k → B p (W x) (left p c i) = B p (T x) (left p c i))

theorem off (T : H p → H p) (j k : TreeZ) :
    Off p c T (recordStep p c T j k) j k := by
  intro x i
  have h (w : H p) (ha : S p c.g w = w) (hb : tap p c j k w = w) :
      B p (recordStep p c T j k x) w = B p (T x) w := by
    have e : B p (recordStep p c T j k x) (S p c.g (tap p c j k w)) = B p (T x) w := by
      unfold recordStep ffPairedLateralStep
      rw [ff_lateral_limit_pair,ff_lateral_limit_pair,tap_pair]
    rwa [hb,ha] at e
  exact ⟨fun ne => h _ (lanes_fixed p c i).1 ((ports_fixed p c j k i).1 ne),
         fun ne => h _ (lanes_fixed p c i).2 ((ports_fixed p c j k i).2 ne)⟩

private theorem next (b : TreeN) : Z (s b) = Z b+𝟙 := by
  rw [← TreeZ.ofN_one,← TreeZ.ofN_add,show TreeN.one = s o from rfl,TreeN.add_succ,TreeN.add_zero]

private theorem distinct (j k : TreeZ) (b : TreeN) :
    j+ -Z (s b) ≠ j ∧ k+Z (s b) ≠ k := by
  have h : Z (s b) ≠ 𝟘 := by
    intro he
    rw [← TreeZ.ofN_zero] at he
    exact TreeN.succ_ne_zero b (TreeZ.ofN_injective he)
  constructor
  · intro he
    have hn := CRing.add_left_cancel (he.trans (CSR.add_zero _).symm)
    have hh := congrArg Neg.neg hn
    rw [neg_neg,neg_zero] at hh
    exact h hh
  · intro he
    exact h (CRing.add_left_cancel (he.trans (CSR.add_zero _).symm))

variable {p c} {T R : H p → H p} (hh : Native p c U U T R)
include hh

theorem ballistic_step (x : H p) (j k : TreeZ) :
    B p (T x) (right p c j) = B p x (right p c (j+ -𝟙)) ∧
    B p (T x) (left p c k) = B p x (left p c (k+𝟙)) := by
  have r := congrArg Prod.fst (transport hh x j TreeN.one)
  have l := congrArg Prod.snd (transport hh x k TreeN.one)
  simp only [cell,probe,TreeZ.ofN_one,add_zero] at r l
  exact ⟨r,l⟩

theorem incoming {W : H p → H p} {j k : TreeZ} (h : Off p c T W j k) (x : H p) (t b : TreeN) :
    let y := T (travel W x t)
    let z := travel T x (s t)
    B p y (right p c (j+ -Z b)) = B p z (right p c (j+ -Z b)) ∧
    B p y (left p c (k+Z b)) = B p z (left p c (k+Z b)) := by
  induction t generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons u t ih =>
    cases u
    dsimp only
    have d := distinct j k b
    have r := (h (travel W x t) _).1 d.1
    have l := (h (travel W x t) _).2 d.2
    have g := ih (s b)
    dsimp only at g
    rw [next,neg_add,← add_assoc,← add_assoc] at g
    rw [next,neg_add,← add_assoc] at r
    rw [next,← add_assoc] at l
    have v := ballistic_step hh (W (travel W x t)) (j+ -Z b) (k+Z b)
    have w := ballistic_step hh (travel T x (s t)) (j+ -Z b) (k+Z b)
    exact ⟨v.1.trans (r.trans (g.1.trans w.1.symm)),v.2.trans (l.trans (g.2.trans w.2.symm))⟩

theorem history (j k : TreeZ) (x : H p) (t a : TreeN) :
    let y := travel (recordStep p c T j k) x (s t+a)
    read p c true a y = (cell p c (travel T x (s t)) j).1 ∧
    read p c false a y = (cell p c (travel T x (s t)) k).2 := by
  have e := incoming hh (off p c T j k) x t o
  simp only [TreeZ.ofN_zero,neg_zero,add_zero] at e
  have v := protected_capture_history hh r173Rotation_one_unit r173Rotation_one_unit j k x t a
  simp only [cell,probe,add_zero]
  exact ⟨v.1.trans e.1,v.2.trans e.2⟩

end CNNA.PaperECapture
