import OrbitQuarter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.StarResonance LocalStar.Rootless.Interleave

namespace CNNA.StarTriangle

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => childMirror p o k
local notation "R" => lost p i
local notation "L" => reading p i
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

local notation "X" => a p i
local notation "Y" => b p i
local notation "T" => c p i
local notation "A" => omegaHaarCompletion_add p
local notation "S" => omegaHaarCompletion_scale p
local notation "r" => HaarScreen.root

theorem root_nonzero : r ≠ 𝟘 := by
    intro he
    have g := HaarScreen.normalized
    rw [he,zero_mul,zero_mul] at g
    exact TreeR.lt_irrefl _ (g ▸ (TreeR.zero_lt_one (K := QStar)))

theorem product_active {u v : F} (hu : u ≠ 𝟘) (hv : v ≠ 𝟘) : u * v ≠ 𝟘 := by
    intro h
    apply hv
    apply TreeR.mul_left_cancel_of_ne hu
    rw [h,mul_zero]

theorem negative_active {u : F} (hu : u ≠ 𝟘) : -u ≠ 𝟘 := by
    intro h
    have e := congrArg Neg.neg h
    rw [neg_neg,neg_zero] at e
    exact hu e

theorem twice_active {u : F} (hu : u ≠ 𝟘) : u + u ≠ 𝟘 := by
    rw [← omegaRealTwo_mul_eq_add]
    exact product_active two_ne hu

def skew (w : H → H) (x : H) := S r (D (w x) (w (w (w (w (w x))))))

theorem skew_pair (w : H → H) (hw : ∀ x y, B (w x) (w y) = B x y)
    (hs : ∀ x, w (w (w (w (w (w x))))) = x) (x y : H) :
    B x (skew p w y) = -(B (skew p w x) y) := by
    have e (u v : H) : B u (w v) = B (w (w (w (w (w u))))) v := by
        have g := hw (w (w (w (w (w u))))) v
        rwa [hs] at g
    rw [skew,skew,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
        e x y,omegaHaarCompletion_pair_comm p x,← e y x,omegaHaarCompletion_pair_comm p y,
        ← mul_neg,neg_add,neg_neg,add_comm]

local notation "K" => skew p U
local notation "M" => skew p V
local notation "C" => phase p V X

theorem upper_skew (x y : H) : B x (K y) = -(B (K x) y) :=
    skew_pair p U (StrictChoice.upper_pair p) (first_square p) x y

theorem lower_skew (x y : H) : B x (M y) = -(B (M x) y) :=
    skew_pair p V (StrictChoice.lower_pair p i) (second_square p i) x y

theorem child_agree : M X = C := by
    rw [skew,child_cycle,phase]

theorem parent_agree : K X = phase p U X := by
    obtain ⟨h,g,j⟩ := rotate p i
    rw [skew,h,g,j,h,g,phase,h,g]

theorem upper_read (z : H) : B R (K z) = -(r * B X z) := by
    rw [upper_skew,skew,cycle,omegaHaarCompletion_pair_scale_left]
    rfl

theorem child_flip_read (z : H) : B R (V z) = -(B R z) := by
    have h := StrictChoice.lower_pair p i R z
    rw [Interleave.flip,omegaHaarCompletion_pair_neg_left] at h
    have g := congrArg Neg.neg h
    rwa [neg_neg] at g

theorem lower_read (z : H) : B R (M z) = 𝟘 := by
    rw [skew,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right]
    simp only [child_flip_read,neg_neg,neg_add_cancel,mul_zero]

theorem no_quarter : M (M Y) ≠ G Y := by
    intro h
    have he := lower_read p i (M Y)
    rw [h,omegaHaarCompletion_pair_neg_right,(signed_axis p i).2.1,neg_neg] at he
    exact (signed_axis p i).2.2 he

theorem skew_defect :
    B R (K (M C)) = r * B C C ∧ B R (M (K C)) = 𝟘 ∧ r * B C C ≠ 𝟘 := by
    refine ⟨?_,lower_read p i _,product_active root_nonzero (fun he =>
        active_child p i ((omegaHaarCompletion_pair_definite p _).mp he))⟩
    rw [upper_read,lower_skew,child_agree,mul_neg,neg_neg]

theorem skew_order : K (M C) ≠ M (K C) ∧ K (M C) ≠ G (M (K C)) := by
    obtain ⟨h,g,j⟩ := skew_defect p i
    constructor
    · intro he
      rw [he,g] at h
      exact j h.symm
    · intro he
      rw [he,omegaHaarCompletion_pair_neg_right,g,neg_zero] at h
      exact j h.symm

end CNNA.StarTriangle
