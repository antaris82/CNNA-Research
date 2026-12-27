import LateQuarter
import StarTriangle
import Phase3_0239.CL237ProspectiveConflict
import Phase3_0266.StabilityMargins

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (small_error trim)
open CNNA.RadiativeStability (dist dist_sq read_bound read_positive read_negative)

namespace CNNA.WordTransport

local notation "o" => TreeN.zero
local notation "F" => TreeR QStar
local notation "δ" => (eps : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "E" => omegaHaarCompletion_energy p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => StarResonance.childMirror p o TreeN.one
local notation "T" => first p
local notation "S" => second p i
local notation "X" => StarTriangle.a p i
local notation "Y" => StarTriangle.b p i
local notation "Z" => StarTriangle.c p i
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def coarse (x : H) : List Bool → H
    | [] => x
    | false::w => T (coarse x w)
    | true::w => S (coarse x w)

theorem commute (w : List Bool) (x : H) :
    coarse p i (T x) w = T (coarse p i x w) ∧ coarse p i (S x) w = S (coarse p i x w) := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons h w ih =>
        cases h
        · rw [coarse,coarse,coarse,ih.1,ih.2]
          exact ⟨rfl,(competition p i _).1⟩
        · rw [coarse,coarse,coarse,ih.1,ih.2]
          exact ⟨(competition p i _).1.symm,rfl⟩

theorem coarse_twice (w : List Bool) (x : H) : coarse p i (coarse p i x w) w = x := by
    induction w with
    | nil => rfl
    | cons h w ih =>
        cases h
        · rw [coarse,coarse,(commute p i w _).1,first_square,ih]
        · rw [coarse,coarse,(commute p i w _).2,second_square,ih]

theorem no_coarse_cycle (w : List Bool) :
    ¬ (coarse p i X w = Y ∧ coarse p i Y w = Z) := by
    rintro ⟨h,g⟩
    have e := coarse_twice p i w X
    rw [h,g] at e
    exact (StarTriangle.distinct_axes p i).2.1 e.symm

theorem no_scalar_model {α : Type} (f g : α → α) (h : ∀ x, f (g x) = g (f x))
    (encode : H → α) (decode : α → F)
    (hu : ∀ x, encode (U x) = f (encode x)) (hj : ∀ x, encode (J x) = g (encode x)) :
    ¬ ∀ x, decode (encode x) = Interleave.reading p i x := by
    intro ht
    apply StarTriangle.order_visible p i
    rw [← ht,← ht,hu,hj,hj,hu,h]

theorem no_cayley (r q : r173RotationCoord)
    (encode : H → r173RotationCoord) (decode : r173RotationCoord → F)
    (hu : ∀ x, encode (U x) = r173RotationMul r (encode x))
    (hj : ∀ x, encode (J x) = r173RotationMul q (encode x)) :
    ¬ ∀ x, decode (encode x) = Interleave.reading p i x := by
    apply no_scalar_model p i (r173RotationMul r) (r173RotationMul q) _ encode decode hu hj
    intro z
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm r q,r173Rotation_mul_assoc]

local notation "run" => Alternate.execute p i

theorem word_pair (w : List Bool) (x y : H) : B (run x w) (run y w) = B x y := by
    induction w with
    | nil => rfl
    | cons h w ih =>
        cases h
        · exact (StrictChoice.upper_pair p _ _).trans ih
        · exact (StrictChoice.lower_pair p i _ _).trans ih

variable (c : Site)
def read (flow : H → TreeN → H) (r x : H) (n : TreeN) (w : List Bool) := B r (Alternate.execute p i (flow x n) w)



theorem uniform_word (flow : H → TreeN → H)
    (hg : ∀ x y n, E (D (flow x n) (flow y n)) = E (D x y)) (x : H) (k : TreeN) :
    ∃ m, ∀ d, m ≤ₚ d → ∀ (n : TreeN) (w : List Bool),
    E (D (Alternate.execute p i (flow x n) w) (Alternate.execute p i (flow (trim p c x d) n) w)) ≤ ofQ (δ k) := by
    obtain ⟨m,hm⟩ := small_error p c x k
    refine ⟨m,fun d hd n w => ?_⟩
    have he : E (D (flow x n) (flow (trim p c x d) n)) = E (D x (trim p c x d)) :=
        hg x _ n
    rw [IsometricLimit.distance p (fun y => Alternate.execute p i y w) (word_pair p i w),he]
    exact hm d hd

theorem certified (flow : H → TreeN → H)
    (hg : ∀ x y n, E (D (flow x n) (flow y n)) = E (D x y)) (x r : H) (hr : B r r = 𝟙) (d n : TreeN) (w : List Bool) (t : F) :
    let e := dist p x (trim p c x d)
    let l := read p i flow r x n w
    let j := read p i flow r (trim p c x d) n w
    (t+e < l → t < j) ∧ (l+e < -t → j < -t) := by
    have h := read_bound p r (Alternate.execute p i (flow x n) w) (Alternate.execute p i (flow (trim p c x d) n) w) hr
    have he : E (D (flow x n) (flow (trim p c x d) n)) = E (D x (trim p c x d)) :=
        hg x _ n
    have hd : dist p (Alternate.execute p i (flow x n) w) (Alternate.execute p i (flow (trim p c x d) n) w) = dist p x (trim p c x d) := by
        unfold RadiativeStability.dist r85D_energyNorm
        rw [IsometricLimit.distance p (fun y => Alternate.execute p i y w) (word_pair p i w),he]
    rw [hd] at h
    exact ⟨read_positive _ _ _ t h,read_negative _ _ _ t h⟩

theorem same_world (flow : H → TreeN → H)
    (hg : ∀ x y n, E (D (flow x n) (flow y n)) = E (D x y)) (j : TreeN) :
    ∃ x : H, (¬ InletTail.stable p c j x) ∧
      (∀ k, ∃ m, ∀ d, m ≤ₚ d → ∀ (n : TreeN) (w : List Bool),
       E (D (Alternate.execute p i (flow x n) w) (Alternate.execute p i (flow (trim p c x d) n) w)) ≤ ofQ (δ k)) := by
    obtain ⟨x,_,_,_,_,h,_⟩ := LateQuarter.fixed_world p c j
    exact ⟨x,h,uniform_word p i c flow hg x⟩

end CNNA.WordTransport
