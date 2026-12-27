import ActiveEcho
import JoinedTriangles

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.ContrastMemory
open CNNA.CriticalHistory

namespace CNNA.ActiveResponse

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
local notation "I" => Child (r248Arity o)
variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Z" => omegaHaarCompletion_zero p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "L" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "dark" => Alternate.Dark p i
set_option maxHeartbeats 520000
set_option maxRecDepth 4096

open LocalStar.Rootless.StarCompression LocalStar.Rootless.StarResonance
local notation "mirror" => childMirror p o k

theorem cycle_diff (f : H → H) (h : ∀ a b, f (D a b) = D (f a) (f b))
    (x : H) (e : f (f (f x)) = x) :
    f (f (f (D (f x) (f (f x))))) = D (f x) (f (f x)) := by
    rw [h,h,h,e]

theorem stable_raw (x : H) (hu : U (U (U x)) = x) (hv : V (V (V x)) = x) : Stable p i x :=
    ⟨hu,hv⟩

theorem upper_stable : Stable p i (D (U R) (U (U R))) := by
    have hu := Interleave.fixed_first p i
    unfold first triple at hu
    have hv := StarTriangle.child_cycle p i
    unfold StarTriangle.a at hv
    exact stable_raw p i (D (U R) (U (U R))) (cycle_diff p U (Alternate.w_diff p) R hu) hv

theorem mirror_of_shared (x : H) (h : E0 p x = x) : mirror x = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold E0 at h
    rw [child_read,h,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem lower_reverse : mirror (V Q) = V (V Q) := by
    have e := RetainedClock.shared_reverse p i (V (V Q))
    have h : V (V (V Q)) = Q := ReverseRead.positive p i
    rw [h,mirror_of_shared p Q (ReverseRead.on_shared p i)] at e
    exact (congrArg (childMirror p o k) e).trans (StarTriangle.mirror_twice p _)

theorem kernel_upper (x : H) (h : star p o k x = Z) : U (U (U x)) = x :=
    StarSupport.fixes_kernel p o k (TreeN.zero_lt_succ _) StarSampling.binary_triple (first_static p) x h

theorem lower_stable : Stable p i (D (V Q) (V (V Q))) := by
    have h := ReverseRead.positive p i
    unfold second triple at h
    refine stable_raw p i (D (V Q) (V (V Q))) (kernel_upper p _ ?_)
        (cycle_diff p V (Alternate.v_diff p i) Q h)
    apply omegaHaarCompletion_pair_ext p
    intro w
    have hw : mirror (star p o k w) = star p o k w := mirror_of_shared p _ (star_idem p o k w)
    rw [← star_pair,omegaHaarCompletion_pair_difference_right,
        ← lower_reverse p i,← child_self,hw,add_neg_cancel,omegaHaarCompletion_pair_zero_right]

theorem first_residual (x : H) : U (U (D (T x) x)) = D (T x) x :=
    StarSupport.residual_square p o k (first_static p) x

theorem second_residual (x : H) : V (V (D (S x) x)) = D (S x) x := by
    let u := v p i
    let m := StarSampling.seven
    let r := omegaHaarCompletion_rebase p u
    let t := omegaHaarCompletion_rebase u p
    have hh : D (S x) x = t (StarSupport.residual u k m (r x)) := by
        unfold t r StarSupport.residual
        rw [omegaHaarCompletion_rebase_difference,omegaHaarCompletion_rebase_comp,
            omegaHaarCompletion_rebase_id,second,second_rebase]
        rfl
    have h (y : OmegaHaarNamedEnergyCompletion u) : V (t y) = t (turn u k m y) := by
        unfold W1 t u
        rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
    rw [hh,h,h,StarSupport.residual_square u k m
        (ParentReturn.parent_return u k m one_seven StarSampling.ternary_nine)]

theorem upper_blind (x : H) : M (U (D (T x) x)) = Z := by
    let y := D (T x) x
    have h : T y = U y := congrArg U (first_residual p x)
    change M (U y) = Z
    rw [← h,RetainedClock.first_read]
    exact (Alternate.dark_iff p i _ _).mpr (RetainedClock.first_read p i x)

theorem lower_blind (x : H) : M (V (D (S x) x)) = Z := by
    let y := D (S x) x
    have h : S y = V y := congrArg V (second_residual p i x)
    change M (V y) = Z
    rw [← h,RetainedClock.second_read]
    exact (Alternate.dark_iff p i _ _).mpr (RetainedClock.second_read p i x)

end CNNA.ActiveResponse
