import ActiveHorizon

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

open CNNA.PreferenceMargin CNNA.UniformFoil
open CNNA.RadiativeStability (dist)
local notation "N" => r85D_energyNorm p
local notation "δ" => (eps : TreeN → QStar)
local notation "abs" => SComplex.absR
local notation "X" => rootSignal p i

theorem buffer (x : H) (u : F) (hu : 𝟘 ≤ u) (w : List Bool) (hw : valid p i x 𝟘 w) :
    ∃ j, ∀ n, TreeN.PathLE j n → valid p i x (u * ofQ (δ n)) w := by
    have small (v : F) (hv : 𝟘 < v) : ∃ j, ∀ n, TreeN.PathLE j n → u * ofQ (δ n) < v := by
        obtain ⟨j,hj⟩ := small_product u v hu hv
        exact ⟨j,fun _ hn => TreeR.lt_of_le_of_lt (TreeR.mul_le_mul_of_nonneg_left hu
            (TreeR.ofQ_le_ofQ (eps_le_eps hn))) hj⟩
    induction w with
    | nil => exact ⟨o,fun _ _ => True.intro⟩
    | cons b w ih =>
        obtain ⟨j,hj⟩ := ih (suffix p i x w b hw)
        cases b
        · obtain ⟨l,hl⟩ := small _ hw.2
          exact ⟨TreeN.maxN j l,fun n h => ⟨hj n (TreeN.le_of_maxN_le_left h),
              hl n (TreeN.le_of_maxN_le_right h)⟩⟩
        · have g := TreeR.add_lt_add_right (-(value p i (run x w))) hw.2
          rw [add_zero,add_neg_cancel,zero_add] at g
          obtain ⟨l,hl⟩ := small _ g
          refine ⟨TreeN.maxN j l,fun n h => ⟨hj n (TreeN.le_of_maxN_le_left h),?_⟩⟩
          have e := TreeR.add_lt_add_right (value p i (run x w)) (hl n (TreeN.le_of_maxN_le_right h))
          rwa [add_comm,neg_add_cancel] at e

theorem shift_distance (x r : H) (s : F) :
    dist p x (A x (L s r)) = abs s * N r := by
    have e : D x (A x (L s r)) = L (-s) r := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            neg_add,← add_assoc,add_neg_cancel,zero_add,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,neg_mul]
    change N (D x (A x (L s r))) = _
    rw [e,r85D_energyNorm_scale,SComplex.absR_neg]

def envelope (x r : H) := N x + (N x + N r)

theorem shift_bound (x r : H) (s : F) (h : abs s ≤ 𝟙) :
    margin p x (A x (L s r)) ≤ ((envelope p x r + envelope p x r) * N r) * abs s := by
    have hz := r85D_energyNorm_nonneg p r
    have e := TreeR.mul_le_mul_of_nonneg_left hz h
    rw [mul_one,mul_comm] at e
    have g := r85D_energyNorm_triangle p x (L s r)
    rw [r85D_energyNorm_scale] at g
    have hh := TreeR.add_le_add_left (N x) (TreeR.le_trans g (TreeR.add_le_add_left (N x) e))
    have ht := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p (D x (A x (L s r))))
        (TreeR.add_le_add hh hh)
    change dist p x (A x (L s r)) * _ ≤ dist p x (A x (L s r)) * _ at ht
    rw [mul_comm,mul_comm (dist p x (A x (L s r)))] at ht
    rw [margin,bound,← right_distrib]
    apply TreeR.le_trans ht
    rw [shift_distance,mul_comm (abs s),← mul_assoc]
    exact TreeR.le_refl _

theorem relax (x : H) (s t : F) (h : s ≤ t) (w : List Bool)
    (hw : valid p i x t w) : valid p i x s w := by
    induction w with
    | nil => exact True.intro
    | cons b w ih =>
        cases b
        · exact ⟨ih hw.1,TreeR.lt_of_le_of_lt h hw.2⟩
        · exact ⟨ih hw.1,TreeR.lt_of_le_of_lt (TreeR.add_le_add_left _ h) hw.2⟩

theorem perturb (x r : H) (w : List Bool) (hw : valid p i x 𝟘 w) :
    ∃ j, ∀ n, TreeN.PathLE j n → ∀ s : F, abs s = ofQ (δ n) →
        valid p i (A x (L s r)) 𝟘 w := by
    have a := r85D_energyNorm_nonneg p x
    have b := r85D_energyNorm_nonneg p r
    have c := TreeR.add_le_add a (TreeR.add_le_add a b)
    rw [zero_add,zero_add] at c
    have d := TreeR.add_le_add c c
    rw [zero_add] at d
    obtain ⟨j,hj⟩ := buffer p i x _ (r84C_mul_nonneg d b) w hw
    refine ⟨j,?_⟩
    intro n hn s hs
    have g := TreeR.ofQ_le_ofQ (eps_le_one (K := QStar) n)
    rw [ofQ_one,← hs] at g
    apply transport
    have he := shift_bound p x r s g
    rw [hs] at he
    exact relax p i x _ _ he w (hj n hn)

end CNNA.ActiveResponse
