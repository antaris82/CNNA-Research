import ActiveFork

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

local notation "Y" => branchSignal p i

theorem self_dist (x : H) : dist p x x = 𝟘 :=
    (r85D_energyNorm_zero_iff p _).mpr ((omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl)

theorem tiny (x r : H) (d : F) (hd : 𝟘 < d) (j : TreeN) :
    ∃ n, TreeN.PathLE j n ∧ ∀ s : F, abs s = ofQ (δ n) → dist p x (A x (L s r)) < d := by
    obtain ⟨l,hl⟩ := small_product _ _ (r85D_energyNorm_nonneg p r) hd
    refine ⟨TreeN.maxN j l,TreeN.le_maxN_left _ _,?_⟩
    intro s hs
    rw [shift_distance,hs,mul_comm]
    exact TreeR.lt_of_le_of_lt (TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p r)
        (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_right j l)))) hl

theorem step_near (x : H) (hx : observable p i x) (w : List Bool) (hw : valid p i x 𝟘 w)
    (d : F) (hd : 𝟘 < d) :
    ∃ (y : H) (b : Bool), dist p x y < d ∧ observable p i y ∧ valid p i y 𝟘 (b::w) := by
    obtain ⟨r,hr,he⟩ := pullback p i w X (upper_observed p i)
    obtain ⟨j,hj⟩ := extend_small p i x hx w hw r hr he
    obtain ⟨n,hn,g⟩ := tiny p x r d hd j
    obtain ⟨y,b,hy,hv,hz⟩ := hj n hn
    refine ⟨y,b,?_,hy,hv⟩
    have e := TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) n)
    rw [ofQ_zero] at e
    have t := SComplex.absR_of_nonneg e
    rcases hz with h|h|h
    · rwa [h,self_dist]
    · rw [h]
      exact g _ t
    · rw [h]
      exact g _ ((SComplex.absR_neg _).trans t)

theorem allowance (a d : F) (h : a < d) :
    𝟘 < d + -a ∧ ∀ b : F, b < d + -a → a + b < d := by
    have e := TreeR.add_lt_add_right (-a) h
    rw [add_neg_cancel] at e
    refine ⟨e,?_⟩
    intro b hb
    have g := TreeR.add_lt_add_right a hb
    rwa [add_assoc,neg_add_cancel,add_zero,add_comm b a] at g

theorem dense_horizons (x : H) (hx : observable p i x) (w : List Bool) (hw : valid p i x 𝟘 w)
    (d : F) (hd : 𝟘 < d) (n : TreeN) :
    ∃ (y : H) (v : List Bool), v.length = n.length ∧ dist p x y < d ∧
        observable p i y ∧ valid p i y 𝟘 (v ++ w) := by
    induction n with
    | nil => exact ⟨x,[],rfl,by rwa [self_dist],hx,hw⟩
    | cons a n ih =>
        obtain ⟨y,v,he,ht,hy,hv⟩ := ih
        obtain ⟨hm,hg⟩ := allowance _ _ ht
        obtain ⟨z,b,hz,ho,hs⟩ := step_near p i y hy _ hv _ hm
        exact ⟨z,b::v,by rw [List.length_cons,List.length_cons,he],
            TreeR.lt_of_le_of_lt (RadiativeStability.dist_triangle p x y z) (hg _ hz),ho,hs⟩

end CNNA.ActiveResponse
