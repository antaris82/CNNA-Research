import ActiveExtension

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

theorem preserve_test (x : H) (hx : observable p i x) (w u v : List Bool)
    (hw : valid p i x 𝟘 w) (hu : valid p i (run x u) 𝟘 v) :
    ∃ (y : H) (b : Bool), observable p i y ∧ valid p i y 𝟘 (b::w) ∧
        valid p i (run y u) 𝟘 v := by
    obtain ⟨r,hr,he⟩ := pullback p i w X (upper_observed p i)
    obtain ⟨j,hj⟩ := extend_small p i x hx w hw r hr he
    obtain ⟨l,hl⟩ := perturb p i (run x u) (run r u) v hu
    let n := TreeN.maxN j l
    obtain ⟨y,b,hy,hv,hz⟩ := hj n (TreeN.le_maxN_left _ _)
    have h := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) n)
    rw [ofQ_zero] at h
    have g := SComplex.absR_of_nonneg (TreeR.le_of_lt h)
    refine ⟨y,b,hy,hv,?_⟩
    rcases hz with e|e|e
    · rwa [e]
    · rw [e,displaced]
      exact hl n (TreeN.le_maxN_right _ _) _ g
    · rw [e,displaced]
      exact hl n (TreeN.le_maxN_right _ _) _ ((SComplex.absR_neg _).trans g)

theorem side_curve (x : H) (s : F) :
    rightPower p i (A x (L s Y)) = rightPower p i x + s*s*rightPower p i Y +
        (s*B (M (V x)) (M (V Y)) + s*B (M (V x)) (M (V Y))) := by
    have hv := StrictChoice.lower_pair p i
    rw [rightPower,EdgeLift.maps_add p V hv,EdgeLift.maps_scale p V hv,M_add,
        scale_mean,quadratic]
    rfl

theorem side_sign (x : H) (s : F) (hs : 𝟘 < s) :
    ∃ t, abs t = s ∧ 𝟘 < rightPower p i (A x (L t Y)) := by
    have h : 𝟘 < s*s*rightPower p i Y := TreeR.mul_pos (TreeR.mul_pos hs hs) (signal_lower p i)
    have g := SComplex.absR_of_nonneg (TreeR.le_of_lt hs)
    have e := one_side (rightPower p i x) 𝟘 _
        (s*B (M (V x)) (M (V Y)) + s*B (M (V x)) (M (V Y))) h
    rcases e with q|q|q
    · exact False.elim (TreeR.not_lt_of_le (omegaHaarCompletion_energy_nonneg p _) q)
    · exact ⟨s,g,by rw [side_curve];exact q⟩
    · refine ⟨-s,(SComplex.absR_neg _).trans g,?_⟩
      rw [side_curve,neg_mul,mul_neg,neg_neg,neg_mul,← neg_add]
      exact q

theorem setup (x y : H) (hx : M x = Z) (hy : M y = Z) (he : run y [false,false] = y)
    (t : F) (hv : 𝟘 < rightPower p i (A (run x [false,false]) (L t y))) :
    valid p i (run (A x (L t y)) [false,false]) 𝟘 [true] := by
    have hg : M (U (run (A x (L t y)) [false,false])) = Z := by
        change M (T (A x (L t y))) = Z
        rw [RetainedClock.first_read,M_add,scale_mean,hx,hy,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_add_zero]
    apply (winning p i _).2.mpr
    rw [leftPower,hg,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
    rw [displaced,he]
    exact hv

theorem poised :
    ∃ x : H, observable p i x ∧ valid p i x 𝟘 [false] ∧
        valid p i (run x [false,false]) 𝟘 [true] := by
    have hw : valid p i X 𝟘 [false] :=
        (rule p i X []).1.mpr ⟨True.intro,(opposite p i).1⟩
    obtain ⟨j,hj⟩ := perturb p i X Y [false] hw
    have h := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) j)
    rw [ofQ_zero] at h
    obtain ⟨t,ht,hv⟩ := side_sign p i (run X [false,false]) _ h
    have he : run Y [false,false] = Y := first_residual p (branchDelta p i)
    have g := setup p i X Y (upper_now p i) (lower_now p i) he t hv
    exact ⟨A X (L t Y),inside p i X Y (upper_observed p i) (lower_observed p i) t,
        hj j (TreeN.le_refl j) t ht,g⟩

theorem strict_switch :
    ∃ x : H, observable p i x ∧ (valid p i x 𝟘 [true,false] ∨ valid p i x 𝟘 [true,false,false]) := by
    obtain ⟨x,hx,hw,hv⟩ := poised p i
    obtain ⟨y,b,hy,hu,ht⟩ := preserve_test p i x hx _ _ _ hw hv
    refine ⟨y,hy,?_⟩
    cases b
    · exact Or.inr ⟨hu,ht.2⟩
    · exact Or.inl hu

end CNNA.ActiveResponse
