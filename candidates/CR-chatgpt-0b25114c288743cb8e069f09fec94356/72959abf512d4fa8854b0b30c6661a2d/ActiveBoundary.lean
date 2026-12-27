import ActiveDensity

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

theorem curve_blind (x : H) (s : F) :
    leftPower p i (A x (L s Y)) = leftPower p i x := by
    have hu := StrictChoice.upper_pair p
    rw [leftPower,EdgeLift.maps_add p U hu,EdgeLift.maps_scale p U hu,M_add,
        scale_mean,(separation p i).2,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]
    rfl

theorem resolve_other (x : H) (s : F) (hs : 𝟘 < s) :
    valid p i x 𝟘 [false] ∨ valid p i (A x (L s Y)) 𝟘 [true] ∨
    valid p i (A x (L (-s) Y)) 𝟘 [true] := by
    rw [(winning p i _).1,(winning p i _).2,(winning p i _).2,
        curve_blind,curve_blind,side_curve,side_curve,neg_mul,mul_neg,neg_neg,
        neg_mul,← neg_add]
    exact one_side _ _ _ _ (TreeR.mul_pos (TreeR.mul_pos hs hs) (signal_lower p i))

theorem bias (x : H) (h : critical p i x) (b : Bool) :
    ∃ r : H, observable p i r ∧ ∀ s : F, 𝟘 < s →
        ∃ t, abs t = s ∧ valid p i (A x (L t r)) 𝟘 [b] := by
    have g := (deadlock p i x).mp h
    cases b
    · refine ⟨X,upper_observed p i,?_⟩
      intro s hs
      have e := SComplex.absR_of_nonneg (TreeR.le_of_lt hs)
      rcases resolve p i x s hs with t|t|t
      · exact False.elim (g.2 t)
      · exact ⟨s,e,t⟩
      · exact ⟨-s,(SComplex.absR_neg _).trans e,t⟩
    · refine ⟨Y,lower_observed p i,?_⟩
      intro s hs
      have e := SComplex.absR_of_nonneg (TreeR.le_of_lt hs)
      rcases resolve_other p i x s hs with t|t|t
      · exact False.elim (g.1 t)
      · exact ⟨s,e,t⟩
      · exact ⟨-s,(SComplex.absR_neg _).trans e,t⟩

theorem bifurcate (x : H) (hx : observable p i x) (w : List Bool) (hw : valid p i x 𝟘 w)
    (hc : critical p i (run x w)) (d : F) (hd : 𝟘 < d) (b : Bool) :
    ∃ y : H, dist p x y < d ∧ observable p i y ∧ valid p i y 𝟘 (b::w) := by
    obtain ⟨u,hu,ht⟩ := bias p i _ hc b
    obtain ⟨r,hr,he⟩ := pullback p i w u hu
    obtain ⟨j,hj⟩ := perturb p i x r w hw
    obtain ⟨n,hn,g⟩ := tiny p x r d hd j
    have h := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) n)
    rw [ofQ_zero] at h
    obtain ⟨t,hs,hv⟩ := ht _ h
    refine ⟨_,g _ hs,inside p i x r hx hr t,?_⟩
    have ha := hj n hn t hs
    have hb : valid p i (run (A x (L t r)) w) 𝟘 [b] := by
        rw [displaced,he]
        exact hv
    cases b <;> exact ⟨ha,hb.2⟩

theorem boundary (x : H) (hx : observable p i x) (w : List Bool) (hw : valid p i x 𝟘 w)
    (hc : critical p i (run x w)) (d : F) (hd : 𝟘 < d) (b : Bool) (n : TreeN) :
    ∃ (y : H) (v : List Bool), v.length = n.length ∧ dist p x y < d ∧
        observable p i y ∧ valid p i y 𝟘 (v ++ (b::w)) := by
    obtain ⟨z,hz,ho,hs⟩ := bifurcate p i x hx w hw hc d hd b
    obtain ⟨hm,hg⟩ := allowance _ _ hz
    obtain ⟨y,v,hv,ht,hy,hw'⟩ := dense_horizons p i z ho _ hs _ hm n
    exact ⟨y,v,hv,TreeR.lt_of_le_of_lt (RadiativeStability.dist_triangle p x z y) (hg _ ht),hy,hw'⟩

end CNNA.ActiveResponse
