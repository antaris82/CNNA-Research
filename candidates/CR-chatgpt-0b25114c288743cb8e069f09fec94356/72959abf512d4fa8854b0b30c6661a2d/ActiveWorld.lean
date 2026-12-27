import ActiveBoundary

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

def preserved (x y : H) :=
    ∀ z, common p i z ∨ dark z → B z y = B z x

theorem variation (x r : H) (hr : observable p i r) (s : F) :
    preserved p i x (A x (L s r)) := by
    intro z hz
    have e : B z r = 𝟘 := Or.elim hz (hr.1 z) (hr.2 z)
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,e,mul_zero,add_zero]

theorem loaded (x : H) (w : List Bool) (hw : valid p i x 𝟘 w)
    (hc : critical p i (run x w)) (d : F) (hd : 𝟘 < d) (b : Bool) :
    ∃ y : H, dist p x y < d ∧ (∀ v, preserved p i (run x v) (run y v)) ∧
        valid p i y 𝟘 (b::w) := by
    obtain ⟨u,hu,ht⟩ := bias p i _ hc b
    obtain ⟨r,hr,he⟩ := pullback p i w u hu
    obtain ⟨j,hj⟩ := perturb p i x r w hw
    obtain ⟨n,hn,g⟩ := tiny p x r d hd j
    have h := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) n)
    rw [ofQ_zero] at h
    obtain ⟨t,hs,hv⟩ := ht _ h
    refine ⟨_,g _ hs,?_,?_⟩
    · intro v
      rw [displaced]
      exact variation p i _ _ (observable_word p i r hr v) t
    · have ha := hj n hn t hs
      have hb : valid p i (run (A x (L t r)) w) 𝟘 [b] := by
          rw [displaced,he]
          exact hv
      cases b <;> exact ⟨ha,hb.2⟩

theorem no_stable_decision (x : H) (w : List Bool) (hw : valid p i x 𝟘 w)
    (hc : critical p i (run x w)) :
    ¬ ∃ (d : F) (a : Bool), 𝟘 < d ∧ ∀ (y : H) (b : Bool),
        dist p x y < d → (∀ v, preserved p i (run x v) (run y v)) →
        valid p i y 𝟘 (b::w) → b = a := by
    rintro ⟨d,a,hd,h⟩
    obtain ⟨u,hu,fu,gu⟩ := loaded p i x w hw hc d hd false
    obtain ⟨v,hv,fv,gv⟩ := loaded p i x w hw hc d hd true
    have e := (h u false hu fu gu).trans (h v true hv fv gv).symm
    cases e

theorem full_step (x : H) (w : List Bool) (hw : valid p i x 𝟘 w) (d : F) (hd : 𝟘 < d) :
    ∃ (y : H) (b : Bool), dist p x y < d ∧ (∀ v, preserved p i (run x v) (run y v)) ∧
        valid p i y 𝟘 (b::w) := by
    obtain ⟨r,hr,he⟩ := pullback p i w X (upper_observed p i)
    obtain ⟨j,hj⟩ := perturb p i x r w hw
    obtain ⟨n,hn,g⟩ := tiny p x r d hd j
    have h := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) n)
    rw [ofQ_zero] at h
    have t (s : F) (hs : abs s = ofQ (δ n)) (ht : valid p i (A (run x w) (L s X)) 𝟘 [false]) :
        (∀ v, preserved p i (run x v) (run (A x (L s r)) v)) ∧
        valid p i (A x (L s r)) 𝟘 (false::w) := by
        constructor
        · intro v
          rw [displaced]
          exact variation p i _ _ (observable_word p i r hr v) s
        · refine ⟨hj n hn s hs,?_⟩
          rw [displaced,he]
          exact ht.2
    have e := SComplex.absR_of_nonneg (TreeR.le_of_lt h)
    rcases resolve p i (run x w) _ h with q|q|q
    · exact ⟨x,true,by rwa [self_dist],fun _ _ _ => rfl,⟨hw,q.2⟩⟩
    · exact ⟨_,false,g _ e,t _ e q⟩
    · have f := (SComplex.absR_neg _).trans e
      exact ⟨_,false,g _ f,t _ f q⟩

theorem full_density (x : H) (w : List Bool) (hw : valid p i x 𝟘 w)
    (d : F) (hd : 𝟘 < d) (n : TreeN) :
    ∃ (y : H) (v : List Bool), v.length = n.length ∧ dist p x y < d ∧
        (∀ u, preserved p i (run x u) (run y u)) ∧ valid p i y 𝟘 (v ++ w) := by
    induction n with
    | nil => exact ⟨x,[],rfl,by rwa [self_dist],fun _ _ _ => rfl,hw⟩
    | cons a n ih =>
        obtain ⟨y,v,he,ht,hy,hv⟩ := ih
        obtain ⟨hm,hg⟩ := allowance _ _ ht
        obtain ⟨z,b,hz,ho,hs⟩ := full_step p i y _ hv _ hm
        exact ⟨z,b::v,by rw [List.length_cons,List.length_cons,he],
            TreeR.lt_of_le_of_lt (RadiativeStability.dist_triangle p x y z) (hg _ hz),
            fun u r hr => (ho u r hr).trans (hy u r hr),hs⟩

theorem full_boundary (x : H) (w : List Bool) (hw : valid p i x 𝟘 w)
    (hc : critical p i (run x w)) (d : F) (hd : 𝟘 < d) (b : Bool) (n : TreeN) :
    ∃ (y : H) (v : List Bool), v.length = n.length ∧ dist p x y < d ∧
        (∀ u, preserved p i (run x u) (run y u)) ∧ valid p i y 𝟘 (v ++ (b::w)) := by
    obtain ⟨z,hz,ho,hs⟩ := loaded p i x w hw hc d hd b
    obtain ⟨hm,hg⟩ := allowance _ _ hz
    obtain ⟨y,v,hv,ht,hy,hw'⟩ := full_density p i z _ hs _ hm n
    exact ⟨y,v,hv,TreeR.lt_of_le_of_lt (RadiativeStability.dist_triangle p x z y) (hg _ ht),
        fun u r hr => (hy u r hr).trans (ho u r hr),hw'⟩

end CNNA.ActiveResponse
