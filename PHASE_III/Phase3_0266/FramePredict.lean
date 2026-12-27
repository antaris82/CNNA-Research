import Phase3_0266.Res17Delay
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.Res17Time
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pulse)
open LocalStar.Rootless.ClockGeometry
open LocalStar.Rootless.ResponseDynamics
open LocalStar.Rootless.PaperG.Dynamics

namespace CNNA.FramePredict

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "Pair" => omegaHaarCompletion_pair
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def sumBefore (f : TreeN → F) : TreeN → F
    | [] => 𝟘
    | _ :: k => sumBefore f k + f k

theorem prefix_congr (f g : TreeN → F) (n : TreeN)
    (h : ∀ k, k <ₚ n → f k = g k) : sumBefore f n = sumBefore g n := by
    induction n with
    | nil => rfl
    | cons j n ih =>
        cases j
        change sumBefore f n + f n = sumBefore g n + g n
        rw [ih (fun k hk => h k (TreeN.lt_trans hk (TreeN.lt_succ_self n))),
            h n (TreeN.lt_succ_self n)]

variable (p : N) (c : Site) (b : TreeN)
local notation "O" => CNNA.Radiative.orbit p c b
local notation "P" => pulse p c
local notation "Charge" => mode p c.g.first c.l o
local notation "I" => slot p c.toPorts
local notation "G" => hArmFrame p (ClockInlet.inlet c.g.second)
local notation "R" => p3ea_readH p G

theorem at_start (r u t : F) (d : TreeN) :
    Pair p Charge (P r u t d) = r := by
    have hh := congrArg Prod.fst (CNNA.LoadedContact.initialized p c r u t d).1
    exact hh

theorem first_quiet (r u t : F) (d : TreeN) :
    Pair p Charge (O (P r u t d) (s o)) = r := by
    rw [CNNA.Radiative.orbit_succ]
    change Pair p Charge (CNNA.Radiative.step p c b (P r u t d)) = r
    rw [CNNA.Radiative.quiet p c b _ (CNNA.LoadedContact.initialized p c r u t d).2.2,
        CNNA.LoadedContact.stationary,at_start]

theorem charge_step (r u t : F) (ht : u*t = 𝟙) (d k : TreeN) :
    Pair p Charge (O (P r u t d) (s (s k))) =
        Pair p Charge (O (P r u t d) (s k)) + -(r*(u*I (O (P r u t d) (s k)))) := by
    by_cases he : k = d
    · subst k
      have hz := (CNNA.Radiative.autonomous_release p c b r u t ht d).2.2.2.1 o
      rw [TreeN.add_zero] at hz
      rw [hz,CNNA.Radiative.trigger,(CNNA.Radiative.at_slot p c r u t).1,
          (CNNA.Radiative.at_slot p c r u t).2.2.1,ht,mul_one,add_neg_cancel]
    · have hq : I (O (P r u t d) (s k)) = 𝟘 := by
        rw [CNNA.Radiative.arrival,CNNA.LoadedContact.feed_read,
            cl104_gWWne p c.g.second k d he,mul_zero]
      rw [hq,mul_zero,mul_zero,neg_zero,add_zero,CNNA.Radiative.orbit_succ,
          CNNA.Radiative.quiet p c b _ hq,CNNA.LoadedContact.stationary]

theorem cumulative_charge (r u t : F) (ht : u*t = 𝟙) (d n : TreeN) :
    Pair p Charge (O (P r u t d) (s n)) =
        r*(𝟙 + -(u*sumBefore (fun k => I (O (P r u t d) (s k))) n)) := by
    induction n with
    | nil =>
        change Pair p Charge (O (P r u t d) (s o)) = r*(𝟙+ -(u*𝟘))
        rw [first_quiet p c b r u t d,mul_zero,neg_zero,add_zero,mul_one]
    | cons j n ih =>
        cases j
        change Pair p Charge (O (P r u t d) (s (s n))) =
          r*(𝟙 + -(u*sumBefore (fun k => I (O (P r u t d) (s k))) (s n)))
        rw [charge_step p c b r u t ht d n,ih]
        let z := sumBefore (fun k => I (O (P r u t d) (s k))) n
        let v := I (O (P r u t d) (s n))
        change r*(𝟙 + -(u*z)) + -(r*(u*v)) = r*(𝟙 + -(u*(z+v)))
        let A := PE.var o
        let U := PE.var (s o)
        let Z := PE.var (s (s o))
        let X := PE.var (s (s (s o)))
        exact fast_sound (lookup [r,u,z,v]) (show fastCheck
            (A*(PE.one+ -(U*Z))+ -(A*(U*X))) (A*(PE.one+ -(U*(Z+X)))) = true from by decide +kernel)

abbrev History (m : TreeN) := (n : TreeN) → n ≤ₚ m → Quat.H4 R175Scalar

def observed (m : TreeN) (f : History m) (k : TreeN) : F :=
    if hk : k ≤ₚ m then (f k hk).a
    else if k = s m then (f m (TreeN.le_refl m)).x1
    else if k = s (s m) then (f m (TreeN.le_refl m)).x2
    else (f m (TreeN.le_refl m)).x3

theorem observed_exact (x : V p) (m k : TreeN) (hk : k ≤ₚ s (s (s m))) :
    observed m (fun n _ => R (O x n)) k = I (O x (s k)) := by
    unfold observed
    by_cases h : k ≤ₚ m
    · rw [dite_eq_left h]
      exact congrArg Quat.H4.a (four_reads p c b x k)
    · rw [dite_eq_right h]
      by_cases h₁ : k = s m
      · rw [ite_eq_left h₁,h₁]
        exact congrArg Quat.H4.x1 (four_reads p c b x m)
      · rw [ite_eq_right h₁]
        by_cases h₂ : k = s (s m)
        · rw [ite_eq_left h₂,h₂]
          exact congrArg Quat.H4.x2 (four_reads p c b x m)
        · rw [ite_eq_right h₂]
          have he : k = s (s (s m)) := by
              rcases TreeN.eq_or_lt_of_le hk with he|hl
              · exact he
              · rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hl) with he|hl'
                · exact False.elim (h₂ he)
                · rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hl') with he|hl''
                  · exact False.elim (h₁ he)
                  · exact False.elim (h (TreeN.le_of_lt_succ hl''))
          rw [he]
          exact congrArg Quat.H4.x3 (four_reads p c b x m)

def decoder (r u : F) (m : TreeN) (f : History m) : TreeN → F
    | [] => r
    | _ :: n => r*(𝟙 + -(u*sumBefore (observed m f) n))

theorem exact_horizon (r u t : F) (ht : u*t = 𝟙) (d m n : TreeN)
    (hn : n ≤ₚ s (s (s (s (s m))))) :
    decoder r u m (fun k _ => R (O (P r u t d) k)) n =
        Pair p Charge (O (P r u t d) n) := by
    cases n with
    | nil => exact (at_start p c r u t d).symm
    | cons j n =>
        cases j
        have hv : n ≤ₚ s (s (s (s m))) := by cases hn with | succ_le _ _ hv => exact hv
        change r*(𝟙 + -(u*sumBefore (observed m (fun k _ => R (O (P r u t d) k))) n)) = Pair p Charge (O (P r u t d) (s n))
        rw [cumulative_charge p c b r u t ht d n]
        rw [prefix_congr _ _ n (fun k hk =>
          observed_exact p c b _ m k (TreeN.le_of_lt_succ (TreeN.lt_of_lt_of_le hk hv)))]

theorem predictor_exists (r u t : F) (ht : u*t = 𝟙) (m n : TreeN)
    (hn : n ≤ₚ s (s (s (s (s m))))) :
    ∃ f : History m → F, ∀ d : TreeN,
        f (fun k _ => R (O (P r u t d) k)) = Pair p Charge (O (P r u t d) n) :=
    ⟨fun hist => decoder r u m hist n,fun d => exact_horizon p c b r u t ht d m n hn⟩


local notation "two" => (𝟙+𝟙 : F)
local notation "four" => (two+two)

theorem charge_before (r u t : F) (d n : TreeN) (hn : n ≤ₚ s d) :
    Pair p Charge (O (P r u t d) n) = r := by
    rw [CNNA.Radiative.wait_phase p c b r u t d n hn]
    induction n with
    | nil => exact at_start p c r u t d
    | cons j n ih =>
        cases j
        change Pair p Charge (round p c.toPorts b (UnaryPath.iterate (round p c.toPorts b) n (P r u t d))) = r
        rw [CNNA.LoadedContact.stationary]
        exact ih (TreeN.le_trans (TreeN.le_succ n) hn)

theorem charge_binary (r u t : F) (ht : u*t = 𝟙) (d n : TreeN) :
    Pair p Charge (O (P r u t d) n) = r ∨ Pair p Charge (O (P r u t d) n) = 𝟘 := by
    rcases TreeN.le_or_lt n (s d) with hn|hn
    · exact Or.inl (charge_before p c b r u t d n hn)
    · obtain ⟨k,hk⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt hn)
      rw [hk]
      exact Or.inr ((CNNA.Radiative.autonomous_release p c b r u t ht d).2.2.2.1 k)

theorem squared_floor (r z e : F) (hx : z*z ≤ e) (hy : (z+ -r)*(z+ -r) ≤ e) :
    r*r ≤ four*e := by
    have he : r*r+((z+z)+ -r)*((z+z)+ -r) = two*(z*z+(z+ -r)*(z+ -r)) := by
        let Q := PE.var o
        let Z := PE.var (s o)
        let T := PE.one+PE.one
        exact fast_sound (lookup [r,z]) (show fastCheck
            (Q*Q+((Z+Z)+ -Q)*((Z+Z)+ -Q)) (T*(Z*Z+(Z+ -Q)*(Z+ -Q))) = true from by decide +kernel)
    have h₁ := TreeR.add_le_add_right (r*r) (omegaReal_square_nonneg ((z+z)+ -r))
    rw [zero_add,add_comm (((z+z)+ -r)*((z+z)+ -r)),he] at h₁
    have h₂ := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (TreeR.add_le_add hx hy)
    have h₃ : two*(e+e) = four*e := by
        let E := PE.var o
        let T := PE.one+PE.one
        exact fast_sound (lookup [e]) (show fastCheck (T*(E+E)) ((T+T)*E) = true from by decide +kernel)
    change two*(z*z+(z+ -r)*(z+ -r)) ≤ two*(e+e) at h₂
    rw [h₃] at h₂
    exact TreeR.le_trans h₁ h₂

theorem first_ambiguous_floor (r u t e : F) (hr : r ≠ 𝟘) (ht : u*t = 𝟙) (m : TreeN)
    (f : F → History m → F)
    (he : ∀ d : TreeN, let x := P r u t d
      let z := f (omegaHaarCompletion_energy p x) (fun k _ => R (O x k)) +
        -(Pair p Charge (O x (s (s (s (s (s (s m))))))))
      z*z ≤ e) : r*r ≤ four*e := by
    let j := s (s (s (s m)))
    obtain ⟨hc,hq,_,_,hx,hy,_⟩ := hidden_delay p c b r u t hr ht m
    have hE : omegaHaarCompletion_energy p (P r u t j) =
        omegaHaarCompletion_energy p (P r u t (s j)) := hc o
    have hF : (fun (n : TreeN) (_ : n ≤ₚ m) => R (O (P r u t j) n)) =
        (fun (n : TreeN) (_ : n ≤ₚ m) => R (O (P r u t (s j)) n)) := by
        funext n hn
        exact (hq n hn).1.trans (hq n hn).2.symm
    have h₀ := he j
    have h₁ := he (s j)
    dsimp only at h₀ h₁
    rw [hx,neg_zero,add_zero] at h₀
    rw [hy,← hE,← hF] at h₁
    exact squared_floor _ _ _ h₀ h₁

def midpointRead (r : F) : F := ofQ omegaHalfQ*r

theorem midpoint_twice (r : F) : midpointRead r+midpointRead r = r := by
    rw [← omegaRealTwo_mul_eq_add]
    change omegaRealTwo*(ofQ omegaHalfQ*r) = r
    rw [mul_left_comm,omegaRealHalf_two_mul]

theorem midpoint_squared (r : F) : four*(midpointRead r*midpointRead r) = r*r := by
    let v := midpointRead r
    have he : four*(v*v) = (v+v)*(v+v) := by
        let X := PE.var o
        let T := PE.one+PE.one
        exact fast_sound (lookup [v]) (show fastCheck ((T+T)*(X*X)) ((X+X)*(X+X)) = true from by decide +kernel)
    rw [he,show v+v=r from midpoint_twice r]

theorem midpoint_error (r u t : F) (ht : u*t = 𝟙) (d n : TreeN) :
    let z := midpointRead r + -(Pair p Charge (O (P r u t d) n))
    four*(z*z) = r*r := by
    dsimp only
    rcases charge_binary p c b r u t ht d n with he|he
    · rw [he]
      have h : midpointRead r + -r = -(midpointRead r) := by
          calc
            midpointRead r + -r = midpointRead r + -(midpointRead r+midpointRead r) := by
                rw [midpoint_twice]
            _ = -(midpointRead r) := by rw [neg_add,← add_assoc,add_neg_cancel,zero_add]
      rw [h,neg_mul_neg,midpoint_squared]
    · rw [he,neg_zero,add_zero,midpoint_squared]

end CNNA.FramePredict
