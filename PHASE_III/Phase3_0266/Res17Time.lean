import Phase3_0264.LiveLedger
import Phase3_0264.ClockInlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pulse pilot control feed_read)
open CNNA.Radiative (orbit inlet_orbit arrival pilot_orbit stock)
open LocalStar.Rootless.ClockCharge (occupation levelSum)
open LocalStar.Rootless.ClockGeometry
open LocalStar.Rootless.ResponseCone

namespace CNNA.Res17Time

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i" => TreeN.one
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 260000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "h" => ClockInlet.inlet c.g.second
local notation "O" => orbit p c b
local notation "I" => slot p c.toPorts
local notation "W" => ffLateralIn p c.g.second
local notation "H" => graphEnergy p h
local notation "Q" => levelSum p h (s i)
local notation "D" => control p c
local notation "Y" => fresh p c.toPorts
local notation "S" => stock p c
local notation "P" => pulse p c
local notation "L" => mode p c.g.first c.l o

theorem next_pair (x : V p) (n : TreeN) :
    B p (W o) (O x n) = I (O x (s n)) ∧ B p (W i) (O x n) = I (O x (s (s n))) := by
    rw [inlet_orbit,inlet_orbit,arrival,arrival,TreeN.zero_add]
    change _ ∧ B p (W (s o+n)) x = B p (W (s n)) x
    rw [TreeN.succ_add,TreeN.zero_add]
    exact ⟨rfl,rfl⟩

theorem clock_read (x : V p) (n : TreeN) :
    let a := I (O x (s n))
    let d := I (O x (s (s n)))
    H (O x n) = a*a + d*d ∧ Q (O x n) = d*d ∧
    twoReads p h (O x n) = (omegaRealTwo*(a*a),omegaRealTwo*(d*d)) ∧
    signedRate p h (O x n) = omegaRealTwo*(a*d) := by
    obtain ⟨ha,hd⟩ := next_pair p c b x n
    dsimp only
    rw [pair_from_ledger,second_tick]
    unfold twoReads signedRate occupation
    rw [show ffLateralOut p h o = W o from rfl,show ffLateralOut p h i = W i from rfl,ha,hd]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem drive_read (x : V p) (n : TreeN) :
    let a := D (O x (s n))
    let d := D (O x (s (s n)))
    let u := pilot p c x
    a*a+d*d = u*u*H (O x n) ∧ d*d = u*u*Q (O x n) ∧
    omegaRealTwo*(a*d) = u*u*signedRate p h (O x n) := by
    obtain ⟨he,hq,_,hs⟩ := clock_read p c b x n
    dsimp only
    unfold LoadedContact.control
    rw [pilot_orbit,pilot_orbit,he,hq,hs,left_distrib,mul_mul_mul_comm (pilot p c x) _ (pilot p c x),
        mul_mul_mul_comm (pilot p c x) (I (O x (s (s n)))) (pilot p c x),
        mul_mul_mul_comm (pilot p c x) (I (O x (s n))) (pilot p c x),mul_left_comm omegaRealTwo]
    exact ⟨rfl,rfl,rfl⟩

theorem interval_read (x : V p) (n : TreeN) (v : Boost) :
    let a := D (O x (s n))
    let d := D (O x (s (s n)))
    let u := pilot p c x
    let time := twoReads p h (O x n)
    (omegaRealTwo*(a*d))*(omegaRealTwo*(a*d)) =
        (u*u)*(u*u)*interval (boost v (𝟘,𝟘)) (boost v time) := by
    dsimp only
    rw [(drive_read p c b x n).2.2,clock_interval,mul_mul_mul_comm]

theorem balance (x : V p) (n : TreeN) :
    let y := O x (s n)
    let z := O x (s (s n))
    let w := O x (s (s (s n)))
    S w + Y w * Y w + Y z * Y z = S y + H (O x n) := by
    dsimp only
    rw [(clock_read p c b x n).1,Radiative.orbit_succ p c b x (s (s n)),Radiative.one,
        add_right_comm,Radiative.orbit_succ p c b x (s n),Radiative.one,add_assoc]

theorem early_late (r u t : F) (d : TreeN) :
    let x := O (P r u t d) d
    let y := O (P r u t (s d)) d
    H x = t*t ∧ H y = t*t ∧ Q x = 𝟘 ∧ Q y = t*t ∧
    twoReads p h x = (omegaRealTwo*(t*t),𝟘) ∧
    twoReads p h y = (𝟘,omegaRealTwo*(t*t)) ∧
    (∀ v : Boost, interval (boost v (𝟘,𝟘)) (boost v (twoReads p h x)) = 𝟘 ∧
        interval (boost v (𝟘,𝟘)) (boost v (twoReads p h y)) = 𝟘) := by
    obtain ⟨he,hq,hn,hs⟩ := clock_read p c b (P r u t d) d
    obtain ⟨he',hq',hn',hs'⟩ := clock_read p c b (P r u t (s d)) d
    have hu := TreeN.ne_of_lt (TreeN.lt_succ_self d)
    simp only [arrival,feed_read,cl104_gWW,cl104_gWWne p c.g.second d (s d) hu,
        cl104_gWWne p c.g.second (s d) d (Ne.symm hu),mul_one,mul_zero,
        zero_mul,zero_add,add_zero] at he hq hn hs he' hq' hn' hs'
    refine ⟨he,he',hq,hq',hn,hn',?_⟩
    intro v
    rw [clock_interval,clock_interval,hs,hs',mul_zero]
    exact ⟨rfl,rfl⟩

theorem delayed_depletion (r u t : F) (ht : u*t = 𝟙) (d : TreeN) :
    let x := P r u t d
    let y := P r u t (s d)
    B p L (O x (s (s d))) = 𝟘 ∧ B p L (O y (s (s d))) = r ∧
    (∀ n, B p L (O x (s (s d)+n)) = 𝟘 ∧ B p L (O y (s (s (s d))+n)) = 𝟘) := by
    have hx := (Radiative.autonomous_release p c b r u t ht d).2.2.2.1
    have hy := (Radiative.autonomous_release p c b r u t ht (s d)).2.2.2.1
    have h₀ := hx o
    rw [TreeN.add_zero] at h₀
    refine ⟨h₀,?_,fun n => ⟨hx n,hy n⟩⟩
    rw [Radiative.trigger]
    exact (Radiative.at_slot p c r u t).1

theorem no_scalar_clock (r u t : F) (hr : r ≠ 𝟘) (ht : u*t = 𝟙) (d : TreeN) (v : Boost) :
    ¬ ∃ f : F → F → F, ∀ j : TreeN,
        let x := P r u t j
        let z := O x d
        f (H z) (interval (boost v (𝟘,𝟘)) (boost v (twoReads p h z))) =
            B p L (O x (s (s d))) := by
    rintro ⟨f,hf⟩
    obtain ⟨hx,hy,_,_,_,_,hi⟩ := early_late p c b r u t d
    obtain ⟨hl,hm,_⟩ := delayed_depletion p c b r u t ht d
    have ha := hf d
    have hd := hf (s d)
    dsimp only at ha hd
    rw [hx,(hi v).1,hl] at ha
    rw [hy,(hi v).2,hm] at hd
    exact hr (hd.symm.trans ha)

end CNNA.Res17Time
