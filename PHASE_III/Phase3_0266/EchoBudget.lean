import Phase3_0266.Res17Remote
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.Radiative
open CNNA.Radiative.Echo
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.EchoBudget

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "E" => omegaHaarCompletion_energy
local notation "Pair" => omegaHaarCompletion_pair
local notation "two" => (𝟙+𝟙 : F)
local notation "four" => (two+two)
local notation "eight" => (four+four)
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def price (r u t : F) : F := r*r+u*u+(t*t+t*t)
def scale (b : TreeN) : F := cl104Beta b*(cl104Beta b*(cl104Beta b*cl104A b))

variable (p : N) (c : Site) (b : TreeN)
local notation "O" => Radiative.orbit p c b
local notation "Input" => Echo.input p c
local notation "Remote" => Echo.remote p c
local notation "Y" => ffLateralOut p c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "Region" => ffBufferRead c.g.second.node c.g.second.arity c.g.second.inlet

include b in
theorem input_energy (r u t w : F) :
    E p (Input r u t w) = r*r+u*u+t*t+w*w := by
    have h0 : E p (Radiative.arrived p c r u t) = r*r+u*u+t*t := by
        rw [← Radiative.trigger p c b r u t o,Radiative.orbit_energy,
            ← omegaHaarCompletion_pair_self,LoadedContact.input_pair]
    have hw := (Radiative.at_slot p c r u t).2.2.2.2.2 o
    have hy := (omegaHaarCompletion_pair_comm _ _ _).trans hw
    rw [← omegaHaarCompletion_pair_self, Echo.input, omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        hw,hy,mul_zero,zero_add,add_zero,omegaHaarCompletion_pair_self,h0]
    rw [← omegaHaarCompletion_pair_self p (omegaHaarCompletion_scale p w (W o)),
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,cl104_gWW,mul_one]
    exact add_comm (w*w) (r*r+u*u+t*t)

theorem remote_energy (r u t w : F) (d n : TreeN) :
    E p (O (Remote r u t w d) n) = r*r+u*u+t*t+w*w := by
    have hd := Echo.delayed p c b r u t w d o
    rw [TreeN.add_zero] at hd
    change O (Remote r u t w d) (s d) = Input r u t w at hd
    calc
        E p (O (Remote r u t w d) n) = E p (Remote r u t w d) := Radiative.orbit_energy _ _ _ _ _
        _ = E p (O (Remote r u t w d) (s d)) := (Radiative.orbit_energy _ _ _ _ _).symm
        _ = E p (Input r u t w) := congrArg (E p) hd
        _ = _ := input_energy p c b r u t w

theorem matched_energy (r u t : F) (d n : TreeN) :
    E p (O (Remote r u t t d) n) = price r u t ∧
    E p (O (Remote r u t (-t) d) n) = price r u t := by
    rw [remote_energy,remote_energy,neg_mul_neg,price,add_assoc]
    exact ⟨rfl,rfl⟩

theorem delayed_blind (r u t w : F) (d : TreeN) (z : List OmegaHaarAnchorIndex)
    (hz : ∀ i, InL i z → p3accBoundaryAlphabet Region i) (x : R181ResponseExpr)
    (hx : r185RegionExpr (r185ConeRegion Region) x) :
    let obs := r181AlgebraClass p (p3dmPullWord z x)
    r185VectorState p (O (Remote r u t w d) (s d)) obs =
        r185VectorState p (O (Remote r u t (-w) d) (s d)) obs := by
    dsimp only
    have h := Echo.delayed p c b r u t w d o
    have h' := Echo.delayed p c b r u t (-w) d o
    rw [TreeN.add_zero] at h h'
    change O (Remote r u t w d) (s d) = Input r u t w at h
    change O (Remote r u t (-w) d) (s d) = Input r u t (-w) at h'
    rw [h,h']
    exact Echo.blind p c r u t w z hz x hx

theorem delayed_first (r u t w : F) (ht : u*t = 𝟙) (d : TreeN) :
    let read := fun v => fresh p c.toPorts (O (Remote r u t v d) (s d+s o))
    read w = read (-w) := by
    dsimp only
    rw [Echo.delayed,Echo.delayed]
    exact (Echo.first p c b r u t w ht).2.2.2.2.trans
        (Echo.first p c b r u t (-w) ht).2.2.2.2.symm

def contrast (r u t : F) (d j : TreeN) : F :=
    let read := fun w => Pair p (Y (s j)) (O (Remote r u t w d) (s d+(s (s o)+j)))
    read (-t)*read (-t)+ -(read t*read t)

theorem signed_contrast (r u t : F) (d j : TreeN) (ht : u*t = 𝟙) :
    contrast p c b r u t d j = four*(scale b*r*t) := by
    unfold contrast
    dsimp only
    rw [Echo.delayed,Echo.delayed]
    change Echo.weight p c b (Input r u t (-t)) j + -(Echo.weight p c b (Input r u t t) j) = _
    rw [Echo.cross_term p c b r u t ht j,scale]
    let Q := PE.var o
    let A := PE.var (s o)
    let R := PE.var (s (s o))
    let T := PE.var (s (s (s o)))
    let D := PE.one+PE.one
    exact fast_sound (lookup [cl104Beta b,cl104A b,r,t]) (show fastCheck
        ((Q*(Q*(Q*R))+Q*(Q*(Q*R)))*(A*T+A*T))
        ((D+D)*(Q*(Q*(Q*A))*R*T)) = true from by decide +kernel)

theorem square_completion (r u t : F) (ht : u*t = 𝟙) :
    eight*(r*r*t*t) + (four*(t*t)+ -price r u t)*(four*(t*t)+ -price r u t) =
        price r u t*price r u t + -eight := by
    have he : eight*(r*r*t*t) + (four*(t*t)+ -price r u t)*(four*(t*t)+ -price r u t) =
        price r u t*price r u t + -(eight*((u*t)*(u*t))) := by
        unfold price
        let R := PE.var o
        let U := PE.var (s o)
        let T := PE.var (s (s o))
        let D := PE.one+PE.one
        let K := D+D
        let P := R*R+U*U+(T*T+T*T)
        exact fast_sound (lookup [r,u,t]) (show fastCheck
          ((K+K)*(R*R*T*T)+(K*(T*T)+ -P)*(K*(T*T)+ -P))
          (P*P+ -((K+K)*((U*T)*(U*T)))) = true from by decide +kernel)
    rwa [ht,one_mul,mul_one] at he

theorem contrast_bound (r u t : F) (d j : TreeN) (ht : u*t = 𝟙) :
    let B := E p (O (Remote r u t t d) o)
    let D := contrast p c b r u t d j
    D*D ≤ (two*(scale b*scale b))*(B*B+ -eight) := by
    dsimp only
    rw [(matched_energy p c b r u t d o).1,signed_contrast p c b r u t d j ht,
        ← square_completion r u t ht]
    let k := scale b
    let x := four*(t*t)+ -price r u t
    have he : (two*(k*k))*(eight*(r*r*t*t)+x*x) =
        (four*(k*r*t))*(four*(k*r*t))+(two*(k*k))*(x*x) := by
        let K := PE.var o
        let R := PE.var (s o)
        let T := PE.var (s (s o))
        let X := PE.var (s (s (s o)))
        let D := PE.one+PE.one
        let H := D+D
        exact fast_sound (lookup [k,r,t,x]) (show fastCheck
            ((D*(K*K))*((H+H)*(R*R*T*T)+X*X))
            ((H*(K*R*T))*(H*(K*R*T))+(D*(K*K))*(X*X)) = true from by decide +kernel)
    change (four*(k*r*t))*(four*(k*r*t)) ≤ (two*(k*k))*(eight*(r*r*t*t)+x*x)
    rw [he]
    have hn : (𝟘:F) ≤ (two*(k*k))*(x*x) :=
        r84C_mul_nonneg (r84C_mul_nonneg omegaRealTwo_nonneg (omegaReal_square_nonneg k)) (omegaReal_square_nonneg x)
    have hh := TreeR.add_le_add_right ((four*(k*r*t))*(four*(k*r*t))) hn
    rwa [zero_add,add_comm ((two*(k*k))*(x*x))] at hh

theorem rational_attainment (d j : TreeN) :
    let B := E p (O (Remote 𝟙 𝟙 𝟙 𝟙 d) o)
    let D := contrast p c b 𝟙 𝟙 𝟙 d j
    B = four ∧ D*D = (two*(scale b*scale b))*(B*B+ -eight) := by
    dsimp only
    rw [(matched_energy p c b 𝟙 𝟙 𝟙 d o).1,signed_contrast p c b 𝟙 𝟙 𝟙 d j (one_mul _)]
    unfold price
    rw [one_mul,mul_one,mul_one]
    refine ⟨rfl,?_⟩
    let K := PE.var o
    let D := PE.one+PE.one
    let H := D+D
    exact fast_sound (lookup [scale b]) (show fastCheck
      ((H*K)*(H*K)) ((D*(K*K))*(H*H+ -(H+H))) = true from by decide +kernel)

end CNNA.EchoBudget
