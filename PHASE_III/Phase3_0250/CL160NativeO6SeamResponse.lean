import Phase3_0250.CL160TransportVacuum
import Phase3_0205.FoilO6EnergyPhaseBlindness
import Phase3_0250.CL160NativeSamplingMoment

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling
namespace CNNA.PaperFO6Seam

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "T" => ewBridgeOutletStep
local notation "U" => cl104U
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "K" => ffO6MirroredEnergy
local notation "a" => cl104A
local notation "q" => cl104Beta

set_option maxHeartbeats 2400000

def pairStart (p : N) (g : FFLateralSite) (x y : F) : V p :=
    A p (S p x (Y p g o)) (S p y (X p g o))

theorem pair_energy (p : N) (g : FFLateralSite) (x y : F) :
    E p (pairStart p g x y) = x*x+y*y := by
    rw [← omegaHaarCompletion_pair_self]
    simp only [pairStart,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        cl104_gVW,cl104_gWV,cl104_gWW,cl104_gVV,mul_zero,mul_one,add_zero,zero_add]

theorem pair_level (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) (x y : F) :
    K p g r m (pairStart p g x y) = S p r (pairStart p g x y) := by
    have hh := ff_o6_mirrored_energy_seam p g r hr m hm
    have lin (u v : V p) : K p g r m (A p u v) = A p (K p g r m u) (K p g r m v) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_add_right,← ff_o6_mirrored_energy_selfadjoint,
            omegaHaarCompletion_pair_add_right,ff_o6_mirrored_energy_selfadjoint,
            ff_o6_mirrored_energy_selfadjoint]
    have hom (t : F) (u : V p) : K p g r m (S p t u) = S p t (K p g r m u) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_scale_right,← ff_o6_mirrored_energy_selfadjoint,
            omegaHaarCompletion_pair_scale_right,ff_o6_mirrored_energy_selfadjoint]
    rw [pairStart,lin,hom,hom,hh.1,hh.2.1,omegaHaarCompletion_scale_add,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm x r,mul_comm y r]

theorem seam_entry (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) :
    let cut := P p (ffBufferRead g.node g.arity g.out)
    let w := Y p g o
    let v := ffLateralLimit p g false w
    cut w = Z p ∧ cut v = v ∧ E p (cut v) = 𝟙 ∧
        B p w (K p g r m w) = r ∧ B p v (K p g r m v) = r := by
    dsimp only
    have hh := ff_o6_mirrored_energy_seam p g r hr m hm
    rw [(ff_lateral_limit_arrows p g o).1,hh.1,hh.2.1,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        cl104_gWW,cl104_gVV,mul_one]
    have hx : P p (ffBufferRead g.node g.arity g.out) (X p g o) = X p g o :=
        ff_buffer_read_same p g.node g.arity g.out o
    rw [hx,← omegaHaarCompletion_pair_self,cl104_gVV]
    exact ⟨ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate o,rfl,rfl,rfl,rfl⟩

section Coupling
variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx)

def bank (b : TreeN) (z : V p) : F := B p (U p g k) (T p g k b (T p g k b z))

def outTwo (b : TreeN) (z : V p) : F :=
    let t := T p g k b (T p g k b z)
    let v := B p (X p g (s o)) t
    let w := B p (X p g (s (s o))) t
    v*v+w*w

include hko hki in
theorem first_bank (b : TreeN) (x y : F) :
    B p (U p g k) (T p g k b (pairStart p g x y)) = y*(-q b) := by
    rw [pairStart,cl104_step_add,cl104_step_scale,cl104_step_scale,
        cl104_step_w0 p g k hki,cl104_step_v0 p g k hko hki]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gUV p g k hko,cl104_gUU,mul_zero,mul_one,zero_add,add_zero]

include hko hki in
theorem second_bank (b : TreeN) (x y : F) :
    bank p g k b (pairStart p g x y) = x*(-q b)+y*((-q b)*a b) := by
    rw [bank,pairStart,cl104_step_add,cl104_step_scale,cl104_step_scale,
        cl104_step_w0 p g k hki,cl104_step_v0 p g k hko hki]
    simp only [cl104_step_add,cl104_step_scale,cl104_step_v0 p g k hko hki,
        cl104_step_u p g k hko hki,cl104_step_vs p g k hko,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gUV p g k hko,cl104_gUU,mul_zero,mul_one,add_zero]

include hko hki in
theorem outgoing_formula (b : TreeN) (x y : F) :
    outTwo p g k b (pairStart p g x y) =
      (x*a b+y*((-q b)*q b))*(x*a b+y*((-q b)*q b)) + (y*a b)*(y*a b) := by
    have h12 := cl104_gVVne p g (s o) (s (s o)) (by intro h; cases h)
    have h21 := (omegaHaarCompletion_pair_comm p _ _).trans h12
    unfold outTwo
    dsimp only
    rw [pairStart,cl104_step_add,cl104_step_scale,cl104_step_scale,
        cl104_step_w0 p g k hki,cl104_step_v0 p g k hko hki]
    simp only [cl104_step_add,cl104_step_scale,cl104_step_v0 p g k hko hki,
        cl104_step_u p g k hko hki,cl104_step_vs p g k hko,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gVU p g k hko,h12,h21,cl104_gVV,mul_zero,mul_one,zero_add,add_zero]

include hko hki in
theorem two_bank_identity (b : TreeN) (x y : F) :
    let z := pairStart p g x y
    let d := B p (U p g k) (T p g k b z)
    let e := bank p g k b z + -(a b*d)
    d*d+e*e = q b*q b*E p z := by
    dsimp only
    rw [first_bank p g k hko hki,second_bank p g k hko hki,pair_energy]
    let i := PE.var o
    let j := PE.var (s o)
    let l := PE.var (s (s o))
    let t := PE.var (s (s (s o)))
    let d := j*(-l)
    let e := i*(-l)+j*((-l)*t)+ -(t*d)
    exact polyCheck_sound (lookup [x,y,q b,a b]) (show polyCheck
        (d*d+e*e) (l*l*(i*i+j*j)) = true from by decide +kernel)

theorem beta_square_positive (b : TreeN) : 𝟘 < q b*q b := by
    rw [cl104_beta_sq_rational,← ofQ_zero]
    exact ofQ_lt_ofQ (cl104_beta_sq_pos b)

include hko hki in
theorem no_silent_pair (b : TreeN) (x y : F) (hp : 𝟘 < E p (pairStart p g x y)) :
    ¬ (B p (U p g k) (T p g k b (pairStart p g x y)) = 𝟘 ∧
        bank p g k b (pairStart p g x y) = 𝟘) := by
    rintro ⟨h1,h2⟩
    have hh := two_bank_identity p g k hko hki b x y
    dsimp only at hh
    simp only [h1,h2,mul_zero,neg_zero,add_zero] at hh
    have ht := TreeR.mul_pos (beta_square_positive b) hp
    rw [← hh] at ht
    exact TreeR.lt_irrefl _ ht

include hko hki in
theorem out_exact (b : TreeN) (x y : F) :
    outTwo p g k b (pairStart p g x y) =
        ((a b*a b)*(a b*a b))*E p (pairStart p g x y)+
        (q b*q b)*((a b*x+ -y)*(a b*x+ -y)) := by
    have h : q b*q b = 𝟙 + -(a b*a b) :=
        cl104_alg_solve _ _ ((add_comm _ _).trans (cl104_beta_sq b))
    rw [outgoing_formula p g k hko hki,pair_energy,neg_mul,h]
    let i := PE.var o
    let j := PE.var (s o)
    let u := PE.var (s (s o))
    let v := PE.one + -(u*u)
    let w := i*u+j*(-v)
    exact polyCheck_sound (lookup [x,y,a b]) (show polyCheck
        (w*w+(j*u)*(j*u)) (((u*u)*(u*u))*(i*i+j*j)+v*((u*i+ -j)*(u*i+ -j))) = true
        from by decide +kernel)

include hko hki in
theorem out_strict (b : TreeN) (x y : F) (hp : 𝟘 < E p (pairStart p g x y)) :
    𝟘 < outTwo p g k b (pairStart p g x y) := by
    rw [out_exact p g k hko hki]
    have h := native_outlet_amplitude_pos b
    have h2 := TreeR.mul_pos h h
    have h4 := TreeR.mul_pos (TreeR.mul_pos h2 h2) hp
    have hn := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (beta_square_positive b))
        (omegaReal_square_nonneg (a b*x+ -y))
    rw [mul_zero] at hn
    have hu := TreeR.add_le_add (TreeR.le_refl ((a b*a b)*(a b*a b)*E p (pairStart p g x y))) hn
    rw [add_zero] at hu
    exact TreeR.lt_of_lt_of_le h4 hu

include hko hki in
theorem out_attained (b : TreeN) (x : F) :
    outTwo p g k b (pairStart p g x (a b*x)) =
        ((a b*a b)*(a b*a b))*E p (pairStart p g x (a b*x)) := by
    rw [out_exact p g k hko hki,add_neg_cancel,mul_zero,mul_zero,add_zero]

include hko hki in
theorem seam_sign_contrast (b : TreeN) :
    let d := bank p g k b (ffO6SeamPacket p g 𝟙)
    let e := bank p g k b (ffO6SeamPacket p g (-𝟙))
    d*d + -(e*e) = ((a b+a b)+(a b+a b))*(q b*q b) := by
    have ht (t : F) : ffO6SeamPacket p g t = pairStart p g 𝟙 t := by
        rw [pairStart,omegaHaarCompletion_scale_one,ffO6SeamPacket]
    dsimp only
    rw [ht,ht,second_bank p g k hko hki,second_bank p g k hko hki]
    let l := PE.var o
    let u := PE.var (s o)
    let d := PE.one*(-l)+PE.one*((-l)*u)
    let e := PE.one*(-l)+(-PE.one)*((-l)*u)
    exact polyCheck_sound (lookup [q b,a b]) (show polyCheck
        (d*d+ -(e*e)) (((u+u)+(u+u))*(l*l)) = true from by decide +kernel)

include hko hki in
theorem phase_visible_after_two (b : TreeN) :
    let d := bank p g k b (ffO6SeamPacket p g 𝟙)
    let e := bank p g k b (ffO6SeamPacket p g (-𝟙))
    𝟘 < d*d + -(e*e) := by
    dsimp only
    rw [seam_sign_contrast p g k hko hki]
    have twice (z : F) (h : 𝟘 < z) : 𝟘 < z+z := by
        have hh := TreeR.add_lt_add_right z h
        rw [zero_add] at hh
        exact TreeR.lt_trans h hh
    exact TreeR.mul_pos (twice _ (twice _ (native_outlet_amplitude_pos b))) (beta_square_positive b)

end Coupling
end CNNA.PaperFO6Seam
