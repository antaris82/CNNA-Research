import Phase3_0071.HarmonicScale

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "F" => p3bsSingleShift o b x ρ
local notation "G" => p3bsSingleBack o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "sc" => p3hPairScale o b x ρ
local notation "ad" => p3hPairAdd o b x ρ
local notation "B" => p3btScaleIncidence o b x ρ
local notation "K" => p3buScaleCompanion o b x ρ
local notation "U" => p3buBlaschke o b x ρ















theorem p3bv_incidence_shift_comm (r : TreeR QStar) (A : V) : B r (F A) = F (B r A) := by
  unfold p3btScaleIncidence
  rw [p3bs_single_shift_add,p3bt_single_shift_scale]

theorem p3bv_companion_shift_comm (r : TreeR QStar) (A : V) : K r (F A) = F (K r A) := by
  unfold p3buScaleCompanion
  rw [p3bs_single_shift_add,p3bt_single_shift_scale]

theorem p3bv_inverse_shift_comm (r : TreeR QStar) (R : V → V)
    (hL : ∀ A, R (B r A) = A) (hR : ∀ A, B r (R A) = A) (A : V) : R (F A) = F (R A) := by
  calc
    R (F A) = R (F (B r (R A))) := congrArg (fun Y => R (F Y)) (hR A).symm
    _ = R (B r (F (R A))) := congrArg R (p3bv_incidence_shift_comm o b x ρ r (R A)).symm
    _ = F (R A) := hL _

theorem p3bv_blaschke_shift_comm (r : TreeR QStar) (R : V → V)
    (hL : ∀ A, R (B r A) = A) (hR : ∀ A, B r (R A) = A) (A : V) : U r R (F A) = F (U r R A) := by
  unfold p3buBlaschke
  rw [p3bv_inverse_shift_comm o b x ρ r R hL hR,p3bv_companion_shift_comm]

theorem p3bv_blaschke_incidence (r : TreeR QStar) (R : V → V)
    (hL : ∀ A, R (B r A) = A) (A : V) : U r R (B r A) = K r A := by
  unfold p3buBlaschke
  rw [hL]

def p3bvBlaschkeOrbit (r : TreeR QStar) (R : V → V) (H : V) : TreeN → V
  | [] => H
  | _::n => U r R (p3bvBlaschkeOrbit r R H n)

theorem p3bv_blaschke_orbit_energy (r : TreeR QStar) (R : V → V)
    (hR : ∀ A, B r (R A) = A) (H Y : V) : ∀ n : TreeN,
    E (p3bvBlaschkeOrbit o b x ρ r R H n) (p3bvBlaschkeOrbit o b x ρ r R Y n) = E H Y := by
  intro n
  induction n with
  | nil => rfl
  | cons z n ih =>
    cases z
    change E (U r R (p3bvBlaschkeOrbit o b x ρ r R H n)) (U r R (p3bvBlaschkeOrbit o b x ρ r R Y n)) = _
    rw [p3bu_blaschke_isometric o b x ρ r R hR,ih]

theorem p3bv_blaschke_orbit_head_orthogonal (r : TreeR QStar) (R : V → V) (H Y : V)
    (hY : G Y = sc r Y) (n : TreeN) : E (p3bvBlaschkeOrbit o b x ρ r R H (TreeN.succ n)) Y = 𝟘 :=
  p3bu_blaschke_harmonic_orthogonal o b x ρ r R _ Y hY

theorem p3bv_blaschke_orbit_offset (r : TreeR QStar) (R : V → V)
    (hR : ∀ A, B r (R A) = A) (H Y : V) (hY : G Y = sc r Y) (k : TreeN) :
    ∀ n : TreeN, E (p3bvBlaschkeOrbit o b x ρ r R H (n+TreeN.succ k))
      (p3bvBlaschkeOrbit o b x ρ r R Y n) = 𝟘 := by
  intro n
  induction n with
  | nil =>
    change E (p3bvBlaschkeOrbit o b x ρ r R H (TreeN.succ k)) Y = 𝟘
    exact p3bv_blaschke_orbit_head_orthogonal o b x ρ r R H Y hY k
  | cons z n ih =>
    cases z
    change E (p3bvBlaschkeOrbit o b x ρ r R H (TreeN.succ n+TreeN.succ k))
      (U r R (p3bvBlaschkeOrbit o b x ρ r R Y n)) = 𝟘
    rw [TreeN.succ_add]
    change E (U r R (p3bvBlaschkeOrbit o b x ρ r R H (n+TreeN.succ k)))
      (U r R (p3bvBlaschkeOrbit o b x ρ r R Y n)) = 𝟘
    rw [p3bu_blaschke_isometric o b x ρ r R hR,ih]

end
end LocalStar.Rootless


#print axioms LocalStar.Rootless.p3bv_incidence_shift_comm
#print axioms LocalStar.Rootless.p3bv_companion_shift_comm
#print axioms LocalStar.Rootless.p3bv_inverse_shift_comm
#print axioms LocalStar.Rootless.p3bv_blaschke_shift_comm
#print axioms LocalStar.Rootless.p3bv_blaschke_incidence
#print axioms LocalStar.Rootless.p3bvBlaschkeOrbit
#print axioms LocalStar.Rootless.p3bv_blaschke_orbit_energy
#print axioms LocalStar.Rootless.p3bv_blaschke_orbit_head_orthogonal
#print axioms LocalStar.Rootless.p3bv_blaschke_orbit_offset
