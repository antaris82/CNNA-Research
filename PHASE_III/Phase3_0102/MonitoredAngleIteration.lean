import Phase3_0101.AnglePersistence

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

def p3czRepeatStep (a d : OmegaHaarAnchorIndex) : TreeN → List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)
  | [] => []
  | _::n => (a,d)::p3czRepeatStep a d n

def p3czScalarPower (t : TreeR QStar) : TreeN → TreeR QStar
  | [] => 𝟙
  | _::n => t*p3czScalarPower t n

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "S" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p

theorem p3cz_monitored_angle_power (a d : OmegaHaarAnchorIndex) (l : TreeR QStar) (U : H)
    (hm : OmegaHaarAngleMode p a d l U) (n : TreeN) :
    p3cyMonitoredState p a U (p3czRepeatStep a d n) =
      S (p3czScalarPower (omegaRealTwo*l + -𝟙) n) U := by
  induction n with
  | nil =>
    change U = S 𝟙 U
    rw [omegaHaarCompletion_scale_one]
  | cons c n ih =>
    cases c
    let t := omegaRealTwo*l + -𝟙
    let v := p3czScalarPower t n
    change p3cyMonitoredState p a (p3cyMonitoredState p a U (p3czRepeatStep a d n)) [(a,d)] =
      S (t*v) U
    calc
      _ = p3cyMonitoredState p a (S v U) [(a,d)] :=
        congrArg (fun X => p3cyMonitoredState p a X [(a,d)]) ih
      _ = S t (S v U) := p3cy_monitored_single_angle p a d l (S v U) (p3cy_angle_mode_scale p a d l v U hm)
      _ = S (t*v) U := omegaHaarCompletion_scale_mul p U t v

theorem p3cz_monitored_angle_energy (a d : OmegaHaarAnchorIndex) (l : TreeR QStar) (U : H)
    (hm : OmegaHaarAngleMode p a d l U) (n : TreeN) :
    E (p3cyMonitoredState p a U (p3czRepeatStep a d n)) =
      (p3czScalarPower (omegaRealTwo*l + -𝟙) n * p3czScalarPower (omegaRealTwo*l + -𝟙) n)*E U := by
  rw [p3cz_monitored_angle_power p a d l U hm,omegaHaarCompletion_energy_scale]

theorem p3cz_scalar_power_square (t : TreeR QStar) (n : TreeN) :
    p3czScalarPower t n * p3czScalarPower t n = p3czScalarPower (t*t) n := by
  induction n with
  | nil =>
    change (𝟙 : TreeR QStar)*𝟙 = 𝟙
    rw [one_mul]
  | cons c n ih =>
    cases c
    let u := p3czScalarPower t n
    change (t*u)*(t*u) = (t*t)*p3czScalarPower (t*t) n
    calc
      _ = t*(u*(t*u)) := mul_assoc _ _ _
      _ = t*(t*(u*u)) := by rw [mul_left_comm u t]
      _ = (t*t)*(u*u) := (mul_assoc _ _ _).symm
      _ = _ := by
        change (t*t)*(p3czScalarPower t n * p3czScalarPower t n) = _
        rw [ih]

theorem p3cz_monitored_angle_geometric_energy (a d : OmegaHaarAnchorIndex) (l : TreeR QStar) (U : H)
    (hm : OmegaHaarAngleMode p a d l U) (n : TreeN) :
    E (p3cyMonitoredState p a U (p3czRepeatStep a d n)) =
      p3czScalarPower ((omegaRealTwo*l + -𝟙)*(omegaRealTwo*l + -𝟙)) n * E U := by
  rw [p3cz_monitored_angle_energy p a d l U hm,p3cz_scalar_power_square]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3czRepeatStep

#print axioms LocalStar.Rootless.p3czScalarPower

#print axioms LocalStar.Rootless.p3cz_monitored_angle_power

#print axioms LocalStar.Rootless.p3cz_monitored_angle_energy

#print axioms LocalStar.Rootless.p3cz_scalar_power_square

#print axioms LocalStar.Rootless.p3cz_monitored_angle_geometric_energy
