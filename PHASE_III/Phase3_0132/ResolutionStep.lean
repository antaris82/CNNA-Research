import Phase3_0131.ResolutionEnergy

/-!
Host test 3.0131 (Claude): one resolution step as an exact three-term split.
For m <= n on the monotone diagonal:
  E x = E (W_m x) + E (W_n x - W_m x) + E (x - W_n x).
The cumulative captured weight E (W_n x) and the geometric rest E (x - W_n x)
add up to E x, and each ring energy is nonnegative.  Built only from
p3ehHost_diagonal_energy_split and p3ei_window_pythagoras.
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => p3ebIncrement o
local notation "D" => omegaHaarCompletion_difference o
local notation "E" => omegaHaarCompletion_energy o

theorem p3eiHost_resolution_step {m n : TreeN} (hmn : TreeN.PathLE m n) (x : H) :
    E x = (E (W (p3egHostInner m) (p3egHostOuter m) x) +
      E (D (W (p3egHostInner n) (p3egHostOuter n) x) (W (p3egHostInner m) (p3egHostOuter m) x))) +
      E (D x (W (p3egHostInner n) (p3egHostOuter n) x)) := by
  rw [← p3ehHost_diagonal_energy_split o hmn x]
  exact p3ei_window_pythagoras o _ _ (p3egHost_diagonal_nested n) x

theorem p3eiHost_unit_resolution_step {m n : TreeN} (hmn : TreeN.PathLE m n) (x : H) (hx : E x = 𝟙) :
    (E (W (p3egHostInner m) (p3egHostOuter m) x) +
      E (D (W (p3egHostInner n) (p3egHostOuter n) x) (W (p3egHostInner m) (p3egHostOuter m) x))) +
      E (D x (W (p3egHostInner n) (p3egHostOuter n) x)) = 𝟙 :=
  (p3eiHost_resolution_step o hmn x).symm.trans hx

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eiHost_resolution_step
#print axioms LocalStar.Rootless.p3eiHost_unit_resolution_step
