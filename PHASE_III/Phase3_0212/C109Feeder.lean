import Phase3_0201.FoilProtectedFeeder
import Phase3_0201.FoilProtectedOverlap
-- CL-109 (claim fb38b75102774816984d44a31b4065e0): accepted candidate C109Feeder.lean, body verbatim; integrated as native module Phase3_0212.C109Feeder.

/-!
# CL-109 (Paper E, EW-PH4), part A: the actual protected phase feeder on a general chart

`F = W ∘ M`: the actual protected feeder `ffFoilProtectedFeeder g b c` followed by the actual
protected rounds `ffDRPProtectedRounds p g f` at the successor horizon `s n`, on a binary lateral
site (`g.arity = 0`), applied to the actual adjacent foil chart `C(x,y)`.

* `c109_feeder_pair_left/right`: the packet reads are `x + y` and `x − y`;
* `c109_feeder_total`: the full energy is `x² + y²`;
* `c109_feeder_stored`: the stored vector is exactly `ffDRPStored p g ((x+y)/2) ((x−y)/2) j` at
  the actual common age `j = s (s (ffDRPProtectedAge n))`, for every horizon `n` (persistence),
  proved from a zero-energy difference (no feeder linearity needed);
* `c109_feeder_register_energies`: register energies `(x+y)²/2` and `(x−y)²/2`, summing to
  `x² + y²` (`c109_feeder_register_complete`);
* `c109_feeder_zero_state`, `c109_feeder_mirror_left/right`: zero input stores zero; the mirror
  inputs `y = x` and `y = −x` leave the other register exactly dark;
* `c109_feeder_quarter_average`: the four quarter-phase inputs give each register exactly half
  of the total energy on average (no exclusive record from phase averaging).

The feeder is a prescribed operation; no autonomous trigger is claimed.
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy

/-- The fed and protected state of the chart input `C(x,y)` at horizon `s n`. -/
def c109State (g : FFLateralSite) (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    H (ffFoilFeederAnchor g) :=
  ffDRPProtectedRounds (ffFoilFeederAnchor g) g f
    (ffFoilProtectedFeeder g b c (ffFoilAdjacentChart (ffFoilFeederAnchor g) b c x y)) (s n)

/-- The half `1/2` as a native real. -/
def c109Half : F := ofQ (inv (𝟙 + 𝟙 : QStar))

theorem c109_half_double : c109Half + c109Half = 𝟙 := by
  unfold c109Half
  have h2 : (𝟙 + 𝟙 : QStar) ≠ 𝟘 := ne_zero_of_pos (lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one))
  rw [← ofQ_add, ← one_mul (inv (𝟙 + 𝟙 : QStar)), ← right_distrib, mul_inv_cancel' h2]
  rfl

private theorem c109_pair_side (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) (side : Bool) :
    B (ffFoilFeederAnchor g) (c109State g b f n c x y)
      (ffDRPRegisterPacket (ffFoilFeederAnchor g) g side (s (s (ffDRPProtectedAge n)))) =
        x + (if side then -y else y) := by
  unfold c109State
  rw [← ff_foil_feeder_protected g h b f n c side]
  rw [ff_foil_record_rounds_pair _ g h f (s n),
    ff_foil_feeder_isometry,ffFoilFeederMirror,ff_foil_adjacent_chart_pair]
  cases side <;> simp only [ite_true,ite_false,Bool.false_eq_true,mul_one,mul_neg]

theorem c109_feeder_pair_left (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    B (ffFoilFeederAnchor g) (c109State g b f n c x y)
      (ffDRPRegisterPacket (ffFoilFeederAnchor g) g false (s (s (ffDRPProtectedAge n)))) = x + y :=
  c109_pair_side g h b f n c x y false

theorem c109_feeder_pair_right (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    B (ffFoilFeederAnchor g) (c109State g b f n c x y)
      (ffDRPRegisterPacket (ffFoilFeederAnchor g) g true (s (s (ffDRPProtectedAge n)))) = x + -y :=
  c109_pair_side g h b f n c x y true

theorem c109_feeder_total (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    B (ffFoilFeederAnchor g) (c109State g b f n c x y) (c109State g b f n c x y) = x*x+y*y := by
  unfold c109State
  rw [ff_foil_record_rounds_pair _ g h f (s n),ff_foil_feeder_isometry,
    ff_foil_adjacent_chart_pair]

/-- The actual register packets are the fed mirror states. -/
private theorem c109_packet_state (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (side : Bool) :
    ffDRPRegisterPacket (ffFoilFeederAnchor g) g side (s (s (ffDRPProtectedAge n))) =
      c109State g b f n c 𝟙 (if side then -𝟙 else 𝟙) :=
  (ff_foil_feeder_protected g h b f n c side).symm

private theorem c109_packet_pair (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (side side' : Bool) :
    B (ffFoilFeederAnchor g)
      (ffDRPRegisterPacket (ffFoilFeederAnchor g) g side (s (s (ffDRPProtectedAge n))))
      (ffDRPRegisterPacket (ffFoilFeederAnchor g) g side' (s (s (ffDRPProtectedAge n)))) =
        (𝟙 : F) + (if side' then -(if side then -𝟙 else 𝟙) else (if side then -𝟙 else 𝟙)) := by
  rw [c109_packet_state g h b f n c side]
  exact c109_pair_side g h b f n c _ _ side'

/-- Zero energy of a difference forces equality (tail of `omegaHaarCompletion_pair_ext`). -/
private theorem c109_eq_of_diff_zero (p : OmegaNode TreeN.zero) (A C : H p)
    (hz : B p (omegaHaarCompletion_difference p A C) (omegaHaarCompletion_difference p A C) = 𝟘) :
    A = C := by
  have hed := (omegaHaarCompletion_pair_self_zero p _).mp hz
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  have hv := congrArg (fun U : OmegaPinnedRealEnergyCarrier p => U.potential v) hed
  change (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p A C)).potential v = 𝟘 at hv
  rw [omegaHaarCompletion_difference_pinned] at hv
  dsimp only at hv
  have he := congrArg (fun t : F => t + (omegaHaarNamedEnergyCompletion_pinned p C).potential v) hv
  change ((omegaHaarNamedEnergyCompletion_pinned p A).potential v +
    -(omegaHaarNamedEnergyCompletion_pinned p C).potential v) +
    (omegaHaarNamedEnergyCompletion_pinned p C).potential v =
      𝟘 + (omegaHaarNamedEnergyCompletion_pinned p C).potential v at he
  rw [LocalStar.sub_add_cancel',zero_add] at he
  exact he

private theorem c109_stored_poly (x y h : F) :
    x*x+y*y + -(((x+y)*h)*(x+y) + ((x+ -y)*h)*(x+ -y)) +
      -(((x+y)*h)*(x+y + -(((x+y)*h)*(𝟙+𝟙) + ((x+ -y)*h)*𝟘)) +
        ((x+ -y)*h)*(x+ -y + -(((x+y)*h)*𝟘 + ((x+ -y)*h)*(𝟙+𝟙)))) =
      (x*x+y*y)*((𝟙+ -(h+h))*(𝟙+ -(h+h))) := by
  let px := PE.var TreeN.zero
  let py := PE.var (TreeN.succ TreeN.zero)
  let ph := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
  have hc : polyCheck (px*px+py*py + -(((px+py)*ph)*(px+py) + ((px+ -py)*ph)*(px+ -py)) +
      -(((px+py)*ph)*(px+py + -(((px+py)*ph)*(PE.one+PE.one) + ((px+ -py)*ph)*PE.zero)) +
        ((px+ -py)*ph)*(px+ -py + -(((px+py)*ph)*PE.zero + ((px+ -py)*ph)*(PE.one+PE.one)))))
      ((px*px+py*py)*((PE.one+ -(ph+ph))*(PE.one+ -(ph+ph)))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y,h]) hc

/-- **Stored vector**: the fed state is exactly the protected record with coefficients
`(x+y)/2` (left packet) and `(x−y)/2` (right packet), at every horizon. -/
theorem c109_feeder_stored (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    c109State g b f n c x y =
      ffDRPStored (ffFoilFeederAnchor g) g ((x+y)*c109Half) ((x+ -y)*c109Half)
        (s (s (ffDRPProtectedAge n))) := by
  let p := ffFoilFeederAnchor g
  let j := s (s (ffDRPProtectedAge n))
  let V := c109State g b f n c x y
  let L := ffDRPRegisterPacket p g false j
  let R := ffDRPRegisterPacket p g true j
  let a := (x+y)*c109Half
  let d := (x+ -y)*c109Half
  apply c109_eq_of_diff_zero p V (ffDRPStored p g a d j)
  have hVV : B p V V = x*x+y*y := c109_feeder_total g h b f n c x y
  have hVL : B p V L = x+y := c109_feeder_pair_left g h b f n c x y
  have hVR : B p V R = x+ -y := c109_feeder_pair_right g h b f n c x y
  have hLL : B p L L = 𝟙+𝟙 := by
    have hh := c109_packet_pair g h b f n c false false
    simp only [ite_false,Bool.false_eq_true] at hh
    exact hh
  have hLR : B p L R = 𝟘 := by
    have hh := c109_packet_pair g h b f n c false true
    simp only [ite_true,ite_false,Bool.false_eq_true] at hh
    rw [hh,add_neg_cancel]
  have hRR : B p R R = 𝟙+𝟙 := by
    have hh := c109_packet_pair g h b f n c true true
    simp only [ite_true] at hh
    rw [hh,neg_neg]
  have hRL : B p R L = 𝟘 := by rw [omegaHaarCompletion_pair_comm,hLR]
  have hLV : B p L V = x+y := by rw [omegaHaarCompletion_pair_comm,hVL]
  have hRV : B p R V = x+ -y := by rw [omegaHaarCompletion_pair_comm,hVR]
  change B p (omegaHaarCompletion_add p V (omegaHaarCompletion_neg p
      (omegaHaarCompletion_add p (omegaHaarCompletion_scale p a L) (omegaHaarCompletion_scale p d R))))
    (omegaHaarCompletion_add p V (omegaHaarCompletion_neg p
      (omegaHaarCompletion_add p (omegaHaarCompletion_scale p a L) (omegaHaarCompletion_scale p d R)))) = 𝟘
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    hVV,hVL,hVR,hLL,hLR,hRR,hRL,hLV,hRV]
  exact (c109_stored_poly x y c109Half).trans
    (by rw [c109_half_double,add_neg_cancel,mul_zero,mul_zero])

private theorem c109_energy_poly (u h : F) (hh : h+h = 𝟙) :
    (u*h)*(u*h)*(𝟙+𝟙) = (u*u)*h := by
  have e : (u*h)*(u*h)*(𝟙+𝟙) = (u*u)*(h*(h+h)) := by
    let pu := PE.var TreeN.zero
    let ph := PE.var (TreeN.succ TreeN.zero)
    have hc : polyCheck ((pu*ph)*(pu*ph)*(PE.one+PE.one)) ((pu*pu)*(ph*(ph+ph))) = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [u,h]) hc
  rw [e,hh,mul_one]

/-- **Register energies** `(x+y)²/2` and `(x−y)²/2` at every horizon. -/
theorem c109_feeder_register_energies (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
        (ffDRPRegisterCut g false) (c109State g b f n c x y)) = ((x+y)*(x+y))*c109Half ∧
    E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
        (ffDRPRegisterCut g true) (c109State g b f n c x y)) = ((x+ -y)*(x+ -y))*c109Half := by
  rw [c109_feeder_stored g h b f n c x y]
  obtain ⟨hl,hr⟩ := ff_drp_protected_fixed_energy (ffFoilFeederAnchor g) g
    ((x+y)*c109Half) ((x+ -y)*c109Half) (s (s (ffDRPProtectedAge n)))
  rw [hl,hr,c109_energy_poly _ _ c109_half_double,c109_energy_poly _ _ c109_half_double]
  exact ⟨rfl,rfl⟩

private theorem c109_complete_poly (x y h : F) :
    ((x+y)*(x+y))*h+((x+ -y)*(x+ -y))*h = (x*x+y*y)*(h+h) := by
  let px := PE.var TreeN.zero
  let py := PE.var (TreeN.succ TreeN.zero)
  let ph := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
  have hc : polyCheck (((px+py)*(px+py))*ph+((px+ -py)*(px+ -py))*ph) ((px*px+py*py)*(ph+ph)) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y,h]) hc

/-- **Completeness**: the two register energies exhaust the input energy. -/
theorem c109_feeder_register_complete (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
        (ffDRPRegisterCut g false) (c109State g b f n c x y)) +
    E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
        (ffDRPRegisterCut g true) (c109State g b f n c x y)) = x*x+y*y := by
  obtain ⟨hl,hr⟩ := c109_feeder_register_energies g h b f n c x y
  rw [hl,hr,c109_complete_poly,c109_half_double,mul_one]

/-- The zero input stores the zero record. -/
theorem c109_feeder_zero_state (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) :
    c109State g b f n c 𝟘 𝟘 =
      ffDRPStored (ffFoilFeederAnchor g) g 𝟘 𝟘 (s (s (ffDRPProtectedAge n))) := by
  rw [c109_feeder_stored g h b f n c,add_zero,neg_zero,add_zero,zero_mul]

/-- The mirror input `y = x` leaves the right register exactly dark. -/
theorem c109_feeder_mirror_left (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x : F) :
    E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
        (ffDRPRegisterCut g true) (c109State g b f n c x x)) = 𝟘 := by
  rw [(c109_feeder_register_energies g h b f n c x x).2,add_neg_cancel,mul_zero,zero_mul]

/-- The mirror input `y = −x` leaves the left register exactly dark. -/
theorem c109_feeder_mirror_right (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x : F) :
    E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
        (ffDRPRegisterCut g false) (c109State g b f n c x (-x))) = 𝟘 := by
  rw [(c109_feeder_register_energies g h b f n c x (-x)).1,add_neg_cancel,mul_zero,zero_mul]

private theorem c109_quarter_poly (x y h : F) :
    (((x+y)*(x+y))*h+(((-y)+x)*((-y)+x))*h)+((((-x)+(-y))*((-x)+(-y)))*h+((y+(-x))*(y+(-x)))*h) =
      ((x*x+y*y)+(x*x+y*y))*(h+h) := by
  let px := PE.var TreeN.zero
  let py := PE.var (TreeN.succ TreeN.zero)
  let ph := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
  have hc : polyCheck ((((px+py)*(px+py))*ph+(((-py)+px)*((-py)+px))*ph)+((((-px)+(-py))*((-px)+(-py)))*ph+((py+(-px))*(py+(-px)))*ph))
      (((px*px+py*py)+(px*px+py*py))*(ph+ph)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y,h]) hc

/-- **Quarter-phase average**: over the four quarter turns `(x,y), (−y,x), (−x,−y), (y,−x)` of
the input chart, the left register energies sum to `2(x²+y²)`, i.e. average exactly half of the
total input energy `x²+y²` (the same holds for the right register by `c109_feeder_register_complete`). -/
theorem c109_feeder_quarter_average (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    let p := ffFoilFeederAnchor g
    let cut := ffDRPRegisterCut g false
    (E p (omegaHaarCompletion_reminimize p cut (c109State g b f n c x y)) +
      E p (omegaHaarCompletion_reminimize p cut (c109State g b f n c (-y) x))) +
    (E p (omegaHaarCompletion_reminimize p cut (c109State g b f n c (-x) (-y))) +
      E p (omegaHaarCompletion_reminimize p cut (c109State g b f n c y (-x)))) =
        (x*x+y*y)+(x*x+y*y) := by
  dsimp only
  rw [(c109_feeder_register_energies g h b f n c x y).1,
    (c109_feeder_register_energies g h b f n c (-y) x).1,
    (c109_feeder_register_energies g h b f n c (-x) (-y)).1,
    (c109_feeder_register_energies g h b f n c y (-x)).1,
    c109_quarter_poly,c109_half_double,mul_one]

end LocalStar.Rootless
