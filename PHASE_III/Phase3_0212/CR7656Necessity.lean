import Phase3_0212.CL104Outlet
-- CR-claude-7656f2a1db9f4bba949462ae70741419 (claim dbd5766cf432499dba884a8c3f9abdb7): accepted candidate file candidates/CR-claude-7656f2a1db9f4bba949462ae70741419/dbd5766cf432499dba884a8c3f9abdb7/Necessity.lean, body verbatim; integrated as native module Phase3_0212.CR7656Necessity.

open CSR CRing TField TOField TreeR

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "C" => ffFoilAdjacentChart
local notation "u" => fun p => cl104U p cl104WitnessSite cl104WitnessChild

def c104NativeTick (p : N) (b : TreeN) (c : Child (r248Arity b)) : H p → H p :=
    omegaHaarCompletion_responseIterate p (r249Base p b)
        (r249Deep p b (TreeN.succ b) [c]) cl104Two

def c104NativeOrbit (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) (x : H p) : H p :=
    UnaryPath.iterate (c104NativeTick p b c) n x

theorem c104_native_plane_invariant (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n : TreeN) (x y : F) :
    ∃ s t : F, c104NativeOrbit p b c n (C p b c x y) = C p b c s t := by
    induction n with
    | nil => exact ⟨x,y,rfl⟩
    | cons h n ih =>
        cases h
        obtain ⟨s,t,ht⟩ := ih
        change ∃ v w : F, c104NativeTick p b c (c104NativeOrbit p b c n (C p b c x y)) = C p b c v w
        rw [ht,c104NativeTick,cl104_two_tick_chart]
        exact ⟨_,_,rfl⟩

theorem c104_native_orthogonal_read_zero (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n : TreeN) (x y : F) (z : H p)
    (hx : B p z (r249Eta p b [c]) = 𝟘)
    (hy : B p z (ffFoilAdjacentJ p b c (r249Eta p b [c])) = 𝟘) :
    B p z (c104NativeOrbit p b c n (C p b c x y)) = 𝟘 := by
    obtain ⟨s,t,hs⟩ := c104_native_plane_invariant p b c n x y
    rw [hs]
    change B p z (omegaHaarCompletion_add p (omegaHaarCompletion_scale p s (r249Eta p b [c]))
      (omegaHaarCompletion_scale p t (ffFoilAdjacentJ p b c (r249Eta p b [c])))) = 𝟘
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,hx,hy,mul_zero,mul_zero,add_zero]

def c104FoilRead (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) : F :=
    (ffFoilAdjacentRead p b c
      (P p (r249Base p b) (c104NativeOrbit p b c n (C p b c 𝟙 𝟘)))).1

def c104OutletRead (p : N) (b n : TreeN) : F :=
    B p (u p) (P p (ffBufferRead cl104WitnessSite.node cl104WitnessSite.arity cl104WitnessChild)
      (cl104Orbit p cl104WitnessSite cl104WitnessChild b n (u p)))

theorem c104_outlet_read_power (p : N) (b n : TreeN) :
    c104OutletRead p b n = cl104Pow (cl104A b) n := by
    unfold c104OutletRead
    rw [cl104_cut_orbit_u p _ _ cl104_witness_separate.1 cl104_witness_separate.2,
        omegaHaarCompletion_pair_scale_right,cl104_gUU,mul_one]

theorem c104_common_first_read (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    c104FoilRead p b c (TreeN.succ TreeN.zero) =
      c104OutletRead p b (TreeN.succ TreeN.zero) := by
    rw [c104_outlet_read_power]
    change (ffFoilAdjacentRead p b c (P p (r249Base p b) (c104NativeTick p b c (C p b c 𝟙 𝟘)))).1 =
      cl104A b * 𝟙
    rw [c104NativeTick,cl104_two_tick_chart,ff_foil_base_cut_on_chart,ff_foil_adjacent_read_chart,
        mul_zero,neg_zero,add_zero]

theorem c104_native_orbit_succ (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) (x : H p) :
    c104NativeOrbit p b c (TreeN.succ n) x =
      c104NativeTick p b c (c104NativeOrbit p b c n x) := rfl

theorem c104_native_orbit_zero (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :
    c104NativeOrbit p b c TreeN.zero x = x := rfl

theorem c104_next_read_gap (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    c104FoilRead p b c cl104Two + ofQ (cl104BetaSqQ b) = c104OutletRead p b cl104Two := by
    unfold c104FoilRead
    rw [c104_native_orbit_succ,c104_native_orbit_succ,c104_native_orbit_zero,c104NativeTick,
        cl104_two_tick_chart,mul_one,mul_zero,neg_zero,add_zero,mul_one,mul_zero,add_zero,
        cl104_two_tick_chart,ff_foil_base_cut_on_chart,ff_foil_adjacent_read_chart,
        c104_outlet_read_power,← cl104_beta_sq_rational]
    change cl104A b * cl104A b + -(cl104Beta b * cl104Beta b) +
      cl104Beta b * cl104Beta b = cl104A b * (cl104A b * 𝟙)
    rw [mul_one,add_assoc,neg_add_cancel,add_zero]

theorem c104_next_read_strict (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    c104FoilRead p b c cl104Two < c104OutletRead p b cl104Two := by
    have hp : (𝟘 : F) < ofQ (cl104BetaSqQ b) := by
        rw [← ofQ_zero (K := QStar)]
        exact ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h := TreeR.add_lt_add_right (c104FoilRead p b c cl104Two) hp
    rw [zero_add,add_comm (ofQ (cl104BetaSqQ b)),c104_next_read_gap] at h
    exact h

theorem c104_no_read_equivalent_outlet (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    ¬ (∀ n, c104FoilRead p b c n = c104OutletRead p b n) := by
    intro h
    have hs := c104_next_read_strict p b c
    rw [h cl104Two] at hs
    exact TreeR.lt_irrefl _ hs

end LocalStar.Rootless
