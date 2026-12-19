import Phase3_0212.C109Main
import Phase3_0212.CL101Spectral

/-!
Shared rational clock and finite perturbed protected preparations.
Use CL-109's rational trace directly, avoiding a second recurrence.
The asymptotic estimate and its application to CL-177 remain separate.
-/
open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CL176
open PolyId
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "E" => omegaHaarCompletion_energy

/-- At the first failed rational test, retain the previous index. -/
def scan (b : TreeN) : TreeN → Option TreeN
  | [] => none
  | _ :: n =>
    match scan b n with
    | some k => some k
    | none =>
      let x := c109Rho b (s n)
      if 𝟙 < (x+x)*x then none else some n

theorem uncrossed_none (b k : TreeN) (h : c109All (c109Uncrossed b) k) :
    scan b k = none := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    cases u
    rw [scan, ih h.1]
    exact ite_eq_left h.2

theorem retain (b k n : TreeN) (h : scan b k = some n) (m : TreeN)
    (hm : TreeN.PathLE k m) : scan b m = some n := by
  induction m with
  | nil =>
    have he := TreeN.le_antisymm hm (TreeN.zero_le k)
    rw [← he]
    exact h
  | cons u m ih =>
    cases u
    cases TreeN.le_or_lt k m with
    | inl hl =>
      rw [scan, ih hl]
    | inr hr =>
      have he := TreeN.le_antisymm hm (TreeN.succ_le_of_lt hr)
      rw [← he]
      exact h

theorem scan_first (b k : TreeN) (hk : TreeN.PathLE (s k) (r248Arity b))
    (ha : c109All (c109Uncrossed b) k) (hn : ¬ c109Uncrossed b (s k)) :
    scan b (r248Arity b) = some k := by
  apply retain b (s k) k _ _ hk
  change scan b (UnitChild.only :: k) = some k
  rw [scan, uncrossed_none b k ha]
  exact ite_eq_right hn

theorem clock_exists (g : FFLateralSite) (h : g.arity = o)
    (b : TreeN) (c : Child (r248Arity b)) :
    ∃ k, scan b (r248Arity b) = some k ∧ TreeN.PathLE (s k) (r248Arity b) ∧
      c109All (c109Uncrossed b) k ∧ ¬ c109Uncrossed b (s k) := by
  obtain ⟨k,hk,ha,hn,_⟩ := c109_doubled_clock g h b o o c
  exact ⟨k, scan_first b k hk ha hn, hk, ha, hn⟩

private theorem product (x y : F) : (x+y)*(x + -y) = x*x + -(y*y) := by
  let a := PE.var o
  let d := PE.var (s o)
  have hc : polyCheck ((a+d)*(a + -d)) (a*a + -(d*d)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y]) hc

theorem pre_sign (b k : TreeN) (c : Child (r248Arity b))
    (ha : c109All (c109Uncrossed b) k) :
    let z := r240Powers (c109Q b) k
    (𝟘 : F) < z.1 + z.2 ∧ z.1 + z.2 ≤ z.1 + -z.2 := by
  obtain ⟨hQ,hσ,hu,_⟩ := c109_Q_data b c
  have hc : (𝟘 : F) ≤ (c109Q b).1 := by
    rw [hQ, ← ofQ_zero]
    exact ofQ_le_ofQ (c109_rational_bounds b).1
  have hi := c109_inv_all (c109Q b) hc hσ hu (c109Uncrossed b)
    (fun n => (c109_test_sign b c n).1) k ha
  let z := r240Powers (c109Q b) k
  have hprod : (𝟘 : F) < (z.1+z.2)*(z.1 + -z.2) := by
    rw [product]
    exact (c109_test_sign b c k).1 (c109_all_last _ _ ha)
  have hp : (𝟘 : F) < z.1 + z.2 := by
    have hap : TreeR.RApart (z.1+z.2) 𝟘 := TreeR.apart_of_apart_mul_left (Or.inr hprod)
    exact hap.resolve_left (TreeR.not_lt_of_le (c109_nonneg_of_mul_pos hi.2.1 hprod))
  have hn : z.2 ≤ 𝟘 := by
    apply c109_le_of_sub_nonneg
    rw [zero_add]
    exact hi.1
  exact ⟨hp, TreeR.add_le_add_left _ (TreeR.le_trans hn hi.1)⟩

def param (p : TreeN → Bool) (b : TreeN) : F :=
  ofQ (TOField.eps TreeN.one * TreeR.markovSeq (K := QStar) p (r248Arity b))

theorem param_range (p : TreeN → Bool) (b : TreeN) :
    (𝟘 : F) ≤ param p b ∧ param p b < 𝟙 := by
  have hm : TreeR.markovSeq (K := QStar) p (r248Arity b) ≤ 𝟙 := by
    unfold TreeR.markovSeq
    cases p (TreeQ.findFirst p (r248Arity b)) with
    | false => exact TOField.le_of_lt TOField.zero_lt_one
    | true => exact TOField.eps_le_one _
  have ht := TOField.mul_le_mul_of_nonneg_left (TOField.eps_nonneg TreeN.one) hm
  rw [mul_one] at ht
  unfold param
  constructor
  · rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.mul_nonneg (TOField.eps_nonneg _) (TreeR.markovSeq_nonneg _ _))
  · rw [← ofQ_one]
    apply ofQ_lt_ofQ
    apply TOField.lt_of_le_of_lt ht
    rw [← TOField.eps_zero (K := QStar)]
    exact TOField.eps_succ_lt o

private theorem sums (x y t : F) :
    let w := r173RotationMul (x,y) (𝟙,t)
    w.1+w.2 = (x+y)+(x + -y)*t ∧ w.1 + -w.2 = (x + -y) + -((x+y)*t) := by
  change (x*𝟙 + -(y*t))+(y*𝟙+x*t) = _ ∧ (x*𝟙 + -(y*t)) + -(y*𝟙+x*t) = _
  rw [mul_one, mul_one]
  let a := PE.var o
  let d := PE.var (s o)
  let e := PE.var (s (s o))
  constructor
  · have hc : polyCheck ((a + -(d*e))+(d+a*e)) ((a+d)+(a + -d)*e) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,t]) hc
  · have hc : polyCheck ((a + -(d*e)) + -(d+a*e)) ((a + -d) + -((a+d)*e)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,t]) hc

theorem perturbed_sign (b k : TreeN) (c : Child (r248Arity b))
    (ha : c109All (c109Uncrossed b) k) (t : F) (ht : 𝟘 ≤ t) (ht1 : t < 𝟙) :
    let w := r173RotationMul (r240Powers (c109Q b) k) (𝟙,t)
    𝟘 < w.1+w.2 ∧ 𝟘 < w.1 + -w.2 := by
  let z := r240Powers (c109Q b) k
  obtain ⟨hu,huv⟩ := pre_sign b k c ha
  have hv := TreeR.lt_of_lt_of_le hu huv
  dsimp only
  rw [(sums z.1 z.2 t).1, (sums z.1 z.2 t).2]
  constructor
  · have hh := TreeR.add_le_add_left (z.1+z.2) (c109_mul_nonneg (TreeR.le_of_lt hv) ht)
    rw [add_zero] at hh
    exact TreeR.lt_of_lt_of_le hu hh
  · have hh := TreeR.mul_lt_mul_of_pos_left hu ht1
    rw [mul_one] at hh
    have hg := TreeR.add_lt_add_right (-((z.1+z.2)*t)) (TreeR.lt_of_lt_of_le hh huv)
    rwa [add_neg_cancel] at hg

/-- Both cuts are taken from one actual evolved, fed and protected vector. -/
def read (g : FFLateralSite) (b f m k : TreeN) (c : Child (r248Arity b)) (t : F)
    (side : Bool) : F :=
  let p := ffFoilFeederAnchor g
  let w := omegaHaarCompletion_responseIterate p (r249Base p b)
    (r249Deep p b (s b) [c]) (c109Dbl k) (ffFoilAdjacentChart p b c 𝟙 t)
  let state := ffDRPProtectedRounds p g f (ffFoilProtectedFeeder g b c w) (s m)
  E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g side) state)

theorem finite_reads (g : FFLateralSite) (h : g.arity = o)
    (b f m k : TreeN) (c : Child (r248Arity b)) (ha : c109All (c109Uncrossed b) k)
    (t : F) (ht : 𝟘 ≤ t) (ht1 : t < 𝟙) :
    let a := read g b f m k c t
    𝟘 < a false ∧ 𝟘 < a true ∧ a false + a true = 𝟙+t*t := by
  have hit := ff_foil_adjacent_actual_iterate (ffFoilFeederAnchor g) b c (c109Dbl k) 𝟙 t
  dsimp only at hit
  rw [c109_dbl_powers] at hit
  let z := r173RotationMul (r240Powers (c109Q b) k) (𝟙,t)
  have he := c109_feeder_register_energies g h b f m c z.1 z.2
  have hh := c109_feeder_register_complete g h b f m c z.1 z.2
  have hn : z.1*z.1+z.2*z.2 = 𝟙+t*t := by
    change r173RotationNorm (r173RotationMul (r240Powers (c109Q b) k) (𝟙,t)) = _
    have hu : r173RotationNorm (r240Powers (c109Q b) k) = 𝟙 :=
      c109_powers_unit _ (c109_Q_data b c).2.2.1 _
    rw [r173Rotation_norm_mul, hu, one_mul]
    change (𝟙 : F)*𝟙+t*t = _
    rw [one_mul]
  obtain ⟨hl,hr⟩ := perturbed_sign b k c ha t ht ht1
  dsimp only [read]
  rw [hit]
  exact ⟨he.1.symm ▸ TreeR.mul_pos (TreeR.mul_pos hl hl) c109_half_pos,
    he.2.symm ▸ TreeR.mul_pos (TreeR.mul_pos hr hr) c109_half_pos, hh.trans hn⟩

theorem shared_preparation (g : FFLateralSite) (h : g.arity = o)
    (b : TreeN) (c : Child (r248Arity b)) :
    ∃ k, scan b (r248Arity b) = some k ∧ c109All (c109Uncrossed b) k ∧
      ¬ c109Uncrossed b (s k) ∧ ∀ (p : TreeN → Bool) (f m : TreeN),
        let t := param p b
        let a := read g b f m k c t
        𝟘 < a false ∧ 𝟘 < a true ∧ a false + a true = 𝟙+t*t := by
  obtain ⟨k,hs,_,ha,hn⟩ := clock_exists g h b c
  exact ⟨k,hs,ha,hn,fun p f m => finite_reads g h b f m k c ha (param p b)
    (param_range p b).1 (param_range p b).2⟩

private theorem before_bound (x y c σ : F) (hu : x*x+y*y = 𝟙)
    (hq : c*c+σ*σ = 𝟙) (hc : 𝟘 ≤ c) (hd : 𝟘 ≤ x+y)
    (hn : (c*x + -(σ*y))+(σ*x+c*y) ≤ 𝟘) :
    (x+y)*(x+y) ≤ (σ*σ)*(𝟙+𝟙) := by
  let a := PE.var o
  let b := PE.var (s o)
  let d := PE.var (s (s o))
  let e := PE.var (s (s (s o)))
  have he : c*(x+y) + -((-σ)*(x + -y)) = (c*x + -(σ*y))+(σ*x+c*y) := by
    have cp : polyCheck (d*(a+b) + -((-e)*(a + -b)))
        ((d*a + -(e*b))+(e*a+d*b)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,c,σ]) cp
  have hle : c*(x+y) ≤ (-σ)*(x + -y) := by
    rw [← he] at hn
    have hh := TreeR.add_le_add_right ((-σ)*(x + -y)) hn
    rwa [add_assoc, neg_add_cancel, add_zero, zero_add] at hh
  have hs := c109_sq_le_sq (c109_mul_nonneg hc hd) hle
  rw [mul_mul_mul_comm c _ c _, mul_mul_mul_comm (-σ) _ (-σ) _, neg_mul_neg] at hs
  have norm : (x+y)*(x+y)+(x + -y)*(x + -y) = 𝟙+𝟙 := by
    have cp : polyCheck ((a+b)*(a+b)+(a + -b)*(a + -b))
        ((a*a+b*b)+(a*a+b*b)) = true := by decide +kernel
    have hh : (x+y)*(x+y)+(x + -y)*(x + -y) = (x*x+y*y)+(x*x+y*y) :=
      polyCheck_sound (ρ := lookup [x,y]) cp
    rw [hh, hu]
  have hw := TreeR.add_le_add_right ((σ*σ)*((x+y)*(x+y))) hs
  rw [← right_distrib, hq, one_mul, ← left_distrib, add_comm ((x + -y)*(x + -y)), norm] at hw
  exact hw

/-- Pre-crossing bound for the axis reference, at k rather than k+1. -/
theorem pre_bound (b k : TreeN) (c : Child (r248Arity b))
    (ha : c109All (c109Uncrossed b) k) (hn : ¬ c109Uncrossed b (s k)) :
    let z := r240Powers (c109Q b) k
    (z.1+z.2)*(z.1+z.2) ≤ ofQ (c109D b) * (𝟙+𝟙) := by
  obtain ⟨hQ,hσ,hu,hsq⟩ := c109_Q_data b c
  have hc : (𝟘 : F) ≤ (c109Q b).1 := by
    rw [hQ, ← ofQ_zero]
    exact ofQ_le_ofQ (c109_rational_bounds b).1
  have hi := c109_inv_all (c109Q b) hc hσ hu (c109Uncrossed b)
    (fun n => (c109_test_sign b c n).1) k ha
  have hnxt := c109_inv_step (c109Q b) hc hσ hu (c109Uncrossed b)
    (fun n => (c109_test_sign b c n).1) k hi (c109_all_last _ _ ha)
  have he : (r240Powers (c109Q b) (s k)).1 + (r240Powers (c109Q b) (s k)).2 ≤ 𝟘 := by
    apply c109_nonpos_of_mul_neg hnxt.2.1
    rw [product]
    exact (c109_test_sign b c (s k)).2 hn
  dsimp only
  rw [← hsq]
  exact before_bound _ _ _ _ (c109_powers_unit _ hu k) hu hc
    (TreeR.le_of_lt (pre_sign b k c ha).1) he

private theorem scaled_square {r v : F} (h : r*r ≤ v*(𝟙+𝟙)) :
    (r*r)*c109Half ≤ v := by
  have he := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h
  rw [mul_comm c109Half (r*r), mul_comm c109Half _, mul_assoc v, right_distrib, one_mul,
    c109_half_double, mul_one] at he
  exact he

private theorem perturbation (u v t d : F) (hn : u*u+v*v = 𝟙+𝟙)
    (hu : u*u ≤ d*(𝟙+𝟙)) :
    let l := ((u+v*t)*(u+v*t))*c109Half + -(t*t)
    l*l ≤ d*((𝟙+t*t)*(𝟙+t*t)) := by
  let a := PE.var o
  let b := PE.var (s o)
  let c := PE.var (s (s o))
  let r := (𝟙+ -(t*t))*u + -((-(t+t))*v)
  let w := (-(t+t))*u + (𝟙+ -(t*t))*v
  have hp : (𝟙+ -(t*t))*(𝟙+ -(t*t))+(-(t+t))*(-(t+t)) = (𝟙+t*t)*(𝟙+t*t) := by
    have hc : polyCheck ((PE.one+ -(a*a))*(PE.one+ -(a*a))+(-(a+a))*(-(a+a)))
      ((PE.one+a*a)*(PE.one+a*a)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [t]) hc
  have hnorm : r*r+w*w = ((𝟙+t*t)*(𝟙+t*t))*(𝟙+𝟙) := by
    unfold r w
    rw [r173Rotation_norm_identity, hp, hn]
  have hr : r*r ≤ ((𝟙+t*t)*(𝟙+t*t))*(𝟙+𝟙) := by
    have he := TreeR.add_le_add_left (r*r) (c109_mul_self_nonneg w)
    rwa [add_zero, hnorm] at he
  have he : (u+v*t)*(u+v*t) = u*r+(t*t)*(u*u+v*v) := by
    have hc : polyCheck ((a+b*c)*(a+b*c))
        (a*((PE.one+ -(c*c))*a + -((-(c+c))*b))+(c*c)*(a*a+b*b)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u,v,t]) hc
  have hd : (u+v*t)*(u+v*t)*c109Half + -(t*t) = (u*r)*c109Half := by
    rw [he, hn, right_distrib, mul_assoc (t*t), right_distrib, one_mul,
      c109_half_double, mul_one, add_assoc, add_neg_cancel, add_zero]
  dsimp only
  rw [hd, mul_mul_mul_comm (u*r), mul_mul_mul_comm u, mul_mul_mul_comm (u*u)]
  have hs := scaled_square hu
  have ht := scaled_square hr
  have ha := TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg
    (c109_mul_self_nonneg u) (TreeR.le_of_lt c109_half_pos)) ht
  have hb := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg (𝟙+t*t)) hs
  rw [mul_comm _ d, mul_comm _ (u*u*c109Half)] at hb
  exact TreeR.le_trans ha hb

/-- Squared unnormalized error at the finite parameter. No division by a real required. -/
theorem finite_error (g : FFLateralSite) (h : g.arity = o)
    (b f m k : TreeN) (c : Child (r248Arity b)) (ha : c109All (c109Uncrossed b) k)
    (hn : ¬ c109Uncrossed b (s k)) (t : F) :
    let err := read g b f m k c t false + -(t*t)
    err*err ≤ ofQ (c109D b) * ((𝟙+t*t)*(𝟙+t*t)) := by
  have hit := ff_foil_adjacent_actual_iterate (ffFoilFeederAnchor g) b c (c109Dbl k) 𝟙 t
  dsimp only at hit
  rw [c109_dbl_powers] at hit
  let z := r240Powers (c109Q b) k
  let w := r173RotationMul z (𝟙,t)
  have he : read g b f m k c t false = ((w.1+w.2)*(w.1+w.2))*c109Half := by
    dsimp only [read]
    rw [hit]
    exact (c109_feeder_register_energies g h b f m c w.1 w.2).1
  have hs : w.1+w.2 = (z.1+z.2)+(z.1 + -z.2)*t := (sums z.1 z.2 t).1
  have hu : z.1*z.1+z.2*z.2 = 𝟙 := c109_powers_unit _ (c109_Q_data b c).2.2.1 _
  have hp : (z.1+z.2)*(z.1+z.2)+(z.1 + -z.2)*(z.1 + -z.2) = 𝟙+𝟙 := by
    let a := PE.var o
    let b' := PE.var (s o)
    have cp : polyCheck ((a+b')*(a+b')+(a + -b')*(a + -b'))
        ((a*a+b'*b')+(a*a+b'*b')) = true := by decide +kernel
    rw [← hu]
    exact polyCheck_sound (ρ := lookup [z.1,z.2]) cp
  dsimp only
  rw [he, hs]
  exact perturbation _ _ _ _ hp (pre_bound b k c ha hn)

end LocalStar.Rootless.CL176
