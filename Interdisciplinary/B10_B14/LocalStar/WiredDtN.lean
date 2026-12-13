module

public import LocalStar.WiredClosedForm

@[expose] public section

/-!
# The reduced fixed two-port DtN matrix of the wired depth-`(m+1)` network

**Carrier.**  `Port` has exactly two elements: `Port.root` (the root word) and `Port.wired` (the
counterelectrode to which all depth-`(m+1)` words are shorted).  This is the fixed two-port
carrier; it is *not* the set of level-`(m+1)` vertices (those are all identified with
`Port.wired` by the wiring).

**Harmonic problem** (positive depth `n = m + 1` only).  Boundary data `x : Port → QStar`.
`IsHarmonicExt (m+1) x U` means: `U root = x root`, `U = x wired` on every depth-`(m+1)` word, and
Kirchhoff's law (zero net current) at every nonroot interior word.

* `hext b m x` — an explicit harmonic extension (`hext_spec`), the unique one on the network
  (`hext_unique`, derived from the grounded uniqueness of the current experiment);
* `dtn b m x` — the DtN response: at `Port.root` the net current injected into the network at the
  root, at `Port.wired` the total current injected into the network from the counterelectrode
  through **all** network edges ending at the shorted level (`counterIn`, a finite level sum
  `lvl` over the addressed depth-`m` words);
* `dtnMat b m p q := dtn b m (basis q) p` — its matrix on the fixed two-port carrier;
* `dtnMat_eq` — `Λ_{m+1} = g_{m+1} [[1,−1],[−1,1]]` with `g_{m+1} = wiredG b m = 1/R_{m+1}`;
* `dtn_apply` (linearity / matrix action), `dtnMat_symm`, `dtnMat_row_zero`, `dtn_quad`
  (quadratic form `g (x_r − x_w)^2`), `dtn_psd`, `dtn_kernel` (kernel exactly the constants),
  `dtn_conservation` (port currents sum to zero), `dtn_unit_current` (unit port current iff the
  port voltage is `R_{m+1}`).
-/

open CSR CRing TField TOField FinSum
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar.Wired

variable {b : TreeN}

/-! ## Finite level sums over addressed words -/

/-- `lvl b k f` is the finite sum of `f` over all words of depth `k` (structural recursion: the
depth-`(k+1)` words are the `c :: w` with `depth w = k`). -/
def lvl (b : TreeN) : TreeN → (Word (Child b) → QStar) → QStar
  | [], f => f []
  | _ :: k, f => lvl b k (fun w => sumC b (fun c => f (c :: w)))

theorem lvl_congr : (k : TreeN) → {f g : Word (Child b) → QStar} →
    (∀ w : Word (Child b), depth w = k → f w = g w) → lvl b k f = lvl b k g
  | [], f, g, h => h [] rfl
  | c :: k, f, g, h => by
    cases c
    exact lvl_congr k (fun w hw => sumC_congr (fun d => h (d :: w) (by
      show succ (depth w) = succ k
      rw [hw])))

theorem lvl_const : (k : TreeN) → (a : QStar) → lvl b k (fun _ => a) = pw (natCast b) k * a
  | [], a => (one_mul a).symm
  | c :: k, a => by
    show lvl b k (fun _ => sumC b (fun _ => a)) = natCast b * pw (natCast b) k * a
    rw [sumC_const, lvl_const k, mul_left_comm, mul_assoc]

/-! ## Affine invariance of the net current -/

theorem aff_sub (a s x y : QStar) : a + s * x + -(a + s * y) = s * (x + -y) := by
  rw [neg_add, add_add_add_comm, add_neg_cancel, zero_add, CRing.mul_sub]

theorem netOut_affine (a s : QStar) (V : Word (Child b) → QStar) (w : Word (Child b)) :
    netOut (fun u => a + s * V u) w = s * netOut V w := by
  unfold netOut
  rw [left_distrib]
  have h1 : down (fun u => a + s * V u) w = s * down V w := by
    unfold down
    rw [← sumC_mul_left]
    exact sumC_congr (fun c => aff_sub a s (V w) (V (c :: w)))
  rw [h1]
  cases w with
  | nil => exact congrArg (fun z => s * down V [] + z) (mul_zero s).symm
  | cons e p =>
    show s * down V (e :: p) + (a + s * V (e :: p) + -(a + s * V p)) = _
    rw [aff_sub]
    rfl

/-- Scaling the explicit unit experiment gives a `J`-experiment. -/
theorem scale_exp {n : TreeN} {U : Word (Child b) → QStar} (hU : IsExperiment n 𝟙 U) (J : QStar) :
    IsExperiment n J (fun w => 𝟘 + J * U w) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · show 𝟘 + J * U w = 𝟘
    rw [hU.ground w hw, mul_zero, zero_add]
  · rw [netOut_affine, hU.kirch w hw, one_mul]

/-! ## The harmonic problem with two-port boundary data -/

/-- The two terminals of the wired network. -/
inductive Port : Type where
  | root
  | wired

/-- Sum over the two ports. -/
def psum (f : Port → QStar) : QStar := f Port.root + f Port.wired

/-- Harmonic extension of two-port boundary data on the wired depth-`n` network. -/
structure IsHarmonicExt (n : TreeN) (x : Port → QStar) (U : Word (Child b) → QStar) : Prop where
  root : U [] = x Port.root
  level : ∀ w : Word (Child b), depth w = n → U w = x Port.wired
  harm : ∀ (e : Child b) (p : Word (Child b)), PathLT (depth (e :: p)) n → netOut U (e :: p) = 𝟘

/-- The explicit harmonic extension on the depth-`(m+1)` network. -/
def hext (b m : TreeN) (x : Port → QStar) : Word (Child b) → QStar := fun w =>
  x Port.wired + (x Port.root + -x Port.wired) * wiredG b m * wiredPot b (succ m) w

theorem hext_spec (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) :
    IsHarmonicExt (succ m) x (hext b m x) := by
  have hE := wiredPot_exp hb (succ m)
  refine ⟨?_, fun w hw => ?_, fun e p hp => ?_⟩
  · show x Port.wired + (x Port.root + -x Port.wired) * wiredG b m * wiredR b (succ m) = _
    rw [mul_assoc, wiredG_mul_wiredR hb m, mul_one, add_comm, sub_add_cancel']
  · show x Port.wired + (x Port.root + -x Port.wired) * wiredG b m * wiredPot b (succ m) w = _
    rw [hE.ground w hw, mul_zero, add_zero]
  · show netOut (fun u => x Port.wired + (x Port.root + -x Port.wired) * wiredG b m *
      wiredPot b (succ m) u) (e :: p) = 𝟘
    rw [netOut_affine, hE.kirch (e :: p) hp]
    show _ * (𝟙 * 𝟘) = 𝟘
    rw [mul_zero, mul_zero]

/-- **Uniqueness of the harmonic extension** on the depth-`(m+1)` network (every word of depth
`≤ m+1`). -/
theorem hext_unique (hb : PathLT TreeN.zero b) {m : TreeN} {x : Port → QStar}
    {U : Word (Child b) → QStar} (hU : IsHarmonicExt (succ m) x U) (w : Word (Child b))
    (hw : PathLE (depth w) (succ m)) : U w = hext b m x w := by
  let J := netOut U []
  have hV : IsExperiment (succ m) J (fun u => -x Port.wired + 𝟙 * U u) := by
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · show -x Port.wired + 𝟙 * U u = 𝟘
      rw [hU.level u hu, one_mul, neg_add_cancel]
    · rw [netOut_affine, one_mul]
      cases u with
      | nil => exact (mul_one J).symm
      | cons e p =>
        rw [hU.harm e p hu]
        exact (mul_zero J).symm
  have hR := exp_root hb hV
  have hW := scale_exp (wiredPot_exp hb (succ m)) J
  have e := exp_unique hb hV hW w hw
  -- `x_r − x_w = J R_{m+1}`, hence `J = (x_r − x_w) g_{m+1}`.
  have hR' : x Port.root + -x Port.wired = J * wiredR b (succ m) := by
    rw [← hR]
    show x Port.root + -x Port.wired = -x Port.wired + 𝟙 * U []
    rw [hU.root, one_mul, add_comm]
  have hJ : (x Port.root + -x Port.wired) * wiredG b m = J := by
    rw [hR', mul_assoc, mul_comm (wiredR b (succ m)), wiredG_mul_wiredR hb m, mul_one]
  have e2 : U w = x Port.wired + (-x Port.wired + 𝟙 * U w) := by
    rw [one_mul, ← add_assoc, add_neg_cancel, zero_add]
  rw [e2, e, zero_add, ← hJ]
  rfl

/-! ## The DtN response and its matrix -/

/-- Total current injected into the depth-`(m+1)` network from the counterelectrode, through all
network edges `w → c :: w` with `depth w = m` (whose child end is shorted to the counterelectrode). -/
def counterIn (b m : TreeN) (U : Word (Child b) → QStar) : QStar :=
  lvl b m (fun w => sumC b (fun c => U (c :: w) + -U w))

/-- **The DtN response** of the depth-`(m+1)` wired network: port currents produced by the
harmonic extension of the port potentials `x`. -/
def dtn (b m : TreeN) (x : Port → QStar) : Port → QStar
  | Port.root => netOut (hext b m x) []
  | Port.wired => counterIn b m (hext b m x)

theorem dtn_root (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) :
    dtn b m x Port.root = wiredG b m * (x Port.root + -x Port.wired) := by
  show netOut (fun u => x Port.wired + (x Port.root + -x Port.wired) * wiredG b m *
    wiredPot b (succ m) u) [] = _
  rw [netOut_affine, (wiredPot_exp hb (succ m)).kirch [] (TreeN.zero_lt_succ m)]
  show _ * (𝟙 * 𝟙) = _
  rw [mul_one, mul_one, mul_comm]

theorem dtn_wired (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) :
    dtn b m x Port.wired = -(wiredG b m * (x Port.root + -x Port.wired)) := by
  show lvl b m (fun w => sumC b (fun c => hext b m x (c :: w) + -hext b m x w)) = _
  let s := (x Port.root + -x Port.wired) * wiredG b m
  have hc : ∀ w : Word (Child b), depth w = m →
      sumC b (fun c => hext b m x (c :: w) + -hext b m x w) =
      natCast b * (s * -pw (binv b) (succ m)) := by
    intro w hw
    rw [← sumC_const]
    apply sumC_congr
    intro c
    show x Port.wired + s * wiredPot b (succ m) (c :: w) +
      -(x Port.wired + s * wiredPot b (succ m) w) = _
    rw [aff_sub]
    show s * (phi b (succ m) (succ (depth w)) + -phi b (succ m) (depth w)) = _
    rw [← neg_sub_eq (phi b (succ m) (depth w)), hw, phi_drop (succ m) m (TreeN.lt_succ_self m)]
  have e : pw (natCast b) m * natCast b * pw (binv b) (succ m) = 𝟙 := by
    rw [mul_comm (pw (natCast b) m), ← pw_succ, ← pw_mul, natCast_mul_binv hb, pw_one_base]
  rw [lvl_congr m hc, lvl_const, ← mul_assoc, mul_neg, mul_neg, mul_comm s, ← mul_assoc, e,
    one_mul]
  show -((x Port.root + -x Port.wired) * wiredG b m) = _
  rw [mul_comm]

/-- Port basis vectors. -/
def basis : Port → Port → QStar
  | Port.root, Port.root => 𝟙
  | Port.root, Port.wired => 𝟘
  | Port.wired, Port.root => 𝟘
  | Port.wired, Port.wired => 𝟙

/-- The two-port Laplacian pattern `g [[1,−1],[−1,1]]`. -/
def twoPort (g : QStar) : Port → Port → QStar
  | Port.root, Port.root => g
  | Port.root, Port.wired => -g
  | Port.wired, Port.root => -g
  | Port.wired, Port.wired => g

/-- **The reduced fixed two-port DtN matrix** of the depth-`(m+1)` wired network. -/
def dtnMat (b m : TreeN) (p q : Port) : QStar := dtn b m (basis q) p

/-- **`Λ_{m+1} = g_{m+1} [[1,−1],[−1,1]]`, `g_{m+1} = 1/R_{m+1}`.** -/
theorem dtnMat_eq (hb : PathLT TreeN.zero b) (m : TreeN) (p q : Port) :
    dtnMat b m p q = twoPort (wiredG b m) p q := by
  cases p with
  | root =>
    unfold dtnMat
    rw [dtn_root hb]
    cases q with
    | root =>
      show wiredG b m * (𝟙 + -𝟘) = wiredG b m
      rw [neg_zero, add_zero, mul_one]
    | wired =>
      show wiredG b m * (𝟘 + -𝟙) = -wiredG b m
      rw [zero_add, mul_neg, mul_one]
  | wired =>
    unfold dtnMat
    rw [dtn_wired hb]
    cases q with
    | root =>
      show -(wiredG b m * (𝟙 + -𝟘)) = -wiredG b m
      rw [neg_zero, add_zero, mul_one]
    | wired =>
      show -(wiredG b m * (𝟘 + -𝟙)) = wiredG b m
      rw [zero_add, mul_neg, mul_one, neg_neg]

/-- Matrix action: the DtN response is the matrix `twoPort g` applied to the port potentials. -/
theorem dtn_apply (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) (p : Port) :
    dtn b m x p = psum (fun q => twoPort (wiredG b m) p q * x q) := by
  unfold psum
  cases p with
  | root =>
    rw [dtn_root hb]
    show wiredG b m * (x Port.root + -x Port.wired) =
      wiredG b m * x Port.root + -wiredG b m * x Port.wired
    rw [CRing.mul_sub, neg_mul]
  | wired =>
    rw [dtn_wired hb]
    show -(wiredG b m * (x Port.root + -x Port.wired)) =
      -wiredG b m * x Port.root + wiredG b m * x Port.wired
    rw [CRing.mul_sub, neg_add, neg_neg, neg_mul]

theorem twoPort_symm (g : QStar) (p q : Port) : twoPort g p q = twoPort g q p := by
  cases p <;> cases q <;> rfl

theorem twoPort_row_zero (g : QStar) (p : Port) : psum (twoPort g p) = 𝟘 := by
  cases p with
  | root => exact add_neg_cancel g
  | wired => exact neg_add_cancel g

theorem dtnMat_symm (hb : PathLT TreeN.zero b) (m : TreeN) (p q : Port) :
    dtnMat b m p q = dtnMat b m q p := by
  rw [dtnMat_eq hb, dtnMat_eq hb, twoPort_symm]

/-- Zero row sums. -/
theorem dtnMat_row_zero (hb : PathLT TreeN.zero b) (m : TreeN) (p : Port) :
    psum (dtnMat b m p) = 𝟘 := by
  unfold psum
  rw [dtnMat_eq hb, dtnMat_eq hb]
  exact twoPort_row_zero _ p

/-- The quadratic form of the two-port response: `⟨x, Λ x⟩ = g (x_r − x_w)^2`. -/
theorem dtn_quad (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) :
    psum (fun p => x p * dtn b m x p) =
      wiredG b m * ((x Port.root + -x Port.wired) * (x Port.root + -x Port.wired)) := by
  unfold psum
  show x Port.root * dtn b m x Port.root + x Port.wired * dtn b m x Port.wired = _
  rw [dtn_root hb, dtn_wired hb, mul_neg, ← neg_mul, ← right_distrib, mul_left_comm]

/-- Positive semidefiniteness on the two-port carrier. -/
theorem dtn_psd (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) :
    𝟘 ≤ psum (fun p => x p * dtn b m x p) := by
  rw [dtn_quad hb]
  exact mul_nonneg (le_of_lt (wiredG_pos hb m)) (mul_self_nonneg _)

/-- Exact kernel of the quadratic form on the two-port carrier: the constant port potentials. -/
theorem dtn_kernel (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) :
    psum (fun p => x p * dtn b m x p) = 𝟘 ↔ x Port.root = x Port.wired := by
  rw [dtn_quad hb]
  constructor
  · intro h
    have h1 := eq_zero_of_mul_eq_zero_left (ne_zero_of_pos (wiredG_pos hb m)) h
    exact (sub_eq_zero_iff _ _).mp (eq_zero_of_mul_self_eq_zero h1)
  · intro h
    rw [h, add_neg_cancel, mul_zero, mul_zero]

/-- Port-current normalization: the two port currents sum to zero (current conservation). -/
theorem dtn_conservation (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) :
    psum (dtn b m x) = 𝟘 := by
  unfold psum
  rw [dtn_root hb, dtn_wired hb, add_neg_cancel]

/-- Unit port current at the root occurs exactly at port voltage `R_{m+1}`. -/
theorem dtn_unit_current (hb : PathLT TreeN.zero b) (m : TreeN) (x : Port → QStar) :
    dtn b m x Port.root = 𝟙 ↔ x Port.root + -x Port.wired = wiredR b (succ m) := by
  rw [dtn_root hb]
  constructor
  · intro h
    calc x Port.root + -x Port.wired
        = (x Port.root + -x Port.wired) * (wiredG b m * wiredR b (succ m)) := by
          rw [wiredG_mul_wiredR hb m, mul_one]
      _ = wiredG b m * (x Port.root + -x Port.wired) * wiredR b (succ m) := by
          rw [mul_left_comm, ← mul_assoc]
      _ = wiredR b (succ m) := by rw [h, one_mul]
  · intro h
    rw [h]
    exact wiredG_mul_wiredR hb m

end LocalStar.Wired
end
