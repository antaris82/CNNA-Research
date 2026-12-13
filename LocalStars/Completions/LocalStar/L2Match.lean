module

public import LocalStar.EnergySpace

@[expose] public section

/-!
# Task 06 — C9/D13. The matched tracked `ℓ²` completion and the energy form on it

* `l2Form b` — the finite vertex pairing `S₀ = pair0` as a `PosForm` (proved bilinearity,
  symmetry, positivity and witness independence).  `L2C b := Comp (l2Form b)` is the **tracked
  `ℓ²` completion** of `F₀(b)` (same modulated-Cauchy construction as `H₀^E`).
* `formForm b := E₀ + S₀` — the form-norm `‖u‖₂² + E₀(u)`; `FD b := Comp (formForm b)`.
* `PosForm.Dom Q₁ Q₂ r` — the proved finite domination `Q₁ ≤ 2^r Q₂` on `F₀(b)`.  It transfers
  modulated Cauchy data (`MC.transfer`, modulus `k ↦ mod (r+k)`) and the null relation, hence gives a
  well-defined map `Comp.transfer : Comp Q₂ → Comp Q₁`, compatible with `embed`, `add`, `neg`, and
  with explicit `TreeRStar` bounds for the completed forms (`cnorm2_transfer_le/ge`).

**Results.**
* For **every** `b`: `E₀ ≤ 2(b+1) S₀` (A3 upper bound) gives a continuous extension of the energy
  to the tracked `ℓ²` completion (`l2Energy`, `l2Energy_le`), and the form-norm completion `FD b` is
  identified with `L2C b` by mutually inverse transfer maps (`fd_l2_left/right`).  In particular the
  canonical map `FD b → L2C b` is **injective** (`form_closable`): the energy form, with domain the
  whole tracked `ℓ²` completion, is closed in the tracked sense (`fdNorm_split`: the completed form
  norm is the completed `ℓ²` norm plus the completed energy).
* For `b ≥ 2`: also `S₀ ≤ 2(b+1) E₀`, so `H₀^E ≅ L2C b` (`he_l2_left/right`) and
  `c_b ‖z‖² ≤ 𝓔(z) ≤ C_b ‖z‖²` on the tracked `ℓ²` completion (`l2Energy_ge`).
* Completeness is the **tracked** completeness of `Tower` (any `PosForm`); no unrestricted sequential
  completeness of quotient classes is claimed.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ maxN)
open Word (depth)

namespace LocalStar

namespace Energy

open FTree Ground

variable {b : TreeN}

/-! ## The vertex pairing as a finite positive form -/

theorem pair0_congr {u u' v v' : FinPot b} (hu : FinPot.Eqv u u') (hv : FinPot.Eqv v v') :
    pair0 u v = pair0 u' v' := by
  have hn : VanishFrom u.fn (succ (TreeN.maxN u'.dep v'.dep)) := fun x hx => by
    rw [hu x]
    exact vanishFrom_mono u'.vanishFrom (succ_le_succ' (TreeN.le_maxN_left _ _)) x hx
  rw [pair0_eq hn]
  exact sumL_congr fun x _ => by rw [hu x, hv x]

theorem pair0_add_left (u w v : FinPot b) : pair0 (u.add w) v = pair0 u v + pair0 w v := by
  let n := TreeN.maxN u.dep w.dep
  have hu : VanishFrom u.fn (succ n) :=
    vanishFrom_mono u.vanishFrom (succ_le_succ' (TreeN.le_maxN_left _ _))
  have hw : VanishFrom w.fn (succ n) :=
    vanishFrom_mono w.vanishFrom (succ_le_succ' (TreeN.le_maxN_right _ _))
  rw [pair0_eq (u := u.add w) (vanishFrom_add hu hw), pair0_eq hu, pair0_eq hw]
  unfold pairT
  rw [← sumL_add]
  exact sumL_congr fun x _ => right_distrib _ _ _

theorem pair0_smul_left (a : QStar) (u v : FinPot b) : pair0 (u.smul a) v = a * pair0 u v := by
  have hu := u.vanishFrom
  rw [pair0_eq (u := u.smul a) (vanishFrom_smul a hu), pair0_eq hu]
  unfold pairT
  rw [← sumL_mul_left]
  exact sumL_congr fun x _ => mul_assoc _ _ _

theorem pair0_neg_left (u v : FinPot b) : pair0 u.neg v = -pair0 u v := by
  have hu := u.vanishFrom
  rw [pair0_eq (u := u.neg) (vanishFrom_neg hu), pair0_eq hu]
  unfold pairT
  rw [← sumL_neg]
  exact sumL_congr fun x _ => neg_mul _ _

/-- **The vertex pairing `S₀` as a finite positive form.** -/
def l2Form (b : TreeN) : PosForm b where
  form := pair0
  comm := pair0_comm
  add_left := pair0_add_left
  smul_left := pair0_smul_left
  neg_left := pair0_neg_left
  nonneg := pair0_nonneg
  congr := pair0_congr

theorem l2Form_sq (u : FinPot b) : (l2Form b).sq u = pair0 u u := rfl

/-- `S₀` is definite on `F₀(b)` (every `b`). -/
theorem l2Form_definite : (l2Form b).Definite := fun u h x => by
  have h1 := sq_le_pair0 u x
  rw [show pair0 u u = 𝟘 from h] at h1
  exact eq_zero_of_mul_self_eq_zero (le_antisymm h1 (mul_self_nonneg _))

/-- **The tracked `ℓ²` completion** of `F₀(b)`. -/
abbrev L2C (b : TreeN) : Type := Comp (l2Form b)

/-- The sum of two finite positive forms. -/
def PosForm.plus (Q₁ Q₂ : PosForm b) : PosForm b where
  form := fun u v => Q₁.form u v + Q₂.form u v
  comm := fun u v => by rw [Q₁.comm, Q₂.comm]
  add_left := fun u w v => by
    rw [Q₁.add_left, Q₂.add_left]
    exact add_add_add_comm _ _ _ _
  smul_left := fun a u v => by rw [Q₁.smul_left, Q₂.smul_left, left_distrib]
  neg_left := fun u v => by rw [Q₁.neg_left, Q₂.neg_left, neg_add]
  nonneg := fun u => le_trans (le_of_eq (add_zero 𝟘).symm) (add_le_add (Q₁.nonneg u) (Q₂.nonneg u))
  congr := fun hu hv => by rw [Q₁.congr hu hv, Q₂.congr hu hv]

/-- **The form norm** `‖u‖₂² + E₀(u)` (as the bilinear form `ebil0 + pair0`). -/
def formForm (b : TreeN) : PosForm b := PosForm.plus (energyForm b) (l2Form b)

/-- **The form-norm completion** (the completed form domain). -/
abbrev FD (b : TreeN) : Type := Comp (formForm b)

/-! ## Domination and transfer of tracked Cauchy data -/

/-- Proved finite domination `Q₁ ≤ 2^r · Q₂` on `F₀(b)`. -/
def PosForm.Dom (Q₁ Q₂ : PosForm b) (r : TreeN) : Prop :=
  ∀ u : FinPot b, Q₁.sq u ≤ natCast (twoPow r) * Q₂.sq u

theorem dom_of_le {Q₁ Q₂ : PosForm b} {q : QStar} {r : TreeN} (hq : q ≤ natCast (twoPow r))
    (h : ∀ u, Q₁.sq u ≤ q * Q₂.sq u) : Q₁.Dom Q₂ r := fun u =>
  le_trans (h u) (mul_le_mul_of_nonneg_right (Q₂.nonneg u) hq)

theorem le_twoPow_arch (q : QStar) : q ≤ natCast (twoPow (archBound q)) :=
  le_trans (le_archBound _) (natCast_le (TreeN.le_of_lt (lt_twoPow _)))

theorem one_le_twoPow_zero : (𝟙 : QStar) ≤ natCast (twoPow TreeN.zero) := by
  have h := natCast_le (K := QStar) (TreeN.succ_le_of_lt (lt_twoPow TreeN.zero))
  rw [show natCast (K := QStar) (succ TreeN.zero) = natCast TreeN.one from rfl, natCast_one] at h
  exact h

/-- Explicit modulus transfer: `Q₂(u) ≤ 2^{−(r+k)}·2^{−(r+k)}` implies `Q₁(u) ≤ 2^{−k}·2^{−k}`. -/
theorem dom_small {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) {u : FinPot b} {k : TreeN}
    (hu : Q₂.sq u ≤ eps (r + k) * eps (r + k)) : Q₁.sq u ≤ eps k * eps k := by
  refine le_trans (h u) (le_trans (mul_le_mul_of_nonneg_left (natCast_nonneg _) hu) ?_)
  have e : natCast (K := QStar) (twoPow r) * (eps (r + k) * eps (r + k)) =
      (natCast (twoPow r) * eps r) * (eps k * eps (r + k)) := by
    rw [eps_add r k, mul_assoc (natCast (twoPow r)) (eps r), mul_assoc (eps r) (eps k)]
  rw [e, natCast_twoPow_mul_eps, one_mul]
  exact mul_le_mul_of_nonneg_left (eps_nonneg k) (eps_le_eps (TreeN.le_add_left k r))

/-- Transfer of modulated Cauchy data along a domination (same sequence, shifted modulus). -/
def MC.transfer {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) (X : MC Q₂) : MC Q₁ :=
  ⟨X.seq, fun k => X.mod (r + k), fun k i j hi hj => dom_small h (X.cauchy (r + k) i j hi hj)⟩

theorem MC.transfer_resp {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) {X Y : MC Q₂}
    (hXY : MRel Q₂ X Y) : MRel Q₁ (MC.transfer h X) (MC.transfer h Y) := fun k => by
  obtain ⟨N, hN⟩ := hXY (r + k)
  exact ⟨N, fun n hn => dom_small h (hN n hn)⟩

/-- Classes with pointwise equal sequences coincide (moduli are irrelevant). -/
theorem cls_eq_of_seq {Q : PosForm b} {X Y : MC Q} (h : ∀ n, X.seq n = Y.seq n) : cls X = cls Y :=
  Quotient.sound fun k => ⟨TreeN.zero, fun n _ => by
    show Q.sq ((X.seq n).sub (Y.seq n)) ≤ _
    rw [h n, Q.sq_sub_self]
    exact epsq_nonneg k⟩

/-- **The transfer map** `Comp Q₂ → Comp Q₁` of a domination `Q₁ ≤ 2^r Q₂`. -/
def Comp.transfer {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) : Comp Q₂ → Comp Q₁ :=
  Quotient.lift (fun X => cls (MC.transfer h X)) (fun _ _ hXY => Quotient.sound (MC.transfer_resp h hXY))

theorem transfer_cls {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) (X : MC Q₂) :
    Comp.transfer h (cls X) = cls (MC.transfer h X) := rfl

theorem transfer_embed {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) (u : FinPot b) :
    Comp.transfer h (embed Q₂ u) = embed Q₁ u := cls_eq_of_seq fun _ => rfl

theorem transfer_add {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) (x y : Comp Q₂) :
    Comp.transfer h (Comp.add x y) = Comp.add (Comp.transfer h x) (Comp.transfer h y) := by
  refine Quotient.ind (motive := fun x => Comp.transfer h (Comp.add x y) =
    Comp.add (Comp.transfer h x) (Comp.transfer h y)) (fun X => ?_) x
  refine Quotient.ind (motive := fun y => Comp.transfer h (Comp.add (cls X) y) =
    Comp.add (Comp.transfer h (cls X)) (Comp.transfer h y)) (fun Y => ?_) y
  exact cls_eq_of_seq fun _ => rfl

theorem transfer_neg {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) (x : Comp Q₂) :
    Comp.transfer h (Comp.neg x) = Comp.neg (Comp.transfer h x) := by
  refine Quotient.ind (motive := fun x => Comp.transfer h (Comp.neg x) =
    Comp.neg (Comp.transfer h x)) (fun X => ?_) x
  exact cls_eq_of_seq fun _ => rfl

/-- Two transfers in opposite directions are mutually inverse. -/
theorem transfer_transfer {Q₁ Q₂ : PosForm b} {r s : TreeN} (h : Q₁.Dom Q₂ r) (h' : Q₂.Dom Q₁ s)
    (x : Comp Q₂) : Comp.transfer h' (Comp.transfer h x) = x := by
  refine Quotient.ind (motive := fun x => Comp.transfer h' (Comp.transfer h x) = x) (fun X => ?_) x
  exact cls_eq_of_seq fun _ => rfl

/-- A transfer map is injective whenever a reverse domination exists. -/
theorem transfer_injective {Q₁ Q₂ : PosForm b} {r s : TreeN} (h : Q₁.Dom Q₂ r) (h' : Q₂.Dom Q₁ s)
    {x y : Comp Q₂} (hxy : Comp.transfer h x = Comp.transfer h y) : x = y := by
  rw [← transfer_transfer h h' x, ← transfer_transfer h h' y, hxy]

/-! ## Real comparison of completed forms -/

/-- Pointwise eventual rational comparison of Cauchy data gives a real comparison. -/
theorem mkR_le_mkR {c d : CSeq QStar} (M : TreeN) (h : ∀ n, PathLE M n → c.seq n ≤ d.seq n) :
    mkR c ≤ mkR d := by
  show RNonneg (mkR d + -mkR c)
  exact rnonneg_mk (c := addSeq d (negSeq c))
    (seqNonneg_of_eventually_nonneg M fun n hn => sub_nonneg_of_le (h n hn))

theorem ofQ_mul_mkR (q : QStar) (c : CSeq QStar) : ofQ q * mkR c = mkR (mulSeq (constSeq q) c) := rfl

/-- **Upper comparison** of the completed forms under a transfer. -/
theorem cnorm2_transfer_le {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) {q : QStar}
    (hq : ∀ u, Q₁.sq u ≤ q * Q₂.sq u) (x : Comp Q₂) :
    cnorm2 (Comp.transfer h x) ≤ ofQ q * cnorm2 x := by
  refine Quotient.ind (motive := fun x => cnorm2 (Comp.transfer h x) ≤ ofQ q * cnorm2 x)
    (fun X => ?_) x
  show mkR _ ≤ ofQ q * mkR _
  rw [ofQ_mul_mkR]
  exact mkR_le_mkR TreeN.zero fun n _ => hq (X.seq n)

/-- **Lower comparison** of the completed forms under a transfer. -/
theorem cnorm2_transfer_ge {Q₁ Q₂ : PosForm b} {r : TreeN} (h : Q₁.Dom Q₂ r) {q : QStar}
    (hq : ∀ u, q * Q₂.sq u ≤ Q₁.sq u) (x : Comp Q₂) :
    ofQ q * cnorm2 x ≤ cnorm2 (Comp.transfer h x) := by
  refine Quotient.ind (motive := fun x => ofQ q * cnorm2 x ≤ cnorm2 (Comp.transfer h x))
    (fun X => ?_) x
  show ofQ q * mkR _ ≤ mkR _
  rw [ofQ_mul_mkR]
  exact mkR_le_mkR TreeN.zero fun n _ => hq (X.seq n)

/-! ## The energy on the tracked `ℓ²` completion (every `b`) -/

/-- `E₀ ≤ 2^r S₀` with `r = evalExp b` (every `b`). -/
theorem dom_energy_l2 (b : TreeN) : (energyForm b).Dom (l2Form b) (evalExp b) :=
  dom_of_le (le_twoPow_arch (cUp b)) coercive_upper

/-- The (continuous) passage from the tracked `ℓ²` completion to the energy completion. -/
def l2ToHE (b : TreeN) : L2C b → HE b := Comp.transfer (dom_energy_l2 b)

/-- **The completed energy pairing on the tracked `ℓ²` completion.** -/
def l2EPair (z w : L2C b) : TreeRStar := cpair (l2ToHE b z) (l2ToHE b w)

/-- The completed energy on the tracked `ℓ²` completion. -/
def l2Energy (z : L2C b) : TreeRStar := l2EPair z z

theorem l2EPair_comm (z w : L2C b) : l2EPair z w = l2EPair w z := cpair_comm _ _

theorem l2EPair_add_left (z z' w : L2C b) :
    l2EPair (Comp.add z z') w = l2EPair z w + l2EPair z' w := by
  unfold l2EPair l2ToHE
  rw [transfer_add]
  exact cpair_add_left _ _ _

theorem l2EPair_neg_left (z w : L2C b) : l2EPair (Comp.neg z) w = -l2EPair z w := by
  unfold l2EPair l2ToHE
  rw [transfer_neg]
  exact cpair_neg_left _ _

theorem l2Energy_nonneg (z : L2C b) : (𝟘 : TreeRStar) ≤ l2Energy z := cnorm2_nonneg _

/-- The completed energy extends the finite edge polarization. -/
theorem l2EPair_embed (u v : FinPot b) :
    l2EPair (embed (l2Form b) u) (embed (l2Form b) v) = ofQ (ebil0 u v) := by
  unfold l2EPair l2ToHE
  rw [transfer_embed, transfer_embed]
  exact cpair_embed u v

/-- **Boundedness of the energy on the tracked `ℓ²` completion**: `𝓔(z) ≤ 2(b+1) ‖z‖²`. -/
theorem l2Energy_le (z : L2C b) : l2Energy z ≤ ofQ (cUp b) * cnorm2 z :=
  cnorm2_transfer_le (dom_energy_l2 b) coercive_upper z

/-! ## The form-norm completion equals the tracked `ℓ²` completion (every `b`) -/

theorem dom_l2_form (b : TreeN) : (l2Form b).Dom (formForm b) TreeN.zero :=
  dom_of_le one_le_twoPow_zero fun u => by
    rw [one_mul]
    show pair0 u u ≤ energy0 u + pair0 u u
    have h := add_le_add_right (pair0 u u) (energy0_nonneg u)
    rw [zero_add] at h
    exact h

theorem form_le_l2 (u : FinPot b) : (formForm b).sq u ≤ (cUp b + 𝟙) * (l2Form b).sq u := by
  show energy0 u + pair0 u u ≤ (cUp b + 𝟙) * pair0 u u
  rw [right_distrib, one_mul]
  exact add_le_add_right _ (coercive_upper u)

theorem dom_form_l2 (b : TreeN) : (formForm b).Dom (l2Form b) (archBound (cUp b + 𝟙)) :=
  dom_of_le (le_twoPow_arch _) form_le_l2

/-- The canonical map from the completed form domain to the tracked `ℓ²` completion. -/
def fdToL2 (b : TreeN) : FD b → L2C b := Comp.transfer (dom_l2_form b)

/-- Its inverse. -/
def l2ToFD (b : TreeN) : L2C b → FD b := Comp.transfer (dom_form_l2 b)

theorem fd_l2_left (x : FD b) : l2ToFD b (fdToL2 b x) = x := transfer_transfer _ _ x

theorem fd_l2_right (z : L2C b) : fdToL2 b (l2ToFD b z) = z := transfer_transfer _ _ z

/-- **Closability / tracked closedness**: the canonical map from the form-norm completion to the
tracked `ℓ²` completion is injective (indeed bijective, `fd_l2_left/right`). -/
theorem form_closable {x y : FD b} (h : fdToL2 b x = fdToL2 b y) : x = y :=
  transfer_injective (dom_l2_form b) (dom_form_l2 b) h

/-- The completed form norm is the completed `ℓ²` norm plus the completed energy. -/
theorem fdNorm_split (x : FD b) :
    cnorm2 x = cnorm2 (fdToL2 b x) + l2Energy (fdToL2 b x) := by
  refine Quotient.ind (motive := fun x => cnorm2 x = cnorm2 (fdToL2 b x) + l2Energy (fdToL2 b x))
    (fun X => ?_) x
  exact mkR_sound (seqEquiv_of_eq fun n => add_comm _ _)

/-- Embedding compatibility of the identification. -/
theorem fdToL2_embed (u : FinPot b) : fdToL2 b (embed (formForm b) u) = embed (l2Form b) u :=
  transfer_embed _ u

/-! ## `b ≥ 2`: the energy completion equals the tracked `ℓ²` completion -/

theorem dom_l2_energy {b : TreeN} (hb : PathLT TreeN.one b) :
    (l2Form b).Dom (energyForm b) (evalExp b) :=
  dom_of_le (le_twoPow_arch (cUp b)) (pair0_le_cUp_energy hb)

/-- The passage from the energy completion to the tracked `ℓ²` completion (`b ≥ 2`). -/
def heToL2 {b : TreeN} (hb : PathLT TreeN.one b) : HE b → L2C b :=
  Comp.transfer (dom_l2_energy hb)

theorem he_l2_left {b : TreeN} (hb : PathLT TreeN.one b) (x : HE b) :
    l2ToHE b (heToL2 hb x) = x := transfer_transfer _ _ x

theorem he_l2_right {b : TreeN} (hb : PathLT TreeN.one b) (z : L2C b) :
    heToL2 hb (l2ToHE b z) = z := transfer_transfer _ _ z

/-- **Coercivity on the tracked `ℓ²` completion** (`b ≥ 2`): `c_b ‖z‖² ≤ 𝓔(z)`. -/
theorem l2Energy_ge {b : TreeN} (hb : PathLT TreeN.one b) (z : L2C b) :
    ofQ (cLow b) * cnorm2 z ≤ l2Energy z :=
  cnorm2_transfer_ge (dom_energy_l2 b) (coercive_lower (Wired.zero_lt_of_one_lt hb)) z

/-- **Matched norms** (`b ≥ 2`): `c_b ‖z‖² ≤ 𝓔(z) ≤ C_b ‖z‖²` on the tracked `ℓ²` completion. -/
theorem l2Energy_bounds {b : TreeN} (hb : PathLT TreeN.one b) (z : L2C b) :
    ofQ (cLow b) * cnorm2 z ≤ l2Energy z ∧ l2Energy z ≤ ofQ (cUp b) * cnorm2 z :=
  ⟨l2Energy_ge hb z, l2Energy_le z⟩

/-! ## Tracked completeness and density of the form domain -/

/-- **Tracked completeness of the form domain**: every tracked Cauchy tower for the form norm
converges to its explicit diagonal limit with modulus `k ↦ ν (k+3)`. -/
theorem fd_tracked_complete (T : Tower (formForm b)) (k i : TreeN)
    (hi : PathLE (T.ν (succ (succ (succ k)))) i) :
    cdist2 (cls (T.r i)) T.limit ≤ ofQ (eps k * eps k) :=
  T.converges k i hi

/-- **Density of `F₀(b)` in the tracked `ℓ²` completion.** -/
theorem l2_density (X : MC (l2Form b)) (k n : TreeN) (hn : PathLE (X.mod k) n) :
    cdist2 (cls X) (embed (l2Form b) (X.seq n)) ≤ ofQ (eps k * eps k) :=
  density X k n hn

end Energy

end LocalStar
end
