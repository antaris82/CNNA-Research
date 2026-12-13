module

public import TreeAnalysis.Instances
public import LocalStar.WiredDtN

@[expose] public section

/-!
# Constructive limits in the Foundation's real completion, with explicit moduli

All limits are taken in the Foundation's completion `TreeR QStar` (`= TreeRStar`) of `QStar`,
with the Foundation's own notions: `TOField.CSeq` (rational Cauchy data with explicit modulus),
`TOField.IsModulus`, `TOField.SeqEquiv`, `TreeR.mkR`, `TreeR.ofQ`, `TreeR.ConvergesTo` and
`TreeR.limit_unique`.

**Generic tool.**  If a rational sequence satisfies the explicit tail bound
`|s n − L| ≤ eps n` for every `n`, then it is regular (`regular_of_tail`), hence has the explicit
modulus `μ k = k + 1` at the precision `eps k = 1/2^k` (`tail_isModulus`), defines Cauchy data
`tailCSeq` whose class is `ofQ L` (`mkR_tailCSeq`), its embedded sequence converges to `ofQ L`
(`tail_converges`) and that limit is unique (`tail_limit_unique`).

**Wired resistance** (`b ≥ 2`, i.e. `PathLT one b`): tail bound `|R_n − R_∞| ≤ (1/b)^n ≤ eps n`
(`wiredR_tail`), Cauchy data `wiredRSeq` with modulus `succ`, class `ofQ (Rinf b)`
(`wiredR_class`), convergence and uniqueness.

**Wired conductance** (positive depth, reindexed `n ↦ g_{n+1}`; `1/R_0` is never formed):
`|g_{n+1} − (B − 1)| ≤ (1/b)^n ≤ eps n` (`wiredG_tail`), Cauchy data `wiredGSeq`, class
`ofQ (Ginf b)`, convergence, uniqueness.

**Fixed two-port matrices** (reindexed `n ↦ Λ_{n+1}`): entrywise convergence on the named
two-port carrier `Port` to `Λ_∞^wired := twoPort (B − 1)` with the common explicit modulus
`succ` (`dtnMat_tail`, `dtnEntrySeq`, `dtnMat_converges`), and uniqueness of the limit matrix for
entrywise convergence (`dtnMat_limit_unique`).  This is a statement about the 2×2 two-port
response only; no operator on the vertices of the infinite tree is constructed.
-/

open CSR CRing TField TOField FinSum TreeR
open TreeN (PathLT PathLE succ)

namespace LocalStar.Wired

/-! ## Generic: explicit tail bound ⟹ Cauchy data, class, convergence, uniqueness -/

section Generic

variable {K : Type} [TOField K]

theorem regular_of_tail {s : TreeN → K} {L : K} (h : ∀ n, abs (s n + -L) ≤ eps n) :
    IsRegular s := by
  intro m n
  have h1 := abs_sub_le (s m) L (s n)
  rw [abs_sub_comm L (s n)] at h1
  exact le_trans h1 (add_le_add (h m) (h n))

/-- The explicit modulus `μ k = k + 1`. -/
theorem tail_isModulus {s : TreeN → K} {L : K} (h : ∀ n, abs (s n + -L) ≤ eps n) :
    IsModulus s succ :=
  isModulus_of_isRegular (regular_of_tail h)

/-- Rational Cauchy data with the explicit modulus `succ`. -/
def tailCSeq (s : TreeN → K) (L : K) (h : ∀ n, abs (s n + -L) ≤ eps n) : CSeq K :=
  CSeq.ofRegular s (regular_of_tail h)

theorem tailCSeq_seq (s : TreeN → K) (L : K) (h : ∀ n, abs (s n + -L) ≤ eps n) :
    (tailCSeq s L h).seq = s := rfl

theorem tailCSeq_mod (s : TreeN → K) (L : K) (h : ∀ n, abs (s n + -L) ≤ eps n) :
    (tailCSeq s L h).mod = succ := rfl

theorem tail_seqEquiv {s : TreeN → K} {L : K} (h : ∀ n, abs (s n + -L) ≤ eps n) :
    SeqEquiv s (fun _ => L) :=
  fun k => ⟨k, fun n hn => le_trans (h n) (eps_le_eps hn)⟩

/-- The class of the Cauchy data is the embedded rational limit. -/
theorem mkR_tailCSeq {s : TreeN → K} {L : K} (h : ∀ n, abs (s n + -L) ≤ eps n) :
    mkR (tailCSeq s L h) = ofQ L :=
  mkR_sound (tail_seqEquiv h)

theorem tail_converges {s : TreeN → K} {L : K} (h : ∀ n, abs (s n + -L) ≤ eps n) :
    ConvergesTo (fun n => ofQ (s n)) (ofQ L) := by
  have c := ofQ_seq_converges (tailCSeq s L h)
  rw [mkR_tailCSeq h] at c
  exact c

theorem tail_limit_unique {s : TreeN → K} {L : K} (h : ∀ n, abs (s n + -L) ≤ eps n)
    {L' : TreeR K} (h' : ConvergesTo (fun n => ofQ (s n)) L') : L' = ofQ L :=
  limit_unique h' (tail_converges h)

theorem abs_le_of_bounds {d e : K} (h0 : 𝟘 ≤ d) (h1 : d ≤ e) : abs d ≤ e := by
  rw [abs_of_zero_le h0]
  exact h1

end Generic

variable {b : TreeN}

/-! ## The wired resistance -/

/-- **Explicit tail bound** (`b ≥ 2`): `|R_n − R_∞| ≤ eps n`. -/
theorem wiredR_tail (hb : PathLT TreeN.one b) (n : TreeN) :
    abs (wiredR b n + -Rinf b) ≤ eps n := by
  rw [abs_sub_comm]
  have hB := Rinf_sub_wiredR_bounds hb n
  exact le_trans (abs_le_of_bounds hB.1 hB.2) (pw_binv_le_eps hb n)

/-- The wired resistances as rational Cauchy data with explicit modulus `succ`. -/
def wiredRSeq (hb : PathLT TreeN.one b) : CSeq QStar := tailCSeq (wiredR b) (Rinf b) (wiredR_tail hb)

theorem wiredR_isModulus (hb : PathLT TreeN.one b) : IsModulus (wiredR b) succ :=
  tail_isModulus (wiredR_tail hb)

/-- **The induced real number is `ofQ (1/(b−1))`.** -/
theorem wiredR_class (hb : PathLT TreeN.one b) :
    (mkR (wiredRSeq hb) : TreeRStar) = ofQ (Rinf b) :=
  mkR_tailCSeq (wiredR_tail hb)

theorem wiredR_converges (hb : PathLT TreeN.one b) :
    ConvergesTo (K := QStar) (fun n => ofQ (wiredR b n)) (ofQ (Rinf b)) :=
  tail_converges (wiredR_tail hb)

/-- **Uniqueness of the real limit.** -/
theorem wiredR_limit_unique (hb : PathLT TreeN.one b) {L : TreeRStar}
    (h : ConvergesTo (fun n => ofQ (wiredR b n)) L) : L = ofQ (Rinf b) :=
  tail_limit_unique (wiredR_tail hb) h

/-! ## The wired conductance at positive depth -/

/-- **Explicit tail bound** (`b ≥ 2`): `|g_{n+1} − (B − 1)| ≤ eps n`. -/
theorem wiredG_tail (hb : PathLT TreeN.one b) (n : TreeN) :
    abs (wiredG b n + -Ginf b) ≤ eps n := by
  have hB := wiredG_tail_bounds hb n
  exact le_trans (abs_le_of_bounds hB.1 hB.2) (pw_binv_le_eps hb n)

/-- The positive-depth conductances as rational Cauchy data with explicit modulus `succ`. -/
def wiredGSeq (hb : PathLT TreeN.one b) : CSeq QStar := tailCSeq (wiredG b) (Ginf b) (wiredG_tail hb)

theorem wiredG_isModulus (hb : PathLT TreeN.one b) : IsModulus (wiredG b) succ :=
  tail_isModulus (wiredG_tail hb)

theorem wiredG_class (hb : PathLT TreeN.one b) :
    (mkR (wiredGSeq hb) : TreeRStar) = ofQ (Ginf b) :=
  mkR_tailCSeq (wiredG_tail hb)

theorem wiredG_converges (hb : PathLT TreeN.one b) :
    ConvergesTo (K := QStar) (fun n => ofQ (wiredG b n)) (ofQ (Ginf b)) :=
  tail_converges (wiredG_tail hb)

theorem wiredG_limit_unique (hb : PathLT TreeN.one b) {L : TreeRStar}
    (h : ConvergesTo (fun n => ofQ (wiredG b n)) L) : L = ofQ (Ginf b) :=
  tail_limit_unique (wiredG_tail hb) h

/-- The limits are reciprocal: `g_∞ · R_∞ = 1`. -/
theorem Ginf_mul_Rinf (hb : PathLT TreeN.one b) : Ginf b * Rinf b = 𝟙 := bm1_mul_Rinf hb

/-! ## Entrywise convergence of the fixed two-port matrices -/

/-- **The wired two-port limit** `Λ_∞^wired := (B − 1) [[1,−1],[−1,1]]` on the carrier `Port`. -/
def dtnInf (b : TreeN) : Port → Port → QStar := twoPort (Ginf b)

theorem twoPort_sub (g h : QStar) (p q : Port) :
    twoPort g p q + -twoPort h p q = twoPort (g + -h) p q := by
  cases p <;> cases q
  · rfl
  · show -g + - -h = -(g + -h)
    rw [neg_add]
  · show -g + - -h = -(g + -h)
    rw [neg_add]
  · rfl

theorem abs_twoPort (d : QStar) (p q : Port) : abs (twoPort d p q) = abs d := by
  cases p <;> cases q
  · rfl
  · exact abs_neg d
  · exact abs_neg d
  · rfl

/-- **Entrywise explicit tail bound** for `n ↦ Λ_{n+1}` (`b ≥ 2`). -/
theorem dtnMat_tail (hb : PathLT TreeN.one b) (p q : Port) (n : TreeN) :
    abs (dtnMat b n p q + -dtnInf b p q) ≤ eps n := by
  rw [dtnMat_eq (zero_lt_of_one_lt hb), dtnInf, twoPort_sub, abs_twoPort]
  exact wiredG_tail hb n

/-- Entry sequences of `n ↦ Λ_{n+1}` as rational Cauchy data with explicit modulus `succ`. -/
def dtnEntrySeq (hb : PathLT TreeN.one b) (p q : Port) : CSeq QStar :=
  tailCSeq (fun n => dtnMat b n p q) (dtnInf b p q) (dtnMat_tail hb p q)

theorem dtnEntry_isModulus (hb : PathLT TreeN.one b) (p q : Port) :
    IsModulus (fun n => dtnMat b n p q) succ :=
  tail_isModulus (dtnMat_tail hb p q)

theorem dtnEntry_class (hb : PathLT TreeN.one b) (p q : Port) :
    (mkR (dtnEntrySeq hb p q) : TreeRStar) = ofQ (dtnInf b p q) :=
  mkR_tailCSeq (dtnMat_tail hb p q)

/-- Entrywise convergence of two-port real matrices on the carrier `Port`. -/
def MatConvergesTo (M : TreeN → Port → Port → TreeRStar) (L : Port → Port → TreeRStar) : Prop :=
  ∀ p q : Port, ConvergesTo (fun n => M n p q) (L p q)

/-- **Entrywise convergence** of the reduced two-port DtN matrices `Λ_{n+1}` (embedded in
`TreeRStar`) to `ofQ ∘ Λ_∞^wired`. -/
theorem dtnMat_converges (hb : PathLT TreeN.one b) :
    MatConvergesTo (fun n p q => ofQ (dtnMat b n p q)) (fun p q => ofQ (dtnInf b p q)) :=
  fun p q => tail_converges (dtnMat_tail hb p q)

/-- **Uniqueness** of the entrywise limit. -/
theorem dtnMat_limit_unique (hb : PathLT TreeN.one b) {L : Port → Port → TreeRStar}
    (h : MatConvergesTo (fun n p q => ofQ (dtnMat b n p q)) L) :
    L = fun p q => ofQ (dtnInf b p q) :=
  funext fun p => funext fun q => tail_limit_unique (dtnMat_tail hb p q) (h p q)

theorem dtnInf_symm (p q : Port) : dtnInf b p q = dtnInf b q p := twoPort_symm _ p q

theorem dtnInf_row_zero (p : Port) : psum (dtnInf b p) = 𝟘 := twoPort_row_zero _ p

theorem dtnInf_quad (x : Port → QStar) :
    psum (fun p => x p * psum (fun q => dtnInf b p q * x q)) =
      Ginf b * ((x Port.root + -x Port.wired) * (x Port.root + -x Port.wired)) := by
  unfold psum dtnInf
  show x Port.root * (Ginf b * x Port.root + -Ginf b * x Port.wired) +
      x Port.wired * (-Ginf b * x Port.root + Ginf b * x Port.wired) = _
  rw [neg_mul, neg_mul, ← CRing.mul_sub, add_comm (-(Ginf b * x Port.root)), ← CRing.mul_sub,
    mul_left_comm, mul_left_comm (x Port.wired), ← neg_sub_eq (x Port.root), mul_neg, ← neg_mul,
    ← left_distrib, ← right_distrib]

/-- The limit matrix is positive semidefinite for `b ≥ 2`. -/
theorem dtnInf_psd (hb : PathLT TreeN.one b) (x : Port → QStar) :
    𝟘 ≤ psum (fun p => x p * psum (fun q => dtnInf b p q * x q)) := by
  rw [dtnInf_quad]
  exact mul_nonneg (le_of_lt (bm1_pos hb)) (mul_self_nonneg _)

end LocalStar.Wired
end
