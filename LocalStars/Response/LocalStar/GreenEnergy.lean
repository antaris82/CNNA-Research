module

public import LocalStar.GreenOperator

@[expose] public section

/-!
# Task 05 — C9 (part 1). Finite electrical energies of a fixed finitely supported source

Fix `b ≥ 2`, a finitely supported source `φ` and a terminal enumeration `B` containing its
support.  Two kinds of **actual finite networks** carry `φ`:

1. **The derived finite core** `T_N` with the derived tail shunt `b − 1` on level `N` (any
   admissible `N`): `corePot N φ` is its potential for the source `φ` (`corePot_act`: shunted
   Kirchhoff equations with source `φ` at every core vertex), and

     `energyS (T_N, b−1) (corePot N φ) = ⟨φ, φ⟩_G`   for **every** admissible `N`

   (`core_energy`) — an exact, stabilizing rational identity.
2. **The grounded depth-`n` trees** `T_n`, `n = N + k + 1`, grounded on level `n` (Task 04
   `Kgr`): `wgr` solves the terminal system `K(n,B) w = φ` (`wgr_solves`, constructed from the
   core inverse with the measured shunt `1/R_{k+1}`), `Ugr` is the actual grounded potential
   (`Ugr_solution`: zero on the grounded level, Kirchhoff currents equal to `φ` at every other
   vertex), and its Dirichlet energy is the finite source–voltage pairing (`Egr_energy`).

The convergence of the energies of (2) to `⟨φ, φ⟩_G` is proved in `GreenConverge`.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Green

open FTree Ground Shunt

variable {b : TreeN}

/-- Source–voltage pairing on the terminal carrier. -/
def dotB (B : Terminals b) (φ v : Word (Child b) → QStar) : QStar := sumL B.list (fun x => φ x * v x)

/-! ## The derived core network -/

/-- On any admissible core the unit-source potential is the global Green kernel on `B × B`. -/
theorem gcol_eq_Gb (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    gcol N (Wired.Ginf b) y x = Gb x y := by
  rw [Gb_indep hb hx hy]
  refine Ginv_unique hb B (u := gcol N (Wired.Ginf b) y) (fun w hw => ?_) x hx
  refine Eq.trans ?_ (Kcore_gcol (Wired.zero_lt_of_one_lt hb) hN (Ginf_pos hb) hw hy)
  exact sumL_congr fun z _ => by rw [Klim_eq hb hN w z]; rfl

/-- The potential of the source `φ` on the derived core `T_N`. -/
def corePot (N : TreeN) (B : Terminals b) (φ : Charge b) (x : Word (Child b)) : QStar :=
  sumL B.list (fun y => φ.fn y * gcol N (Wired.Ginf b) y x)

theorem sumL_fn_pt {B : Terminals b} (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list)
    (x : Word (Child b)) : sumL B.list (fun y => φ.fn y * pt y x) = φ.fn x := by
  rw [sumL_congr (g := fun y => pt x y * φ.fn y) (fun y _ => by rw [mul_comm, pt_comm]),
    sumL_pt B.nodup]
  cases hm : LocalStar.memB x B.list with
  | true => rw [ind_true, one_mul]
  | false =>
    rw [ind_false, zero_mul, φ.vanish x (fun h => (memB_false_iff _ _).mp hm (hsupp x h))]

/-- **Shunted Kirchhoff equations with source `φ`** at every vertex of the derived core. -/
theorem corePot_act (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list) {x : Word (Child b)}
    (hx : InL x (Tfull b N).verts) :
    actS (Tfull b N) (levelShunt N (Wired.Ginf b)) (corePot N B φ) x = φ.fn x := by
  unfold corePot
  rw [actS_sumL]
  rw [sumL_congr (g := fun y => φ.fn y * pt y x) (fun y hy => by
    rw [actS_smul, gcol_act (Wired.zero_lt_of_one_lt hb) (Ginf_pos hb) (terminal_mem_Tfull hN hy) hx])]
  exact sumL_fn_pt φ hsupp x

/-- On the terminal carrier the core potential is the global Green potential. -/
theorem corePot_eq_Green (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN}
    (hN : Admissible B N) (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list)
    {x : Word (Child b)} (hx : InL x B.list) : corePot N B φ x = Green φ x := by
  rw [Green_witness φ B.nodup (fun y hy => φ.vanish y (fun h => hy (hsupp y h)))]
  exact sumL_congr fun y hy => by rw [gcol_eq_Gb hb hN hx hy, mul_comm]

theorem pairG_dotB (φ : Charge b) {B : Terminals b} (hsupp : ∀ z, InL z φ.supp → InL z B.list) :
    pairG φ φ = dotB B φ.fn (Green φ) :=
  pairG_witness φ φ B.nodup (fun y hy => φ.vanish y (fun h => hy (hsupp y h)))

/-- **Exact stabilizing energy identity**: for every admissible cutoff `N`, the shunted Dirichlet
energy of the source potential on the derived core `T_N` equals the Green pairing `⟨φ, φ⟩_G`. -/
theorem core_energy (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list) :
    energyS (Tfull b N) (levelShunt N (Wired.Ginf b)) (corePot N B φ) = pairG φ φ := by
  rw [← pair_self_eq_energyS, pairG_dotB φ hsupp]
  unfold pairT dotB
  rw [sumL_congr (g := fun x => φ.fn x * corePot N B φ x) (fun x hx => by
    rw [corePot_act hb hN φ hsupp hx, mul_comm])]
  rw [← sumL_sub_carrier B.nodup (Tfull b N).nodup (fun z hz => terminal_mem_Tfull hN hz)
    (fun z _ hz => by
      show φ.fn z * corePot N B φ z = 𝟘
      rw [φ.vanish z (fun h => hz (hsupp z h)), zero_mul])]
  exact sumL_congr fun x hx => by rw [corePot_eq_Green hb hN φ hsupp hx]

/-! ## The actual grounded depth-`n` trees -/

/-- The terminal solution of `K(N+k+1, B) w = φ`, constructed from the core inverse with the
measured shunt `1/R_{k+1}`. -/
def wgr (N k : TreeN) (B : Terminals b) (φ : Word (Child b) → QStar) : Word (Child b) → QStar :=
  mv B (coreInv N (Wired.wiredG b k) B) φ

/-- `wgr` solves the actual grounded terminal system. -/
theorem wgr_solves (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (k : TreeN) (φ : Word (Child b) → QStar) :
    ∀ x, InL x B.list → mv B (Kgr (N + succ k) B) (wgr N k B φ) x = φ x := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  intro x hx
  refine Eq.trans ?_ (mv_rinv (coreInv_right hb0 hN (Wired.wiredG_pos hb0 k)) φ x hx)
  exact sumL_congr fun z hz => by rw [Kgr_eq_Kcore hb0 hN k hx hz]; rfl

/-- The actual grounded potential on `T_{N+k+1}` with terminal values `wgr`. -/
def Ugr (N k : TreeN) (B : Terminals b) (φ : Word (Child b) → QStar) : Word (Child b) → QStar :=
  harm (Tfull b (N + succ k)) (gP B.memB (N + succ k)) (gData B (wgr N k B φ))

theorem admissible_succ {B : Terminals b} {N : TreeN} (hN : Admissible B N) (k : TreeN) :
    Admissible B (N + succ k) :=
  admissible_mono hN (TreeN.le_add N (succ k))

/-- **`Ugr` is the actual grounded solution with source `φ`**: it vanishes on the grounded level
`n = N + k + 1`, and its Kirchhoff current is `φ(x)` at every vertex of depth `< n`. -/
theorem Ugr_solution (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (k : TreeN) (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list) :
    (∀ x, depth x = N + succ k → Ugr N k B φ.fn x = 𝟘) ∧
      (∀ x, PathLT (depth x) (N + succ k) → actT (Tfull b (N + succ k)) (Ugr N k B φ.fn) x = φ.fn x) := by
  have hN' := admissible_succ hN k
  have hB := gP_nonempty B (N + succ k) hN'
  have hspec := harm_spec (Tfull b (N + succ k)) hB (gData B (wgr N k B φ.fn))
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · show harm (Tfull b (N + succ k)) (gP B.memB (N + succ k)) (gData B (wgr N k B φ.fn)) x = 𝟘
    rw [hspec.1 x (level_mem_Tfull _ hx) (gP_of_level _ hx)]
    unfold gData
    have hxB : ¬ InL x B.list := fun h => TreeN.lt_irrefl _ (hx ▸ hN' x h)
    rw [Terminals.memB_false hxB, ind_false, zero_mul]
  · have hxT : InL x (Tfull b (N + succ k)).verts := (Tfull_mem _ x).mpr (TreeN.le_of_lt hx)
    show dtn (Tfull b (N + succ k)) (gP B.memB (N + succ k)) (gData B (wgr N k B φ.fn)) x = φ.fn x
    cases hm : B.memB x with
    | false =>
      rw [dtn_int _ hB _ hxT (gP_false hm (TreeN.ne_of_lt hx)),
        φ.vanish x (fun h => by rw [Terminals.memB_true (hsupp x h)] at hm; exact nomatch hm)]
    | true =>
      rw [dtn_repr' _ hB, ← wgr_solves hb hN k φ.fn x (Terminals.mem_of_memB hm)]
      show sumL (Tfull b (N + succ k)).verts (fun y => Kgr (N + succ k) B x y *
        (ind (LocalStar.memB y B.list) * wgr N k B φ.fn y)) = _
      rw [sumL_congr (g := fun y => ind (LocalStar.memB y B.list) *
          (Kgr (N + succ k) B x y * wgr N k B φ.fn y)) (fun y _ => mul_left_comm _ _ _),
        sumL_restrict B.nodup (Tfull b (N + succ k)).nodup (fun z hz => terminal_mem_Tfull hN' hz)]
      rfl

/-- The finite source–voltage pairing of the grounded depth-`(N+k+1)` network. -/
def Egr (N k : TreeN) (B : Terminals b) (φ : Word (Child b) → QStar) : QStar :=
  dotB B φ (wgr N k B φ)

/-- **Energy identity on the actual grounded tree**: the Dirichlet energy of the grounded
solution equals the source–voltage pairing, and the terminal quadratic form. -/
theorem Egr_energy (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (k : TreeN) (φ : Word (Child b) → QStar) :
    energyT (Tfull b (N + succ k)) (Ugr N k B φ) = Egr N k B φ ∧
      QB B (Kgr (N + succ k) B) (wgr N k B φ) = Egr N k B φ := by
  have hQ : QB B (Kgr (N + succ k) B) (wgr N k B φ) = Egr N k B φ := by
    rw [QB_eq_mv]
    exact sumL_congr fun x hx => by rw [wgr_solves hb hN k φ x hx, mul_comm]
  exact ⟨(Kgr_energy _ B (admissible_succ hN k) _).symm.trans hQ, hQ⟩

end Green

end LocalStar
end
