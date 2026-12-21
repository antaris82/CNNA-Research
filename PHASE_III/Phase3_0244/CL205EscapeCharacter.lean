import Phase3_0099.RegionalScalar
import Phase3_0100.GlobalCommutant
import Rootless_Global.G706HaarRegionalBoundaryObstruction
import Rootless_Global.G0j46RealZeroEnergyRigidity
import Phase3_0150.JointResponseMatrixBank

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "I" => OmegaHaarAnchorIndex
local notation "K" => TreeR QStar
local notation "A" => R181ResponseAlgebra
local notation "V" => r185VectorState
local notation "C" => r181AlgebraClass
local notation "M" => r181AlgebraMul
local notation "S" => r181AlgebraStar
local notation "L" => r181AlgebraScale
local notation "D" => r181AlgebraAdd
local notation "U" => r181AlgebraOne
local notation "O" => r181AlgebraZero
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => r185ConeRegion
local notation "X" => R181ResponseExpr
local notation "σ" => p3cwOutsideScalar

def gEscapeProbe (p : N) (a : I) : H p :=
    r163EdgeUnit p (omegaParent TreeN.zero a.root, omegaIncoming TreeN.zero a.root)

theorem g_escape_probe_unit (p : N) (a : I) :
    B p (gEscapeProbe p a) (gEscapeProbe p a) = 𝟙 :=
    r163EdgeUnit_pair_self p _

theorem g_escape_probe_expr (p : N) (a : I) (x : X) (hx : r185RegionExpr (R a) x) :
    V p (gEscapeProbe p a) (C p x) = σ x := by
    change B p (gEscapeProbe p a) (r181ResponseEval p x (gEscapeProbe p a)) = _
    have hz : P p a (gEscapeProbe p a) = Z p :=
        r185Omitted_unit_zero p a _ (r185OmitRegion_incoming a)
    rw [p3cw_cone_expr_outside p a x hx _ hz, omegaHaarCompletion_pair_scale_right,
        g_escape_probe_unit, mul_one]

theorem g_escape_envelope (p : N) (x : X) :
    ∃ a : I, r185RegionExpr (R a) x := by
    induction x with
    | unit => exact ⟨⟨p,TreeN.zero⟩, trivial⟩
    | sector a => exact ⟨a, omegaHaarAnchorLE_refl a⟩
    | scale _ _ ih => exact ih
    | sum x y ix iy | product x y ix iy =>
        obtain ⟨a,ha⟩ := ix
        obtain ⟨b,hb⟩ := iy
        obtain ⟨d,hda,hdb⟩ := omegaHaarAnchorLE_common a b
        exact ⟨d, r185RegionExpr_mono (R a) (R d)
            (fun v h => omegaHaarAnchorLE_trans v a d h hda) x ha,
            r185RegionExpr_mono (R b) (R d)
            (fun v h => omegaHaarAnchorLE_trans v b d h hdb) y hb⟩

theorem g_escape_respects_eval (p : N) (x y : X) (h : r181ResponseRel p x y) :
    σ x = σ y := by
    obtain ⟨a,hx,hy⟩ := g_escape_envelope p (.sum x y)
    rw [← g_escape_probe_expr p a x hx, ← g_escape_probe_expr p a y hy,
        show C p x = C p y from Quot.sound h]

def gEscape (p : N) : A p → K :=
    Quot.lift p3cwOutsideScalar (g_escape_respects_eval p)

local notation "W" => gEscape

theorem g_escape_one (p : N) : W p (U p) = 𝟙 := rfl

theorem g_escape_zero (p : N) : W p (O p) = 𝟘 := zero_mul (𝟙 : K)

theorem g_escape_sector (p : N) (a : I) : W p (C p (.sector a)) = 𝟘 := rfl

theorem g_escape_add (p : N) (x y : A p) : W p (D p x y) = W p x + W p y := by
    induction x using Quot.inductionOn with
    | _ x =>
        induction y using Quot.inductionOn with
        | _ y => rfl

theorem g_escape_scale (p : N) (s : K) (x : A p) : W p (L p s x) = s * W p x := by
    induction x using Quot.inductionOn with
    | _ x => rfl

theorem g_escape_mul (p : N) (x y : A p) : W p (M p x y) = W p x * W p y := by
    induction x using Quot.inductionOn with
    | _ x =>
        induction y using Quot.inductionOn with
        | _ y => rfl

theorem g_escape_star (p : N) (x : A p) : W p (S p x) = W p x := by
    induction x using Quot.inductionOn with
    | _ x =>
        change σ (r181ResponseStar x) = σ x
        induction x with
        | unit | sector _ => rfl
        | sum x y hx hy =>
            change σ (r181ResponseStar x) + σ (r181ResponseStar y) = σ x + σ y
            rw [hx,hy]
        | scale s x hx => exact congrArg (fun t : K => s * t) hx
        | product x y hx hy =>
            change σ (r181ResponseStar y) * σ (r181ResponseStar x) = σ x * σ y
            rw [hy,hx,mul_comm]

theorem g_escape_rebase (p t : N) (x : A p) : W t (r182AlgebraRebase p t x) = W p x := by
    induction x using Quot.inductionOn with
    | _ x => rfl

theorem g_escape_pair (p : N) (x y : A p) :
    W p (M p (S p x) y) = W p x * W p y := by
    rw [g_escape_mul, g_escape_star]

theorem g_escape_positive (p : N) (x : A p) : 𝟘 ≤ W p (M p (S p x) x) := by
    rw [g_escape_pair]
    exact omegaReal_square_nonneg _

theorem g_escape_null (p : N) (x : A p) : W p (M p (S p x) x) = 𝟘 ↔ W p x = 𝟘 := by
    rw [g_escape_pair, omegaReal_square_eq_zero_iff]

theorem g_escape_cone (p : N) (a : I) (x : A p) (h : r185RegionAlgebra p (R a) x) :
    V p (gEscapeProbe p a) x = W p x := by
    obtain ⟨y,hy,rfl⟩ := h
    exact g_escape_probe_expr p a y hy

theorem g_escape_finite_envelope (p : N) (xs : List (A p)) :
    ∃ a : I, ∀ x ∈ xs, r185RegionAlgebra p (R a) x := by
    induction xs with
    | nil => exact ⟨⟨p,TreeN.zero⟩, fun _ h => nomatch h⟩
    | cons x xs ih =>
        obtain ⟨a,ha⟩ := ih
        induction x using Quot.inductionOn with
        | _ y =>
            obtain ⟨b,hb⟩ := g_escape_envelope p y
            obtain ⟨d,hda,hdb⟩ := omegaHaarAnchorLE_common a b
            refine ⟨d,?_⟩
            intro z hz
            cases hz with
            | head => exact r185Cone_isotony p b d hdb _ ⟨y,hb,rfl⟩
            | tail _ h => exact r185Cone_isotony p a d hda z (ha z h)

theorem g_escape_finite_vector (p : N) (xs : List (A p)) :
    ∃ a : I, ∀ d : I, OmegaHaarAnchorLE a d →
        ∀ x ∈ xs, V p (gEscapeProbe p d) x = W p x := by
    obtain ⟨a,ha⟩ := g_escape_finite_envelope p xs
    exact ⟨a,fun d hd x hx => g_escape_cone p d x (r185Cone_isotony p a d hd x (ha x hx))⟩

theorem g_escape_no_vector (p : N) (u : H p) :
    ¬ ∀ x : A p, V p u x = W p x := by
    intro h
    have hu : u = Z p := by
        apply r186AllProjectors_zero p
        intro a
        let q := C p (.sector a)
        have hq : W p (M p (S p q) q) = 𝟘 :=
            (g_escape_null p q).mpr (g_escape_sector p a)
        exact (r185VectorState_null p u q).mp ((h _).trans hq)
    have h1 : B p u u = 𝟙 := (h (U p)).trans (g_escape_one p)
    rw [hu, omegaHaarCompletion_pair_zero_right] at h1
    exact r171Positive_ne_zero (𝟙 : K) (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)) h1.symm

theorem g_escape_isometry_invariant (p : N) (t x : A p) (ht : M p (S p t) t = U p) :
    W p (M p (M p (S p t) x) t) = W p x := by
    have h := congrArg (gEscape p) ht
    rw [g_escape_pair, g_escape_one] at h
    rw [g_escape_mul, g_escape_pair, mul_comm (W p t) (W p x), mul_assoc, h, mul_one]

theorem g_escape_history_invariant (p : N) (w : List (I × I)) (x : A p) :
    let t := C p (r186HistoryExpr w)
    W p (M p (M p (S p t) x) t) = W p x := by
    apply g_escape_isometry_invariant
    apply r181AlgebraRep_injective p
    funext u
    exact r186History_star_left p w u

theorem g_escape_invisible_sector (p : N) (a : I) :
    let q := C p (.sector a)
    q ≠ O p ∧ ∀ x y : A p, W p (M p (M p x q) y) = 𝟘 := by
    constructor
    · intro he
      let c : Child (r248Arity a.b) := Child.first (TreeN.zero_lt_succ _)
      let u := p3cxEtaAt p a [c]
      have h := congrArg (fun q => B p u (r181AlgebraRep p q u)) he
      change B p u (P p a u) = B p u (r181AlgebraRep p (O p) u) at h
      rw [show P p a u = u from p3cx_eta_at_fixed p a [c], r181AlgebraZero_rep,
          omegaHaarCompletion_pair_zero_right,
          show B p u u = 𝟙 from p3cx_eta_at_root_unit p a c] at h
      exact r171Positive_ne_zero (𝟙 : K)
          (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)) h
    · intro x y
      rw [g_escape_mul, g_escape_mul, g_escape_sector, mul_zero, zero_mul]

theorem g_escape_scalar_commutator (p : N) (x y : A p) (s : K)
    (h : M p x y = D p (M p y x) (L p s (U p))) : s = 𝟘 := by
    have he := congrArg (gEscape p) h
    rw [g_escape_mul, g_escape_add, g_escape_mul, g_escape_scale, g_escape_one, mul_one,
        mul_comm (W p y)] at he
    exact CRing.add_left_cancel (he.symm.trans (add_zero _).symm)

theorem g_escape_fermion_normalization (p : N) (x : A p) (s : K)
    (hn : M p x x = O p)
    (ha : D p (M p x (S p x)) (M p (S p x) x) = L p s (U p)) : s = 𝟘 := by
    have hh := congrArg (gEscape p) hn
    rw [g_escape_mul, g_escape_zero] at hh
    have he := congrArg (gEscape p) ha
    rw [g_escape_add, g_escape_mul, g_escape_mul, g_escape_star, hh, add_zero,
        g_escape_scale, g_escape_one, mul_one] at he
    exact he.symm

def gEscapeGramRel (p : N) (x y : A p) : Prop :=
    let z := D p x (L p (-𝟙) y)
    W p (M p (S p z) z) = 𝟘

theorem g_escape_gram_iff (p : N) (x y : A p) : gEscapeGramRel p x y ↔ W p x = W p y := by
    unfold gEscapeGramRel
    dsimp only
    rw [g_escape_null, g_escape_add, g_escape_scale, neg_mul, one_mul]
    exact LocalStar.sub_eq_zero_iff _ _

def GEscapeOrbit (p : N) := Quot (gEscapeGramRel p)

def gEscapeRead (p : N) : GEscapeOrbit p → K :=
    Quot.lift (gEscape p) (fun x y h => (g_escape_gram_iff p x y).mp h)

def gEscapeEmbed (p : N) (s : K) : GEscapeOrbit p :=
    Quot.mk (gEscapeGramRel p) (L p s (U p))

theorem g_escape_read_embed (p : N) (s : K) : gEscapeRead p (gEscapeEmbed p s) = s := by
    change W p (L p s (U p)) = s
    rw [g_escape_scale, g_escape_one, mul_one]

theorem g_escape_embed_read (p : N) (v : GEscapeOrbit p) : gEscapeEmbed p (gEscapeRead p v) = v := by
    induction v using Quot.inductionOn with
    | _ x =>
        apply Quot.sound
        apply (g_escape_gram_iff p _ _).mpr
        exact g_escape_read_embed p (W p x)

def gEscapeAct (p : N) (x : A p) : GEscapeOrbit p → GEscapeOrbit p :=
    Quot.lift (fun y => Quot.mk (gEscapeGramRel p) (M p x y)) (fun y z h => by
        apply Quot.sound
        apply (g_escape_gram_iff p _ _).mpr
        rw [g_escape_mul, g_escape_mul, (g_escape_gram_iff p y z).mp h])

theorem g_escape_scalar_action (p : N) (x : A p) (v : GEscapeOrbit p) :
    gEscapeRead p (gEscapeAct p x v) = W p x * gEscapeRead p v := by
    induction v using Quot.inductionOn with
    | _ y => exact g_escape_mul p x y

theorem g_escape_cyclic (p : N) (v : GEscapeOrbit p) :
    ∃ x : A p, gEscapeAct p x (Quot.mk (gEscapeGramRel p) (U p)) = v := by
    induction v using Quot.inductionOn with
    | _ x =>
        refine ⟨x,?_⟩
        exact congrArg (Quot.mk (gEscapeGramRel p)) (r181AlgebraMul_one p x)

theorem g_escape_nonfaithful (p : N) (a : I) :
    let q := C p (.sector a)
    q ≠ O p ∧ gEscapeAct p q = gEscapeAct p (O p) := by
    refine ⟨(g_escape_invisible_sector p a).1,?_⟩
    funext v
    rw [← g_escape_embed_read p (gEscapeAct p _ v), ← g_escape_embed_read p (gEscapeAct p (O p) v),
        g_escape_scalar_action, g_escape_scalar_action, g_escape_sector, g_escape_zero]

theorem g_escape_twisted_isometries (p : N) (x y : A p) (s : K)
    (hx : M p (S p x) x = U p) (hy : M p (S p y) y = U p)
    (h : M p x y = L p s (M p y x)) : s = 𝟙 := by
    have ix := congrArg (gEscape p) hx
    have iy := congrArg (gEscape p) hy
    rw [g_escape_pair, g_escape_one] at ix iy
    have he := congrArg (gEscape p) h
    rw [g_escape_mul, g_escape_scale, g_escape_mul, mul_comm (W p y)] at he
    have hg := congrArg (fun r : K => (r * W p y) * W p x) he
    rw [mul_assoc (W p x) (W p y) (W p y), iy, mul_one, ix, mul_assoc s _ (W p y),
        mul_assoc (W p x) (W p y) (W p y), iy, mul_one, mul_assoc, ix, mul_one] at hg
    exact hg.symm

def gModeUnit (p : N) (z : TreeZ) (b i j : TreeN) : A p :=
    C p (p3jbMatrixUnit p z b i j)

local notation "E" => gModeUnit

theorem g_mode_star (p : N) (z : TreeZ) (b i j : TreeN) :
    S p (E p z b i j) = E p z b j i := by
    apply r181AlgebraRep_injective p
    funext u
    exact (p3jr_star_dyad p _ _ _ (p3jb_actual_matrix_unit p z b i j) u).trans
        (p3jb_actual_matrix_unit p z b j i u).symm

theorem g_mode_mul (p : N) (z : TreeZ) (b i j l : TreeN) :
    M p (E p z b i j) (E p z b j l) = E p z b i l := by
    apply r181AlgebraRep_injective p
    funext u
    have h := p3jb_matrix_multiplication p z b i j j l u
    rw [ite_eq_left rfl] at h
    exact h

theorem g_mode_cross (p : N) (z : TreeZ) (b i j k l : TreeN) (hjk : j ≠ k) :
    M p (E p z b i j) (E p z b k l) = O p := by
    apply r181AlgebraRep_injective p
    funext u
    have h := p3jb_matrix_multiplication p z b i j k l u
    rw [ite_eq_right hjk] at h
    rw [r181AlgebraZero_rep]
    exact h

theorem g_mode_nonzero (p : N) (z : TreeZ) (b i j : TreeN) : E p z b i j ≠ O p := by
    intro he
    let x := p3jdDefectVector p z b i
    let y := p3jdDefectVector p z b j
    have h := congrArg (fun q => B p x (r181AlgebraRep p q y)) he
    change B p x (r181ResponseEval p (p3jbMatrixUnit p z b i j) y) =
        B p x (r181AlgebraRep p (O p) y) at h
    rw [r181AlgebraZero_rep, omegaHaarCompletion_pair_zero_right,
        p3jb_actual_matrix_unit, p3jrDyad, omegaHaarCompletion_pair_scale_right] at h
    change B p y y * B p x x = 𝟘 at h
    rw [show B p x x = 𝟙 from p3jd_defect_unit _ _ _ _,
        show B p y y = 𝟙 from p3jd_defect_unit _ _ _ _, mul_one] at h
    exact r171Positive_ne_zero (𝟙 : K)
        (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)) h

theorem g_escape_mode_zero (p : N) (z : TreeZ) (b i j : TreeN) :
    W p (E p z b i j) = 𝟘 := by
    let k := TreeN.succ i
    have hki : k ≠ i := Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self i))
    have hh := congrArg (gEscape p) (g_mode_cross p z b i k i k hki)
    rw [g_escape_mul, g_escape_zero] at hh
    have he := (omegaReal_square_eq_zero_iff _).mp hh
    rw [← g_mode_mul p z b i k j, g_escape_mul, he, zero_mul]

def gModeCorner (p : N) (z : TreeZ) (b i j : TreeN) : A p :=
    D p (E p z b i i) (E p z b j j)

theorem g_mode_car (p : N) (z : TreeZ) (b i j : TreeN) (hij : i ≠ j) :
    let a := E p z b i j
    let q := gModeCorner p z b i j
    M p a a = O p ∧ D p (M p a (S p a)) (M p (S p a) a) = q ∧
        M p q a = a ∧ M p a q = a ∧ S p q = q ∧ M p q q = q ∧
        a ≠ O p ∧ q ≠ U p ∧ W p q = 𝟘 := by
    have hz : W p (gModeCorner p z b i j) = 𝟘 := by
        rw [gModeCorner, g_escape_add, g_escape_mode_zero, g_escape_mode_zero, zero_add]
    refine ⟨g_mode_cross p z b i j i j (Ne.symm hij), ?_, ?_, ?_, ?_, ?_,
        g_mode_nonzero p z b i j, ?_, hz⟩
    · rw [g_mode_star, g_mode_mul, g_mode_mul]
      rfl
    · rw [gModeCorner, r181AlgebraAdd_mul, g_mode_mul, g_mode_cross _ _ _ _ _ _ _ (Ne.symm hij),
          r181AlgebraAdd_zero]
    · rw [gModeCorner, r181AlgebraMul_add, g_mode_cross _ _ _ _ _ _ _ (Ne.symm hij),
          g_mode_mul, r181AlgebraAdd_comm, r181AlgebraAdd_zero]
    · rw [gModeCorner, r181AlgebraStar_add, g_mode_star, g_mode_star]
    · rw [gModeCorner, r181AlgebraAdd_mul, r181AlgebraMul_add, r181AlgebraMul_add,
          g_mode_mul, g_mode_cross _ _ _ _ _ _ _ hij, g_mode_cross _ _ _ _ _ _ _ (Ne.symm hij),
          g_mode_mul, r181AlgebraAdd_zero, r181AlgebraAdd_comm p (O p), r181AlgebraAdd_zero]
    · intro he
      rw [he, g_escape_one] at hz
      exact r171Positive_ne_zero (𝟙 : K)
          (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)) hz

theorem g_escape_unique_cone_extension (p : N) (f : A p → K)
    (h : ∀ a x, r185RegionAlgebra p (R a) x → f x = V p (gEscapeProbe p a) x) :
    f = W p := by
    funext x
    obtain ⟨a,ha⟩ := g_escape_finite_envelope p [x]
    have hx := ha x (List.Mem.head _)
    exact (h a x hx).trans (g_escape_cone p a x hx)

theorem g_mode_vacuum_pair (p : N) (z : TreeZ) (b i j : TreeN) (hij : i ≠ j) :
    let a := E p z b i j
    let u := p3jdDefectVector p z b i
    let v := p3jdDefectVector p z b j
    r181AlgebraRep p a u = Z p ∧ r181AlgebraRep p (S p a) u = v ∧
        r181AlgebraRep p a v = u ∧ r181AlgebraRep p (S p a) v = Z p := by
    dsimp only
    rw [g_mode_star]
    change r181ResponseEval p (p3jbMatrixUnit p z b i j) _ = _ ∧
        r181ResponseEval p (p3jbMatrixUnit p z b j i) _ = _ ∧
        r181ResponseEval p (p3jbMatrixUnit p z b i j) _ = _ ∧
        r181ResponseEval p (p3jbMatrixUnit p z b j i) _ = _
    simp only [p3jb_actual_matrix_unit, p3jrDyad, p3jd_defect_unit,
        p3jd_defect_orthogonal p z b i j hij, p3jd_defect_orthogonal p z b j i (Ne.symm hij),
        omegaHaarCompletion_scale_zero, omegaHaarCompletion_scale_one, and_self]

theorem g_escape_finite_commutator_gap (p : N) (x y : A p) :
    ∃ a : I, ∀ d : I, OmegaHaarAnchorLE a d →
        let u := gEscapeProbe p d
        V p u (D p (M p x y) (L p (-𝟙) (M p y x))) = 𝟘 ∧ V p u (U p) = 𝟙 := by
    let t := D p (M p x y) (L p (-𝟙) (M p y x))
    obtain ⟨a,ha⟩ := g_escape_finite_vector p [t]
    refine ⟨a,fun d hd => ⟨(ha d hd t (List.Mem.head _)).trans ?_,g_escape_probe_unit p d⟩⟩
    rw [show t = D p (M p x y) (L p (-𝟙) (M p y x)) from rfl, g_escape_add,
        g_escape_scale, g_escape_mul, g_escape_mul, neg_mul, one_mul, mul_comm (W p y),
        add_neg_cancel]

end LocalStar.Rootless
