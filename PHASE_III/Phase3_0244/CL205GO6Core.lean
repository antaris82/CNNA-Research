import Phase3_0201.FoilO6WindowReadout
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "X" => ffLateralOut
local notation "W" => ffO6WeightedWindow
local notation "C" => FFO6WindowCore
local notation "w" => ffO6LadderWeight

variable {p : N} {g : FFLateralSite}

theorem core_window_independent (u : TreeN → F) (v : Bool) {k l : TreeN}
    (h : TreeN.PathLE k l) {x : H p} (hx : C p g k x) :
    W p g u v k x = W p g u v l x := by
    induction hx with
    | zero => rw [ff_o6_window_zero, ff_o6_window_zero]
    | mode j hj =>
        have hl := TreeN.lt_of_lt_of_le hj h
        cases v
        · exact (ff_o6_window_inside p g u false k j hj).trans
            (ff_o6_window_inside p g u false l j hl).symm
        · cases j with
          | nil => exact (ff_o6_window_lower_first p g u k).trans (ff_o6_window_lower_first p g u l).symm
          | cons t j =>
            cases t
            have hk' := TreeN.lt_trans (TreeN.lt_succ_self j) hj
            have hl' := TreeN.lt_trans (TreeN.lt_succ_self j) hl
            exact (ff_o6_window_inside p g u true k j hk').trans
                (ff_o6_window_inside p g u true l j hl').symm
    | scale c hx ih => rw [ff_o6_weighted_window_scale, ff_o6_weighted_window_scale, ih]
    | add hx hy ix iy => rw [ff_o6_weighted_window_add, ff_o6_weighted_window_add, ix, iy]

structure ArmRep (p : N) (g : FFLateralSite) where
    size : TreeN
    vec : H p
    supported : C p g size vec

def ArmRel (x y : ArmRep p g) : Prop := x.vec = y.vec

def Arm (p : N) (g : FFLateralSite) := Quot (@ArmRel p g)

def put (x : ArmRep p g) : Arm p g := Quot.mk _ x

def read : Arm p g → H p := Quot.lift ArmRep.vec (fun _ _ h => h)

theorem read_injective (x y : Arm p g) (h : read x = read y) : x = y := by
    induction x using Quot.ind with
    | mk a =>
        induction y using Quot.ind with
        | mk b => exact Quot.sound (show ArmRel a b from h)

def onRep (u : TreeN → F) (v : Bool) (x : ArmRep p g) : ArmRep p g :=
    ⟨s x.size, W p g u v x.size x.vec, ff_o6_weighted_window_range p g u v x.size x.vec⟩

theorem onRep_respects (u : TreeN → F) (v : Bool) (x y : ArmRep p g) (h : ArmRel x y) :
    ArmRel (onRep u v x) (onRep u v y) := by
    change x.vec = y.vec at h
    change W p g u v x.size x.vec = W p g u v y.size y.vec
    rcases TreeN.le_total x.size y.size with hxy | hyx
    · rw [core_window_independent u v hxy x.supported, h]
    · rw [core_window_independent u v hyx y.supported, h]

def act (u : TreeN → F) (v : Bool) : Arm p g → Arm p g :=
    Quot.lift (fun x => put (onRep u v x))
      (fun x y h => Quot.sound (onRep_respects u v x y h))

theorem act_window (u : TreeN → F) (v : Bool) (x : ArmRep p g) (l : TreeN)
    (hl : TreeN.PathLE x.size l) :
    read (act u v (put x)) = W p g u v l x.vec :=
    core_window_independent u v hl x.supported

theorem arm_adjoint (u : TreeN → F) (x y : Arm p g) :
    B p (read (act u false x)) (read y) = B p (read x) (read (act u true y)) := by
    induction x using Quot.ind with
    | mk a =>
        induction y using Quot.ind with
        | mk b =>
            change B p (read (act u false (put a))) b.vec = B p a.vec (read (act u true (put b)))
            rcases TreeN.le_total a.size b.size with h | h
            · rw [act_window u false a b.size h, act_window u true b b.size (TreeN.le_refl _),
                ff_o6_weighted_window_adjoint]
            · rw [act_window u true b a.size h, act_window u false a a.size (TreeN.le_refl _),
                ff_o6_weighted_window_adjoint]

theorem arm_ccr (r : F) (hr : 𝟘 ≤ r) (x : Arm p g) :
    D p (read (act (w r) true (act (w r) false x)))
        (read (act (w r) false (act (w r) true x))) = S p r (read x) := by
    induction x using Quot.ind with
    | mk a =>
        have h := TreeN.le_of_lt (TreeN.lt_succ_self a.size)
        change D p (W p g (w r) true (s a.size) (W p g (w r) false a.size a.vec))
          (W p g (w r) false (s a.size) (W p g (w r) true a.size a.vec)) = S p r a.vec
        rw [core_window_independent (w r) false h a.supported,
            core_window_independent (w r) true h a.supported]
        exact ff_o6_window_bracket_stabilizes p g r hr a.size (s a.size) h a.vec a.supported

def mode (p : N) (g : FFLateralSite) (j : TreeN) : Arm p g :=
    put ⟨s j, X p g j, FFO6WindowCore.mode j (TreeN.lt_succ_self _)⟩

theorem raise_mode (u : TreeN → F) (j : TreeN) :
    read (act u false (mode p g j)) = S p (u j) (X p g (s j)) :=
    ff_o6_window_inside p g u false (s j) j (TreeN.lt_succ_self _)

theorem lower_mode (u : TreeN → F) (j : TreeN) :
    read (act u true (mode p g (s j))) = S p (u j) (X p g j) :=
    ff_o6_window_inside p g u true (s (s j)) j
      (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))

theorem lower_vacuum (u : TreeN → F) :
    read (act u true (mode p g o)) = Z p :=
    ff_o6_window_lower_first p g u (s o)

theorem core_mono {k l : TreeN} (h : TreeN.PathLE k l) {x : H p}
    (hx : C p g k x) : C p g l x := by
    induction hx with
    | zero => exact FFO6WindowCore.zero
    | mode j hj => exact FFO6WindowCore.mode j (TreeN.lt_of_lt_of_le hj h)
    | scale c hx ih => exact FFO6WindowCore.scale c ih
    | add hx hy ix iy => exact FFO6WindowCore.add ix iy

theorem arm_support (x : Arm p g) : ∃ k, C p g k (read x) := by
    induction x using Quot.ind with
    | mk a => exact ⟨a.size, a.supported⟩

theorem act_from_support (u : TreeN → F) (v : Bool) (x : Arm p g) {k : TreeN}
    (h : C p g k (read x)) : read (act u v x) = W p g u v k (read x) := by
    have e : x = put (⟨k,read x,h⟩ : ArmRep p g) := read_injective _ _ rfl
    exact congrArg (fun y : Arm p g => read (act u v y)) e

theorem arm_scale (c : F) (x : Arm p g) :
    ∃ z : Arm p g, read z = S p c (read x) ∧
        ∀ (u : TreeN → F) (v : Bool), read (act u v z) = S p c (read (act u v x)) := by
    obtain ⟨k,h⟩ := arm_support x
    refine ⟨put ⟨k,_,FFO6WindowCore.scale c h⟩,rfl,?_⟩
    intro u v
    rw [act_from_support u v x h]
    exact ff_o6_weighted_window_scale p g u v k c (read x)

theorem arm_add (x y : Arm p g) :
    ∃ z : Arm p g, read z = A p (read x) (read y) ∧
        ∀ (u : TreeN → F) (v : Bool),
            read (act u v z) = A p (read (act u v x)) (read (act u v y)) := by
    obtain ⟨k,hx⟩ := arm_support x
    obtain ⟨l,hy⟩ := arm_support y
    have tx := core_mono (TreeN.le_maxN_left k l) hx
    have ty := core_mono (TreeN.le_maxN_right k l) hy
    refine ⟨put ⟨_,_,FFO6WindowCore.add tx ty⟩,rfl,?_⟩
    intro u v
    rw [act_from_support u v x tx, act_from_support u v y ty]
    exact ff_o6_weighted_window_add p g u v (TreeN.maxN k l) _ _

theorem arm_weight_apart (r : F) (hr : 𝟘 < r) (j : TreeN) :
    RApart (w r j) 𝟘 := by
    have hc : 𝟘 < ffO6LadderCount (s j) :=
        TreeR.ofQ_lt_ofQ (TOField.natCast_pos (TreeN.zero_lt_succ j))
    apply TreeR.apart_of_apart_mul_left (y := w r j)
    rw [ff_o6_ladder_weight_squares r (TreeR.le_of_lt hr)]
    exact Or.inr (TreeR.mul_pos hc hr)

theorem arm_vacuum_iff (r : F) (hr : 𝟘 < r) (x : Arm p g) :
    read (act (w r) true x) = Z p ↔ ∃ c : F, read x = S p c (X p g o) := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := arm_support x
      refine ⟨B p (X p g o) (read x),?_⟩
      apply ff_o6_core_ext p g (s k)
      · exact core_mono (TreeN.le_of_lt (TreeN.lt_succ_self _)) hk
      · exact FFO6WindowCore.scale _ (FFO6WindowCore.mode o (TreeN.zero_lt_succ _))
      intro j _
      rw [omegaHaarCompletion_pair_scale_right]
      cases j with
      | nil =>
        change B p (X p g o) _ = _ * B p (X p g o) (X p g o)
        rw [ff_o6_lateral_unit, mul_one]
      | cons t j =>
        cases t
        have h0 := (ff_buffer_arm_gram p g.node g.arity g.out).2 (s j) o
            (fun he => TreeN.lt_irrefl _ (he ▸ TreeN.zero_lt_succ j))
        change B p (X p g (s j)) (X p g o) = 𝟘 at h0
        change B p (X p g (s j)) _ = _ * B p (X p g (s j)) (X p g o)
        rw [h0,mul_zero]
        have hj := arm_adjoint (w r) (mode p g j) x
        rw [raise_mode, omegaHaarCompletion_pair_scale_left, h,
            omegaHaarCompletion_pair_zero_right] at hj
        exact TreeR.eq_zero_of_mul_eq_zero_of_apart (arm_weight_apart r hr j) hj
    · rintro ⟨c,hc⟩
      obtain ⟨k,hk⟩ := arm_support x
      rw [act_from_support _ _ x hk, hc, ff_o6_weighted_window_scale,
          ff_o6_window_lower_first, omegaHaarCompletion_scale_zeroVector]

theorem arm_no_energy_bound (r : F) (hr : 𝟘 < r) (b : F) (v : Bool) (p : N) (g : FFLateralSite) :
    ∃ x : Arm p g, omegaHaarCompletion_energy p (read x) = 𝟙 ∧
        b < omegaHaarCompletion_energy p (read (act (w r) v x)) := by
    obtain ⟨ri,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hr : RApart r 𝟘)
    obtain ⟨j,hj⟩ := TreeR.archimedean (ri*b)
    have hc : ffO6LadderCount j < ffO6LadderCount (s j) :=
        TreeR.ofQ_lt_ofQ (TOField.natCast_lt (TreeN.lt_succ_self j))
    have hm := TreeR.mul_lt_mul_of_pos_left hr (TreeR.lt_trans hj hc)
    rw [← mul_assoc,hi,one_mul,mul_comm r] at hm
    have unit (k : TreeN) : omegaHaarCompletion_energy p (read (mode p g k)) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact ff_o6_lateral_unit p g k
    cases v with
    | false =>
        refine ⟨mode p g j, unit j, ?_⟩
        rw [raise_mode, omegaHaarCompletion_energy_scale, ff_o6_ladder_weight_squares r
            (TreeR.le_of_lt hr), ← omegaHaarCompletion_pair_self, ff_o6_lateral_unit, mul_one]
        exact hm
    | true =>
        refine ⟨mode p g (s j), unit (s j), ?_⟩
        rw [lower_mode, omegaHaarCompletion_energy_scale, ff_o6_ladder_weight_squares r
            (TreeR.le_of_lt hr), ← omegaHaarCompletion_pair_self, ff_o6_lateral_unit, mul_one]
        exact hm

end LocalStar.Rootless.PaperG
