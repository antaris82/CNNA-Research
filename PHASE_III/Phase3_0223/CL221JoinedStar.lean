import Phase3_0221.CL219StarSampling

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.JoinedStar
open StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "Q" => r249Base
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "M" => omegaHaarCompletion_reflection
local notation "I" => Child (r248Arity o)
local notation "J" => Child (r248Arity TreeN.one)
local notation "t" => omegaRealTwo

def v (u : N) (i : I) := omegaStep o u i.idx

def tip (u : N) (i : I) (j : J) := omegaStep o (v u i) j.idx

def fresh : J := ⟨TreeN.two,TreeN.lt_succ_self _⟩

def old : J := ⟨o,TreeN.zero_lt_succ _⟩

def mode (u : N) (i : I) (j : J) : H u :=
    R (tip u i j) u (r249Eval (tip u i j) o [] i)

def y (u : N) (i : I) := mode u i fresh

def z (u : N) (i : I) := mode u i old

def D0 (u : N) : H u → H u := P u (Q u o)

def E0 (u : N) : H u → H u := star u o TreeN.one

def D1 (u : N) (i : I) : H u → H u := P u (Q (v u i) TreeN.one)

def E1 (u : N) (i : I) (x : H u) : H u :=
    R (v u i) u (star (v u i) TreeN.one StarSampling.seven (R u (v u i) x))

def W0 (u : N) : H u → H u := turn u o TreeN.one

def W1 (u : N) (i : I) (x : H u) : H u :=
    R (v u i) u (turn (v u i) TreeN.one StarSampling.seven (R u (v u i) x))

def triple {α : Type} (f : α → α) (x : α) := f (f (f x))

theorem shared_cut (u : N) (i : I) (x : H u) :
    D1 u i x = P u (cut u o TreeN.one i) x := rfl

theorem child_fix (p : N) (k m : TreeN) (j : Child (r248Arity k)) (x : H p)
    (hx : P p (cut p k m j) x = x) : star p k m x = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    have hh : P p (cut p k m j) (star p k m w) = P p (cut p k m j) w :=
      present p k m j _ w (Child.nodup_enum _) (Child.mem_enum _ j)
    rw [← star_pair,← hx,← omegaHaarCompletion_reminimize_selfAdjoint,hh,
      omegaHaarCompletion_reminimize_selfAdjoint]

theorem mode_unit (u : N) (i : I) (j : J) : B u (mode u i j) (mode u i j) = 𝟙 := by
    rw [mode,r252_rebase_pair,r249_eval_unit]

theorem y_unit (u : N) (i : I) : B u (y u i) (y u i) = 𝟙 := mode_unit u i fresh

theorem z_unit (u : N) (i : I) : B u (z u i) (z u i) = 𝟙 := mode_unit u i old

theorem mode_fixed (u : N) (i : I) (j : J) (a : OmegaHaarAnchorIndex)
    (ha : OmegaSelectedWordReach o a.root (r248Arity a.b) (tip u i j)) :
    P u a (mode u i j) = mode u i j := by
    have hf : P u (Q (tip u i j) o) (mode u i j) = mode u i j := by
      rw [mode,← omegaHaarCompletion_reminimize_rebase,r249_eval_fixed]
    have hn : OmegaHaarAnchorLE (Q (tip u i j) o) a := ⟨TreeN.zero_le _,ha⟩
    rw [← hf,omegaHaarCompletion_reminimize_nested_up u _ _ hn]

theorem d1_mode (u : N) (i : I) (j : J) : D1 u i (mode u i j) = mode u i j := by
    apply mode_fixed
    exact (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[j],rfl⟩

theorem e0_mode (u : N) (i : I) (j : J) : E0 u (mode u i j) = mode u i j :=
    child_fix u o TreeN.one i _ (d1_mode u i j)

theorem e1_child (u : N) (i : I) (j : J) :
    P (v u i) (cut (v u i) TreeN.one StarSampling.seven j) (R u (v u i) (mode u i j)) =
      R u (v u i) (mode u i j) := by
    rw [← omegaHaarCompletion_reminimize_rebase]
    exact congrArg (R u (v u i)) (mode_fixed u i j _
      ((omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[],rfl⟩))

theorem e1_mode (u : N) (i : I) (j : J) : E1 u i (mode u i j) = mode u i j := by
    rw [E1,child_fix _ _ _ j _ (e1_child u i j),omegaHaarCompletion_rebase_comp,
      omegaHaarCompletion_rebase_id]

theorem d0_z (u : N) (i : I) : D0 u (z u i) = z u i := by
    let j : I := ⟨o,TreeN.zero_lt_succ _⟩
    apply mode_fixed
    exact (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[j,i],rfl⟩

theorem omitted (u : N) (i : I) :
    R251EdgeDisjoint (Q u o) (Q (tip u i fresh) o) := by
    apply r251_disjoint_of_no_reach
    · intro h
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      have hh := omegaDescend_word_injective o u (ArityEmbedding.wordOmega w) [TreeN.two,i.idx] hw
      cases w with
      | nil => cases hh
      | cons j w =>
        change j.idx :: ArityEmbedding.wordOmega w = [TreeN.two,i.idx] at hh
        have hj : TreeN.PathLT j.idx TreeN.two := j.lt
        rw [(List.cons.inj hh).1] at hj
        exact TreeN.lt_irrefl _ hj
    · intro h
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      have hh : omegaDescend o u (appL (ArityEmbedding.wordOmega w) [TreeN.two,i.idx]) = u := by
        rw [omegaDescend_appL_words]
        exact hw
      have he := omega_no_forward_cycle o u _ hh
      rw [p3wl_appL_eq_append] at he
      have hn := (List.append_eq_nil_iff.mp he).2
      cases hn

theorem d0_y (u : N) (i : I) : D0 u (y u i) = Z u := by
    have h := mode_fixed u i fresh (Q (tip u i fresh) o)
      ((omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[],rfl⟩)
    rw [D0,y,← h,omegaHaarCompletion_reminimize_disjoint_zero u _ _ _ (omitted u i)]

theorem y_z_orthogonal (u : N) (i : I) : B u (y u i) (z u i) = 𝟘 := by
    have h := omegaHaarCompletion_reminimize_selfAdjoint u (Q u o) (y u i) (z u i)
    change B u (D0 u (y u i)) _ = B u _ (D0 u (z u i)) at h
    rw [d0_y,d0_z,omegaHaarCompletion_pair_zero_left] at h
    exact h.symm

theorem turn_on_child (p : N) (k m : TreeN) (x : H p) (h : star p k m x = x) :
    turn p k m x = M p (Q p k) x := by
    have hh : childMirror p k m x = x := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [child_read,h,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]
    exact congrArg (M p (Q p k)) hh

theorem turn_fixed (p : N) (k m : TreeN) (x : H p)
    (hd : P p (Q p k) x = x) (he : star p k m x = x) :
    turn p k m x = x := by
    rw [turn_on_child p k m x he]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_reflection_right,hd,omegaRealTwo_mul_eq_add,add_assoc,
        add_neg_cancel,add_zero]

theorem turn_neg (p : N) (k m : TreeN) (x : H p) :
    turn p k m (G p x) = G p (turn p k m x) := by
    change M p (Q p k) (childMirror p k m (G p x)) = G p (M p (Q p k) (childMirror p k m x))
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [← omegaHaarCompletion_reflection_selfAdjoint,← child_self,
        omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
        child_self,omegaHaarCompletion_reflection_selfAdjoint]

theorem turn_add (p : N) (k m : TreeN) (x w : H p) :
    turn p k m (A p x w) = A p (turn p k m x) (turn p k m w) := by
    let a := Q p k
    let e := childMirror p k m
    change M p a (e (A p x w)) = A p (M p a (e x)) (M p a (e w))
    apply omegaHaarCompletion_pair_ext p
    intro h
    unfold e
    rw [← omegaHaarCompletion_reflection_selfAdjoint,← child_self,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        child_self,child_self,omegaHaarCompletion_reflection_selfAdjoint,
        omegaHaarCompletion_reflection_selfAdjoint]

theorem y_flips (u : N) (i : I) : W0 u (y u i) = G u (y u i) := by
    have he : star u o TreeN.one (y u i) = y u i := e0_mode u i fresh
    have hd : P u (Q u o) (y u i) = Z u := d0_y u i
    rw [W0,turn_on_child u o TreeN.one _ he]
    apply omegaHaarCompletion_pair_ext u
    intro w
    rw [omegaHaarCompletion_pair_reflection_right,hd,omegaHaarCompletion_pair_zero_right,
      mul_zero,zero_add,omegaHaarCompletion_pair_neg_right]

theorem z_stays (u : N) (i : I) : W0 u (z u i) = z u i :=
    turn_fixed u o TreeN.one _ (d0_z u i) (e0_mode u i old)

theorem second_stays (u : N) (i : I) (j : J) : W1 u i (mode u i j) = mode u i j := by
    have hd : P (v u i) (Q (v u i) TreeN.one) (R u (v u i) (mode u i j)) =
        R u (v u i) (mode u i j) := by
      rw [← omegaHaarCompletion_reminimize_rebase]
      exact congrArg (R u (v u i)) (d1_mode u i j)
    rw [W1,turn_fixed _ _ _ _ hd (child_fix _ _ _ j _ (e1_child u i j)),
      omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem y_first (u : N) (i : I) : triple (W0 u) (y u i) = G u (y u i) := by
    have hn (x : H u) : G u (G u x) = x := by
      apply omegaHaarCompletion_pair_ext u
      intro w
      rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
    have hh : W0 u (G u (y u i)) = G u (W0 u (y u i)) := turn_neg u o TreeN.one _
    rw [triple,y_flips,hh,y_flips,hn,y_flips]

theorem y_second (u : N) (i : I) : triple (W1 u i) (y u i) = y u i := by
    rw [triple,y,second_stays,second_stays,second_stays]

theorem z_first (u : N) (i : I) : triple (W0 u) (z u i) = z u i := by
    rw [triple,z_stays,z_stays,z_stays]

theorem z_second (u : N) (i : I) : triple (W1 u i) (z u i) = z u i := by
    rw [triple,z,second_stays,second_stays,second_stays]

theorem first_resonance (u : N) (x : H u) :
    D0 u (triple (W0 u) x) = D0 u (triple (W0 u) (D0 u x)) :=
    factor u o TreeN.one (TreeN.zero_lt_succ _) StarSampling.binary_triple x

theorem second_rebase (u : N) (i : I) (x : H u) :
    triple (W1 u i) x = R (v u i) u
      (triple (turn (v u i) TreeN.one StarSampling.seven) (R u (v u i) x)) := by
    unfold triple W1
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
      omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem second_resonance (u : N) (i : I) (x : H u) :
    D1 u i (triple (W1 u i) x) = D1 u i (triple (W1 u i) (D1 u i x)) := by
    have hl : TreeN.PathLT TreeN.one StarSampling.seven :=
      TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)
    rw [second_rebase,second_rebase,D1,← omegaHaarCompletion_reminimize_rebase,
      ← omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_reminimize_rebase u (v u i)]
    exact congrArg (R (v u i) u)
      (factor (v u i) TreeN.one StarSampling.seven hl StarSampling.ternary_nine (R u (v u i) x))

theorem shared_read (u : N) (i : I) (x : H u) : D1 u i (E0 u x) = D1 u i x :=
    present u o TreeN.one i _ x (Child.nodup_enum _) (Child.mem_enum _ i)

theorem shared_fixed (u : N) (i : I) (x : H u) (hx : D1 u i x = x) : E0 u x = x :=
    child_fix u o TreeN.one i x hx

def probe (u : N) (i : I) := A u (y u i) (z u i)

theorem d1_probe (u : N) (i : I) : D1 u i (probe u i) = probe u i := by
    have hh (j : J) : P u (Q (v u i) TreeN.one) (mode u i j) = mode u i j := d1_mode u i j
    rw [probe,D1,y,z,omegaHaarCompletion_reminimize_add,hh,hh]

theorem d0_probe (u : N) (i : I) : D0 u (probe u i) = z u i := by
    have hy : P u (Q u o) (y u i) = Z u := d0_y u i
    have hz : P u (Q u o) (z u i) = z u i := d0_z u i
    rw [probe,D0,omegaHaarCompletion_reminimize_add,hy,hz,omegaHaarCompletion_zero_add]

theorem probe_first (u : N) (i : I) :
    triple (W0 u) (probe u i) = A u (G u (y u i)) (z u i) := by
    have ht (x w : H u) : W0 u (A u x w) = A u (W0 u x) (W0 u w) := turn_add u o TreeN.one x w
    rw [probe,triple,ht,ht,ht]
    change A u (triple (W0 u) (y u i)) (triple (W0 u) (z u i)) = _
    rw [y_first,z_first]

theorem probe_second (u : N) (i : I) :
    triple (W1 u i) (probe u i) = probe u i := by
    have ht (x w : H u) : W1 u i (A u x w) = A u (W1 u i x) (W1 u i w) := by
      unfold W1
      rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]
    rw [probe,triple,ht,ht,ht]
    change A u (triple (W1 u i) (y u i)) (triple (W1 u i) (z u i)) = _
    rw [y_second,z_second]

theorem shared_first (u : N) (i : I) :
    D1 u i (triple (W0 u) (probe u i)) = triple (W0 u) (probe u i) := by
    have hh (j : J) : P u (Q (v u i) TreeN.one) (mode u i j) = mode u i j := d1_mode u i j
    rw [probe_first,D1,y,z,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_neg,hh,hh]

theorem phase_test (u : N) (i : I) :
    B u (probe u i) (D1 u i (triple (W0 u) (probe u i))) = 𝟘 ∧
    B u (probe u i) (D1 u i (triple (W1 u i) (probe u i))) = t := by
    have hy : B u (probe u i) (y u i) = 𝟙 := by
      rw [probe,omegaHaarCompletion_pair_add_left,y_unit,omegaHaarCompletion_pair_comm,
        y_z_orthogonal,add_zero]
    have hz : B u (probe u i) (z u i) = 𝟙 := by
      rw [probe,omegaHaarCompletion_pair_add_left,z_unit,y_z_orthogonal,zero_add]
    constructor
    · rw [shared_first,probe_first,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_neg_right,hy,hz,neg_add_cancel]
    · rw [probe_second,d1_probe]
      change B u (probe u i) (A u (y u i) (z u i)) = _
      rw [omegaHaarCompletion_pair_add_right,hy,hz]
      rfl

theorem phase_separation (u : N) (i : I) :
    D1 u i (triple (W0 u) (probe u i)) ≠ D1 u i (triple (W1 u i) (probe u i)) := by
    intro he
    obtain ⟨hl,hr⟩ := phase_test u i
    rw [he,hr] at hl
    have hp := TreeR.ofQ_lt_ofQ r241C_two_pos
    rw [ofQ_zero,ofQ_add,ofQ_one] at hp
    change 𝟘 < t at hp
    rw [hl] at hp
    exact TreeR.lt_irrefl _ hp

theorem no_joint_record (u : N) (i : I) (a : H u) :
    ¬ (E0 u a = E0 u (triple (W0 u) (probe u i)) ∧
       D1 u i a = D1 u i (triple (W1 u i) (probe u i))) := by
    rintro ⟨he,hd⟩
    have hh := congrArg (D1 u i) he
    rw [shared_read,shared_read] at hh
    exact phase_separation u i (hh.symm.trans hd)

theorem parent_readings_agree_here (u : N) (i : I) :
    D0 u (probe u i) = D0 u (triple (W0 u) (probe u i)) ∧
    D1 u i (probe u i) = D1 u i (triple (W1 u i) (probe u i)) := by
    rw [first_resonance,d0_probe,z_first,d0_z,probe_second]
    exact ⟨rfl,rfl⟩

end LocalStar.Rootless.JoinedStar
