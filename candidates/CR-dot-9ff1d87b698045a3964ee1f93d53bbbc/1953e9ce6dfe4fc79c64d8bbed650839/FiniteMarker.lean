import MarkerModulus

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.FiniteMarker
open PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "Cut" => OmegaHaarAnchorIndex
local notation "d" => r86C_haarDist
local notation "U" => r163EdgeUnit
local notation "run" => PrimitiveConjugateMark.run
local notation "signed" => PrimitiveConjugateMark.signed
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "cap" => MarkerModulus.precision
local notation "third" => MarkerModulus.third
local notation "threshold" => MarkerModulus.threshold

def bounds : List Edge → TreeN
    | [] => o
    | e::L => TreeN.maxN (TurnBound.base e.1 e.2) (bounds L)

def freshBounds (p : N) (k : TreeN) : List Edge → TreeN
    | [] => o
    | e::L => TreeN.maxN (TurnBound.base (omegaStep o p e.2) (r248Arity k)) (freshBounds p k L)

theorem bound_member (e : Edge) (L : List Edge) (h : InL e L) : TreeN.PathLE (TurnBound.base e.1 e.2) (bounds L) := by
    induction L with
    | nil => exact False.elim h
    | cons x L ih =>
      rcases h with he | ht
      · subst x
        exact TreeN.le_maxN_left _ _
      · exact TreeN.le_trans (ih ht) (TreeN.le_maxN_right _ _)

theorem fresh_member (p : N) (k : TreeN) (e : Edge) (L : List Edge) (h : InL e L) :
    TreeN.PathLE (TurnBound.base (omegaStep o p e.2) (r248Arity k)) (freshBounds p k L) := by
    induction L with
    | nil => exact False.elim h
    | cons x L ih =>
      rcases h with he | ht
      · subst x
        exact TreeN.le_maxN_left _ _
      · exact TreeN.le_trans (ih ht) (TreeN.le_maxN_right _ _)

def parentWidth (c m : TreeN) (L : List Edge) : TreeN :=
    TreeN.maxN (TreeN.maxN TreeN.one c) (TreeN.maxN (bounds L) (threshold (third m)))
def childWidth (p : N) (k m : TreeN) (L : List Edge) : TreeN :=
    TreeN.maxN (bounds L) (TreeN.maxN (freshBounds p k L) (threshold (third m)))
def finiteWord (p : N) (c m : TreeN) (L : List Edge) : List Cut :=
    let k := parentWidth c m L
    let n := childWidth p k m L
    PrimitiveRowMark.markerWord p (omegaStep o p c) k n (s n)

theorem cap_double (m : TreeN) : cap (s m)+cap (s m) = cap m := by
    unfold MarkerModulus.precision
    rw [← ofQ_add,eps_succ_add]

theorem root_cap (k n m : TreeN) (hk : TreeN.PathLE (threshold (third m)) k)
    (hn : TreeN.PathLE (threshold (third m)) n) :
    PrimitiveRowMark.parentError k + (PrimitiveRowMark.rowError n + (PrimitiveRowMark.parentError k + PrimitiveRowMark.rowError n)) ≤ cap m := by
    obtain ⟨hr,hp,hf,_⟩ := MarkerModulus.error_moduli k (third m) hk
    have hn' := (MarkerModulus.error_moduli n (third m) hn).2.2.2
    have hparent := TreeR.add_le_add hr (TreeR.add_le_add hp hf)
    change PrimitiveRowMark.parentError k ≤ cap (third m)+(cap (third m)+cap (third m)) at hparent
    apply TreeR.le_trans (TreeR.add_le_add hparent (TreeR.add_le_add hn' (TreeR.add_le_add hparent hn')))
    let t := cap (third m)
    have he : (t+(t+t))+(t+((t+(t+t))+t)) = ((t+t)+(t+t))+((t+t)+(t+t)) := by
      let X := PE.var o
      have hc : polyCheck ((X+(X+X))+(X+((X+(X+X))+X))) (((X+X)+(X+X))+((X+X)+(X+X))) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [t]) hc
    change (t+(t+t))+(t+((t+(t+t))+t)) ≤ cap m
    rw [he]
    unfold t MarkerModulus.third
    rw [cap_double,cap_double,cap_double]
    exact TreeR.le_refl _

theorem off_cap (k n m : TreeN) (hk : TreeN.PathLE (threshold (third m)) k)
    (hn : TreeN.PathLE (threshold (third m)) n) :
    PrimitiveRowMark.rowError k + (PrimitiveRowMark.rowError n + (PrimitiveRowMark.rowError k + PrimitiveRowMark.rowError n)) ≤ cap m := by
    have hk' := (MarkerModulus.error_moduli k (third m) hk).2.2.2
    have hn' := (MarkerModulus.error_moduli n (third m) hn).2.2.2
    apply TreeR.le_trans (TreeR.add_le_add hk' (TreeR.add_le_add hn' (TreeR.add_le_add hk' hn')))
    unfold MarkerModulus.third
    rw [← add_assoc,cap_double,cap_double]
    exact TreeR.ofQ_le_ofQ (TOField.eps_succ_le m)

theorem finite_marker (p : N) (c m : TreeN) (L : List Edge) (e : Edge) (he : InL e L) :
    d p (run p (finiteWord p c m L) (U p e)) (signed p (decide (e = (p,c))) (U p e)) ≤ cap m := by
    let k := parentWidth c m L
    let n := childWidth p k m L
    have hk1 : TreeN.PathLE TreeN.one k := TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_left _ _)
    have hkc : TreeN.PathLE c k := TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_left _ _)
    have hkb : TreeN.PathLE (bounds L) k := TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_right _ _)
    have hkm : TreeN.PathLE (threshold (third m)) k := TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_right _ _)
    have hnb : TreeN.PathLE (bounds L) n := TreeN.le_maxN_left _ _
    have hnf : TreeN.PathLE (freshBounds p k L) n := TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_right _ _)
    have hnm : TreeN.PathLE (threshold (third m)) n := TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_right _ _)
    have hkb' := TreeN.le_trans (bound_member e L he) hkb
    have hnb' := TreeN.le_trans (bound_member e L he) hnb
    have hnf' := TreeN.le_trans (fresh_member p k e L he) hnf
    rcases e with ⟨v,j⟩
    change d p (run p (PrimitiveRowMark.markerWord p (omegaStep o p c) k n (s n)) (U p (v,j))) (signed p (decide ((v,j) = (p,c))) (U p (v,j))) ≤ cap m
    by_cases hv : p = v
    · subst v
      let i : (J k) := ⟨c, TreeN.lt_succ_of_le (TreeN.le_trans hkc (TreeN.le_succ k))⟩
      have hj := TreeN.le_of_maxN_le_right hkb'
      let j' : (J k) := ⟨j, TreeN.lt_succ_of_le (TreeN.le_trans hj (TreeN.le_succ k))⟩
      have heq : decide (i = j') = decide ((p,j) = (p,c)) := by
        by_cases h : j = c
        · subst j
          have hh : i = j' := Child.ext rfl
          rw [decide_eq_true hh,decide_eq_true rfl]
        · have hh : i ≠ j' := fun hh => h (congrArg Child.idx hh).symm
          have hh' : (p,j) ≠ (p,c) := fun hh => h (congrArg Prod.snd hh)
          rw [decide_eq_false hh,decide_eq_false hh']
      have h := PrimitiveRowMark.marker_selected_row p k n (s n) hk1 (TreeN.le_succ _) i j' hnb' hnf'
      rw [heq] at h
      exact TreeR.le_trans h (root_cap k n m hkm hnm)
    · have hneq : (v,j) ≠ (p,c) := fun h => hv (congrArg Prod.fst h).symm
      rw [decide_eq_false hneq]
      exact TreeR.le_trans (PrimitiveRowMark.marker_offroot p (omegaStep o p c) v k n (s n) j hv hkb' hnb' (TreeN.le_succ _)) (off_cap k n m hkm hnm)

end LocalStar.Rootless.FiniteMarker
