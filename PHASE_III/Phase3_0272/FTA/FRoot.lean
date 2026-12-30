import Phase3_0272.FTA.FNames

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

structure Problem where
    c : Z
    cs : List Z
    prev : Split (Word.depth cs)

namespace Problem

variable (P : Problem)
def Hit (k : TreeN) := {v : Point // good (P.c::P.cs) (precision (Word.depth P.cs) k) v}

def initial : P.Hit o := by
    let j := precision (Word.depth P.cs) o
    let x := pick (P.c::P.cs) j (fun _ => true) (by
        obtain ⟨u,hu⟩ := residualSmall P.prev (value P.c) (P.cs.map value) (depthMap _ _) _ (dp j)
        obtain ⟨v,_,hv⟩ := rationalHit _ u u 𝟙 _ (by rw [add_neg_cancel,zeroM];exact z1) hu
        exact ⟨v,rfl,hv⟩)
    exact ⟨x.val,x.property.2⟩

def advance (k : TreeN) (y : P.Hit k) :
        { x : P.Hit (s k) // radius y.val x.val < eps (s k) } := by
    let j := precision (Word.depth P.cs) (s k)
    by_cases h : cheap (P.c::P.cs) j y.val = true
    · refine ⟨⟨y.val,cheap_ok _ _ _ h⟩,?_⟩
      change radius y.val y.val < _
      unfold radius
      rw [add_neg_cancel,add_neg_cancel,abs_zero,ite_self]
      exact eps_pos _
    let x := pick (P.c::P.cs) j (fun v => decide (radius y.val v < eps (s k))) (by
        obtain ⟨u,hd,hu⟩ := nearby P.prev (value P.c) (P.cs.map value)
            (depthMap _ _) k (embedded y.val) y.property
        obtain ⟨v,hv,h⟩ := rationalHit _ _ _ _ _ hd hu
        exact ⟨v,decide_eq_true (lt_of_ofQ_lt (TreeR.lt_of_le_of_lt (norm_le _ _) hv)),h⟩)
    exact ⟨⟨x.val,x.property.2⟩,of_decide_eq_true x.property.1⟩

def walk : (k : TreeN) → P.Hit k
    | [] => P.initial
    | .only::k => (P.advance k (walk k)).val

def pt (k : TreeN) := (P.walk k).val

theorem jump (k : TreeN) : radius (P.pt k) (P.pt (s k)) ≤ eps (s k) :=
    TOField.le_of_lt (P.advance k (P.walk k)).property

def root : Z :=
    (CSeq.ofRegular (fun k => (P.pt k).1) (regular _ (fun k =>
        TOField.le_trans (fst_le _ _) (P.jump k))),
     CSeq.ofRegular (fun k => (P.pt k).2) (regular _ (fun k =>
        TOField.le_trans (snd_le _ _) (P.jump k))))

theorem vanishes : horner 𝟙 (value P.c::P.cs.map value) (value P.root) = 𝟘 := by
    have H : Approaches (fun k => embedded (P.pt k)) (value P.root) :=
        ⟨TreeR.ofQ_seq_converges P.root.1,TreeR.ofQ_seq_converges P.root.2⟩
    refine (H.eval _ _).unique (zero_limit _ (fun k => mod_test _ k ?_))
    exact TreeR.le_trans (weak (P.walk k).property) (dmono (precision_ge _ k))

end Problem

theorem ofPrev (c : C) (cs : List C) (h : Split (Word.depth cs)) :
        ∃ v, horner 𝟙 (c::cs) v = 𝟘 := by
    obtain ⟨x,hx⟩ := named c
    obtain ⟨xs,hs⟩ := namedList cs
    have eq := depthMap value xs
    rw [hs] at eq
    let P : Problem := ⟨x,xs,eq ▸ h⟩
    rw [← hx,← hs]
    exact ⟨value P.root,P.vanishes⟩

theorem byDegree (n : TreeN) : Split n := by
    induction n with
    | nil =>
        intro xs h
        cases xs with
        | nil => exact ⟨[],rfl,fun _ => rfl⟩
        | cons => cases h
    | cons j n ih =>
        cases j
        intro xs h
        cases xs with
        | nil => cases h
        | cons c cs =>
            have hn : Word.depth cs = n := (List.cons.inj h).2
            obtain ⟨r,hr⟩ := ofPrev c cs (hn.symm ▸ ih)
            obtain ⟨rs,hd,hf⟩ := fibre ih c cs hn r
            exact ⟨rs,hd,fun z => by rw [hf z,hr,add_zero]⟩

theorem monic : EveryRoot (𝟙:C) := fun c cs => ofPrev c cs (byDegree _)
theorem fundamental : UnitSplitting := normalize monic

theorem nonzero_iff_markov : NESplitting ↔ TreeR.MarkovPrinciple :=
    ⟨fun h => (nonzero_strength.mp h).2,fun m => nonzero_strength.mpr ⟨fundamental,m⟩⟩

end CNNA.WordPolar.Track.FTA
