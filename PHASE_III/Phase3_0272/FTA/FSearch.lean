import Phase3_0272.FTA.FOrder
import TreeAnalysis.CompletenessStrength

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar

abbrev Name := CSeq Q
abbrev Z := Name × Name
def num (z : Point) : Z := (constSeq z.1,constSeq z.2)
def zadd (x y : Z) : Z := (addSeq x.1 y.1,addSeq x.2 y.2)
def zneg (x : Z) : Z := (negSeq x.1,negSeq x.2)
def zmul (x y : Z) : Z :=
    (addSeq (mulSeq x.1 y.1) (negSeq (mulSeq x.2 y.2)),
     addSeq (mulSeq x.2 y.1) (mulSeq x.1 y.2))
def sq (x : Z) : Name := addSeq (mulSeq x.1 x.1) (mulSeq x.2 x.2)
def one : Z := num (𝟙,𝟘)
def evalN (a : Z) : List Z → Z → Z
    | [],_ => a
    | c::cs,z => zadd (zmul (evalN a cs z) z) c

def cert (x : Name) (q : Q) (k : TreeN) : Bool := decide (approxAt x k + eps k < q)

theorem cert_ok {x : Name} {q : Q} {k : TreeN} (h : cert x q k = true) :
        mkR x < ofQ q := by
    have H := ofQ_lt_ofQ (of_decide_eq_true h)
    rw [ofQ_add] at H
    exact TreeR.lt_of_le_of_lt (approxAt_close x k).1 H

theorem cert_full {x : Name} {q : Q} (h : mkR x < ofQ q) :
        ∃ k, cert x q k = true := by
    obtain ⟨i,hi⟩ := gap h
    refine ⟨s i,decide_eq_true (lt_of_ofQ_lt ?_)⟩
    rw [ofQ_add]
    refine TreeR.lt_of_le_of_lt (ar (δ (s i)) (approxAt_close x (s i)).2) ?_
    change mkR x + δ (s i) + δ (s i) < _
    rw [add_assoc,twice]
    exact hi

def locate (test : Point → Bool) (f : Point → Name) (q : Q)
        (h : ∃ x, test x = true ∧ mkR (f x) < ofQ q) :
        { x : Point // test x = true ∧ mkR (f x) < ofQ q } := by
    let pass := fun p : Point × TreeN => test p.1 && cert (f p.1) q p.2
    have ok : ∃ p, pass p = true := by
        obtain ⟨x,ht,hx⟩ := h
        obtain ⟨k,hk⟩ := cert_full hx
        exact ⟨(x,k),Bool.and_eq_true_iff.mpr ⟨ht,hk⟩⟩
    let found := ((rationals.pair rationals).pair levels).search pass ok
    have good := Bool.and_eq_true_iff.mp found.property
    exact ⟨found.val.1,good.1,cert_ok good.2⟩

end CNNA.WordPolar.Track.FTA
