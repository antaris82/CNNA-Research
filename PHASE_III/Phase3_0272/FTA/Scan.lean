import Phase3_0272.FTA.RootChain
import Rootless_Global.G510CertifiedBooleanSearch

open CSR CRing TField TOField TreeR LocalStar.Rootless
namespace CNNA.WordPolar.Track

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar

structure Cover (α : Type) where
    atN : TreeN → List α
    full : ∀ a, ∃ i, ∀ n, TreeN.PathLE i n → a ∈ atN n

def prefixN : TreeN → List TreeN
    | [] => [[]]
    | _::n => s n :: prefixN n

theorem inPrefix (i n : TreeN) (h : TreeN.PathLE i n) : i ∈ prefixN n := by
    induction n with
    | nil =>
        cases h
        exact List.Mem.head _
    | cons c n ih =>
        cases c
        rcases TreeN.eq_or_lt_of_le h with e|l
        · rw [e]
          exact List.Mem.head _
        · exact List.Mem.tail _ (ih (TreeN.le_of_lt_succ l))

def levels : Cover TreeN := ⟨prefixN,fun i => ⟨i,inPrefix i⟩⟩

def Cover.pair {A B : Type} (a : Cover A) (b : Cover B) : Cover (A × B) where
    atN n := (a.atN n).flatMap (fun x => (b.atN n).map (fun y => (x,y)))
    full := by
        rintro ⟨x,y⟩
        obtain ⟨i,h⟩ := a.full x
        obtain ⟨j,k⟩ := b.full y
        refine ⟨TreeN.maxN i j, fun n hn => List.mem_flatMap.mpr ⟨x,h n ?_,List.mem_map.mpr ⟨y,k n ?_,rfl⟩⟩⟩
        · exact TreeN.le_trans (TreeN.le_maxN_left _ _) hn
        · exact TreeN.le_trans (TreeN.le_maxN_right _ _) hn

def Cover.image {A B : Type} (a : Cover A) (f : A → B) (onto : ∀ y, ∃ x, f x = y) : Cover B where
    atN n := (a.atN n).map f
    full y := by
        obtain ⟨x,rfl⟩ := onto y
        obtain ⟨i,h⟩ := a.full x
        exact ⟨i,fun n hn => List.mem_map.mpr ⟨x,h n hn,rfl⟩⟩

def zeds : Cover TreeZ := (levels.pair levels).image (fun t => TreeZ.mkZ t.1 t.2)
    (fun z => ⟨(z.pos,z.neg),TreeZ.mkZ_self z⟩)

def rationals : Cover Q := (zeds.pair levels).image
    (fun t => TreeQ.ofF ⟨t.1,s t.2,TreeN.zero_lt_succ _⟩) (by
        intro q
        induction q using TreeQ.ind_ofF with
        | h f =>
            obtain ⟨m,hm⟩ := TreeN.pos_iff_succ f.pos
            refine ⟨(f.num,m),congrArg TreeQ.ofF (Frac.ext rfl hm.symm)⟩)

def hits {A : Type} (test : A → Bool) : List A → Option A
    | [] => none
    | x::xs => if test x then some x else hits test xs

theorem hits_ok {A : Type} {test : A → Bool} {xs : List A} {x : A}
        (h : hits test xs = some x) : test x = true := by
    induction xs with
    | nil => cases h
    | cons y ys ih =>
        rw [hits] at h
        split at h
        · cases h
          assumption
        · exact ih h

theorem hits_some {A : Type} {test : A → Bool} {xs : List A} {x : A}
        (hx : x ∈ xs) (h : test x = true) : (hits test xs).isSome = true := by
    induction hx with
    | head => rw [hits,ite_eq_left h]; rfl
    | tail _ _ ih =>
        rw [hits]
        split
        · rfl
        · exact ih

def Cover.search {A : Type} (a : Cover A) (test : A → Bool) (existsHit : ∃ x, test x = true) :
        { x : A // test x = true } := by
    let pass := fun n => (hits test (a.atN n)).isSome
    have hex : ∃ n, pass n = true := by
        obtain ⟨x,h⟩ := existsHit
        obtain ⟨i,hi⟩ := a.full x
        exact ⟨i,hits_some (hi i (TreeN.le_refl i)) h⟩
    let i := omegaBooleanSearch_first pass hex
    have hi : (hits test (a.atN i)).isSome = true := omegaBooleanSearch_first_true pass hex
    cases e : hits test (a.atN i) with
    | none => rw [e] at hi; cases hi
    | some x => exact ⟨x,hits_ok e⟩

end CNNA.WordPolar.Track
