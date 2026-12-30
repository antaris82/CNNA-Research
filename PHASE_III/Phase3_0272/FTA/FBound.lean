import Phase3_0272.FTA.FLeading

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

def Bdd (b : F) (xs : List C) := ∀ x, x ∈ xs → M x ≤ b

def weight : List C → F
    | [] => 𝟘
    | x::xs => M x + weight xs

theorem wn (xs : List C) : 𝟘 ≤ weight xs := by
    induction xs with
    | nil => exact refl _
    | cons x _ ih => exact sums (nz x) ih

theorem weightBound (xs : List C) : Bdd (weight xs) xs := by
    induction xs with
    | nil => intro _ h;cases h
    | cons x xs ih =>
        intro y h
        cases h with
        | head => exact plus (wn _)
        | tail _ hy => exact TreeR.le_trans (ih _ hy) (plus' (nz x))

theorem Bdd.mono {a b : F} {xs : List C} (h : Bdd a xs) (hab : a ≤ b) : Bdd b xs :=
    fun x hx => TreeR.le_trans (h x hx) hab

theorem Bdd.rest {b : F} {x : C} {xs : List C} (h : Bdd b (x::xs)) : Bdd b xs :=
    fun y hy => h y (List.Mem.tail _ hy)

def cap (b : F) : TreeN → F
    | [] => 𝟙
    | _::n => cap b n * b + b

variable {b : F}

theorem cap1 (h : 𝟙 ≤ b) (n : TreeN) : 𝟙 ≤ cap b n := by
    have hb := TreeR.le_trans (weak z1) h
    induction n with
    | nil => exact refl _
    | cons _ n ih => exact TreeR.le_trans h (plus' (prod (TreeR.le_trans (weak z1) ih) hb))

theorem capStep (h : 𝟙 ≤ b) (n : TreeN) : cap b n ≤ cap b (s n) := by
    have hc := TreeR.le_trans (weak z1) (cap1 h n)
    have hl := ml hc h
    rw [mul_one] at hl
    exact TreeR.le_trans hl (plus (TreeR.le_trans (weak z1) h))

theorem capEval (_hb : 𝟙 ≤ b) (xs : List C) (h : Bdd b xs) (z : C) (hz : M z ≤ b) :
        M (horner 𝟙 xs z) ≤ cap b (Word.depth xs) := by
    induction xs with
    | nil => exact (show M (𝟙:C) ≤ 𝟙 by rw [oneM]; exact refl _)
    | cons x xs ih =>
        refine TreeR.le_trans (triangle (horner 𝟙 xs z*z) x) ?_
        rw [times]
        exact aa (mm (nz _) (nz _) (ih h.rest) hz) (h _ (List.Mem.head _))

theorem capDiv (hb : 𝟙 ≤ b) (xs : List C) (h : Bdd b xs) (z : C) (hz : M z ≤ b) :
        Bdd (cap b (Word.depth xs)) (divided 𝟙 z xs) := by
    induction xs with
    | nil => intro _ hx;cases hx
    | cons x xs ih =>
        intro y hy
        cases hy with
        | head => exact capEval hb _ h z hz
        | tail _ ht => exact TreeR.le_trans (ih h.rest _ ht) (capStep hb _)

def top (b : F) (n : TreeN) := b + cap b n + 𝟙

theorem top_ge (hb : 𝟙 ≤ b) (n : TreeN) : b + 𝟙 ≤ top b n ∧ cap b n ≤ top b n := by
    have ha := TreeR.le_trans (weak z1) (cap1 hb n)
    have h := TreeR.le_trans (weak z1) hb
    exact ⟨ar _ (plus ha),TreeR.le_trans (plus' h) (plus (weak z1))⟩

theorem descentAux (n k : TreeN) (b e : F) (hb : 𝟙 ≤ b) (he : 𝟘 < e) :
        ∃ d : F, 𝟘 < d ∧ ∀ (cs : List C), Word.depth cs = n → Bdd b cs →
        ∀ r p : C, M r ≤ b → M p ≤ b → e ≤ M p →
        ∃ w : C, M w ≤ 𝟙 ∧ M (p+pw w (s k)*horner 𝟙 cs (r+w)) + d ≤ M p := by
    induction n generalizing b k with
    | nil =>
        obtain ⟨d,hd,h⟩ := leading k b e 𝟙 𝟘 (TreeR.le_trans (weak z1) hb) he z1 (refl _)
        refine ⟨d,hd,?_⟩
        intro cs hn _ r p _ hp h0
        cases cs with
        | cons => cases hn
        | nil =>
            obtain ⟨w,hw,hg⟩ := h p 𝟙 h0 hp (by rw [oneM]; exact refl _) (by rw [oneM];exact hb)
            have H := hg 𝟘 (by rw [zeroM];exact refl _)
            rw [mul_zero,zero_add] at H
            exact ⟨w,hw,H⟩
    | cons j n ih =>
        cases j
        let B := top b n
        have hB := top_ge hb n
        have gb : b ≤ B := TreeR.le_trans (plus (weak z1)) hB.1
        have b1 := TreeR.le_trans hb gb
        obtain ⟨d,hd,step⟩ := ih (s k) B b1
        obtain ⟨a',ha',ha2⟩ := smaller hd
        obtain ⟨a,ha,ha3⟩ := smaller ha'
        let A := top b (s n)
        have hA := top_ge hb (s n)
        have ga : b ≤ A := TreeR.le_trans (plus (weak z1)) hA.1
        have a0 := TreeR.le_trans (weak z1) (TreeR.le_trans hb ga)
        obtain ⟨q,hq,lead⟩ := leading k A e a (cap B n) a0 he ha
            (TreeR.le_trans (weak z1) (cap1 b1 n))
        obtain ⟨t,ht,ta,tq⟩ := common ha hq
        refine ⟨t,ht,?_⟩
        intro cs hn hc r p hr hp ep
        cases cs with
        | nil => cases hn
        | cons x xs =>
            have en : Word.depth xs = n := (List.cons.inj hn).2
            let ys := divided (𝟙:C) r xs
            let z := horner (𝟙:C) (x::xs) r
            have ed : Word.depth ys = n := (divided_depth _ _ _).trans en
            have bd : Bdd B ys := (capDiv hb xs hc.rest r hr).mono (by rw [en]; exact hB.2)
            have az : M z ≤ A := TreeR.le_trans (capEval hb _ hc r hr) (by rw [hn]; exact hA.2)
            have formula (w : C) : horner 𝟙 (x::xs) (r+w) = w*horner 𝟙 ys (r+w)+z := by
                rw [divide_step 𝟙 (r+w) r,add_right_comm r w,add_neg_cancel,zero_add]
            rcases lt_cotrans (M z) (pl (a:=a) ha) with large|little
            · obtain ⟨w,hw,h⟩ := lead p z ep (TreeR.le_trans hp ga) (weak large) az
              have br := TreeR.le_trans (triangle r w) (TreeR.le_trans (aa hr hw) hB.1)
              have bm := capEval b1 _ bd (r+w) br
              rw [ed] at bm
              exact ⟨w,hw,by rw [formula]; exact TreeR.le_trans (al _ (weak tq)) (h _ bm)⟩
            · obtain ⟨w,hw,h⟩ := step ys ed bd r p (TreeR.le_trans hr gb) (TreeR.le_trans hp gb) ep
              refine ⟨w,hw,?_⟩
              have hm : M (pw w (s k)*z) ≤ M z := by
                  rw [times,powerMag]
                  exact TreeR.le_trans (mr (nz z) (powle (nz w) hw _)) (by rw [one_mul]; exact refl _)
              rw [formula,left_distrib,← mul_assoc, mul_comm (pw w (s k)) w,← add_assoc]
              refine TreeR.le_trans (ar _ (TreeR.le_trans (triangle _ _) (al _ hm))) ?_
              rw [add_assoc]
              exact TreeR.le_trans (al _ (TreeR.le_trans (aa (weak (TreeR.lt_trans little ha3)) (weak (TreeR.lt_trans ta (TreeR.lt_trans (pl ha) ha3)))) (weak ha2))) h
end CNNA.WordPolar.Track.FTA
