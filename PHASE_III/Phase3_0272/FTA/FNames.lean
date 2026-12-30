import Phase3_0272.FTA.FNear
import Phase3_0272.FTA.FSearch

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

def value (x : Z) : C := (mkR x.1,mkR x.2)
theorem vNum (z : Point) : value (num z) = embedded z := rfl
theorem vOne : value FTA.one = 𝟙 := by
    change (ofQ (𝟙:Q),ofQ (𝟘:Q)) = ((𝟙:F),(𝟘:F))
    rw [ofQ_one,ofQ_zero]
theorem vAdd (x y : Z) : value (zadd x y) = value x + value y := rfl
theorem vMul (x y : Z) : value (zmul x y) = value x * value y := rfl
theorem vSq (x : Z) : mkR (sq x) = M (value x) * M (value x) := by
    rw [r86D_complexModulus_square]
    rfl
theorem vEval (cs : List Z) (z : Z) :
        value (evalN FTA.one cs z) = horner 𝟙 (cs.map value) (value z) := by
    induction cs with
    | nil => exact vOne
    | cons c cs ih => rw [evalN,vAdd,vMul,ih,List.map_cons,horner]

theorem depthMap {A B : Type} (f : A → B) (xs : List A) : Word.depth (xs.map f) = Word.depth xs := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg TreeN.succ ih

theorem named (x : C) : ∃ v, value v = x := by
    obtain ⟨a,b⟩ := x
    induction a using TreeR.ind_mkR with
    | _ y =>
        induction b using TreeR.ind_mkR with
        | _ z => exact ⟨(y,z),rfl⟩

theorem namedList (xs : List C) : ∃ cs : List Z, cs.map value = xs := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
        obtain ⟨ys,hy⟩ := ih
        obtain ⟨y,h⟩ := named x
        exact ⟨y::ys,by rw [List.map_cons,h,hy]⟩

theorem eventually {f : TreeN → C} {x : C} (h : Approaches f x) {b : F} (hb : M x < b) :
        ∃ N, ∀ n, TreeN.PathLE N n → M (f n) < b := by
    have H : ConvergesTo (fun n => M (f n)*M (f n)) (M x*M x) := by
        have eq : (fun n => M (f n)*M (f n)) = fun n => r173RotationNorm (f n) :=
            funext fun n => r86D_complexModulus_square (f n)
        rw [eq,r86D_complexModulus_square]
        exact TreeR.converges_add (TreeR.converges_mul h.1 h.1) (TreeR.converges_mul h.2 h.2)
    obtain ⟨k,hk⟩ := gap (sqstrict (nz _) hb)
    obtain ⟨N,hN⟩ := H k
    exact ⟨N,fun n hn => sqreflect (nz _) (TreeR.lt_of_le_of_lt (hN n hn).1 hk)
        (TreeR.le_trans (nz _) (weak hb))⟩

theorem rationalHit (cs : List C) (r u : C) (a b : F)
        (hr : M (r + -u) < a) (hu : M (horner 𝟙 cs u) < b) :
        ∃ v : Point, M (r + -embedded v) < a ∧ M (horner 𝟙 cs (embedded v)) < b := by
    obtain ⟨z,hz⟩ := named u
    let f := fun n => (z.1.seq n,z.2.seq n)
    have h : Approaches (fun n => embedded (f n)) u := by
        rw [← hz]
        exact ⟨TreeR.ofQ_seq_converges z.1,TreeR.ofQ_seq_converges z.2⟩
    have g : Approaches (fun n => -embedded (f n)) (-u) :=
        ⟨TreeR.converges_neg h.1,TreeR.converges_neg h.2⟩
    obtain ⟨i,hi⟩ := eventually ((constant r).add g) hr
    obtain ⟨j,hj⟩ := eventually (h.eval 𝟙 cs) hu
    exact ⟨f (TreeN.maxN i j),hi _ (TreeN.le_maxN_left i j),hj _ (TreeN.le_maxN_right i j)⟩

def good (cs : List Z) (k : TreeN) (v : Point) :=
    M (horner 𝟙 (cs.map value) (embedded v)) < δ k

theorem absErr (x : Name) (k : TreeN) : absR (ofQ (approxAt x k) + -mkR x) ≤ δ k := by
    have H := approxAt_close x k
    have aux (a b : F) (h : a ≤ b + δ k) : -δ k ≤ b + -a := by
        apply back (c:=a+δ k)
        rw [add_left_comm (-δ k),neg_add_cancel,add_zero,← add_assoc,add_assoc b,
            neg_add_cancel,add_zero]
        exact h
    apply TreeR.le_of_not_lt
    intro bad
    rcases signs (dp k) bad with a|a
    · exact TreeR.not_lt_of_le (aux _ _ H.1) a
    · rw [neg_sub'] at a
      exact TreeR.not_lt_of_le (aux _ _ H.2) a

def roundZero (k : TreeN) (x : Name) : Bool := decide (abs (approxAt x k) ≤ 𝟘)

theorem roundBound (k : TreeN) (x : Name) (h : roundZero k x = true) : absR (mkR x) ≤ δ k := by
    have eq := eq_zero_of_abs_eq_zero (TOField.le_antisymm (of_decide_eq_true h) (abs_nonneg _))
    have hh := absErr x k
    rw [eq,ofQ_zero,zero_add,absR_neg] at hh
    exact hh

def cheap (cs : List Z) (k : TreeN) (v : Point) : Bool :=
    let x := evalN FTA.one cs (num v)
    roundZero (s (s k)) x.1 && roundZero (s (s k)) x.2

theorem cheap_ok (cs : List Z) (k : TreeN) (v : Point) (h : cheap cs k v = true) :
        good cs k v := by
    let x := evalN FTA.one cs (num v)
    have hh := Bool.and_eq_true_iff.mp h
    have a := roundBound (s (s k)) x.1 hh.1
    have b := roundBound (s (s k)) x.2 hh.2
    have H := TreeR.le_trans (norm_box (value x)) (aa a b)
    unfold x at H
    rw [twice,vEval,vNum] at H
    exact TreeR.lt_of_le_of_lt H (decr _)

def exhaustive (cs : List Z) (k : TreeN) (check : Point → Bool)
        (h : ∃ v, check v = true ∧ good cs k v) :
        { v : Point // check v = true ∧ good cs k v } := by
    let score := fun v => sq (evalN FTA.one cs (num v))
    have valid (v : Point) : mkR (score v) < ofQ (eps k*eps k) ↔ good cs k v := by
        unfold score good
        rw [vSq,vEval,vNum,ofQ_mul]
        exact ⟨fun H => sqreflect (nz _) H (weak (dp k)),sqstrict (nz _)⟩
    let hit := locate check score (eps k*eps k) (by
        obtain ⟨v,hv,hh⟩ := h
        exact ⟨v,hv,(valid v).mpr hh⟩)
    exact ⟨hit.val,hit.property.1,(valid _).mp hit.property.2⟩

def pick (cs : List Z) (k : TreeN) (check : Point → Bool)
        (h : ∃ v, check v = true ∧ good cs k v) :
        { v : Point // check v = true ∧ good cs k v } := by
    let start : List Point := [(𝟘,𝟘),(𝟙,𝟘),(-𝟙,𝟘),(𝟘,𝟙),(𝟘,-𝟙)]
    let pass := fun v => check v && cheap cs k v
    cases hm : hits pass start with
    | none => exact exhaustive cs k check h
    | some v =>
        have hh := hits_ok hm
        unfold pass at hh
        have hv := Bool.and_eq_true_iff.mp hh
        exact ⟨v,hv.1,cheap_ok _ _ _ hv.2⟩

end CNNA.WordPolar.Track.FTA
