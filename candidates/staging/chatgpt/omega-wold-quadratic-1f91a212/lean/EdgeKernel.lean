import WordSign

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => OmegaOrientedEdge o
local notation "r" => ffHistoryRawEntry

def amplitude (w : TreeN → R) (e : E) : TreeN → R
    | [] => 𝟙
    | _::n => amplitude w e n * w (ancestor e n).2

def defect (w : TreeN → R) (f e : E) : R :=
    (if f = e then 𝟙 else 𝟘) + -(if previous f = previous e then w f.2 * w e.2 else 𝟘)

def block (w : TreeN → R) (f e : E) (m n : TreeN) : R :=
    (amplitude w f m * amplitude w e n) * defect w (ancestor f m) (ancestor e n)

def entry (w : TreeN → R) (f e : E) (m n : TreeN) : R :=
    ofQ (r m n) * block w f e m n

def sumBelow (f : TreeN → R) : TreeN → R
    | [] => 𝟘
    | _::n => sumBelow f n + f n

def rectangle (w : TreeN → R) (f e : E) (M N : TreeN) : R :=
    sumBelow (fun n => sumBelow (fun m => entry w f e m n) M) N

theorem amp_square (w : TreeN → R) (e : E) (n : TreeN) :
        amplitude w e n * amplitude w e n = tailMass w e n := by
    induction n with
    | nil => exact one_mul 𝟙
    | cons i n ih =>
        rw [amplitude,tailMass,mul_mul_mul_comm,ih]

theorem amp_child (w : TreeN → R) (e : E) (j n : TreeN) :
        amplitude w (next e j) (s n) = w j * amplitude w e n := by
    induction n with
    | nil => exact mul_comm 𝟙 (w j)
    | cons i n ih =>
        cases i
        change amplitude w (next e j) (s n) * w (ancestor (next e j) (s n)).2 =
            w j * (amplitude w e n * w (ancestor e n).2)
        rw [ih,(mass_child w e j n).1,mul_assoc]

theorem ancestor_height (e : E) (n : TreeN) :
        omegaHeight o (ancestor e n).1 + TreeZ.ofN n = omegaHeight o e.1 := by
    induction n with
    | nil =>
        change omegaHeight o e.1 + TreeZ.ofN o = omegaHeight o e.1
        rw [TreeZ.ofN_zero,add_zero]
    | cons i n ih =>
        cases i
        change omegaHeight o (previous (ancestor e n)).1 + TreeZ.ofN (s n) = omegaHeight o e.1
        have h (f : E) : omegaHeight o (previous f).1 + TreeZ.oneZ = omegaHeight o f.1 := by
            rw [← omegaHeight_step o (previous f).1 (previous f).2]
            exact congrArg (fun e' : E => omegaHeight o e'.1) (recover_edge f)
        rw [← TreeN.one_add,TreeZ.ofN_add,← TreeZ.add_assoc']
        exact (congrArg (fun x => x + TreeZ.ofN n) (h (ancestor e n))).trans ih

theorem defect_support (w : TreeN → R) (f e : E)
        (h : omegaHeight o f.1 ≠ omegaHeight o e.1) : defect w f e = 𝟘 := by
    have h₀ : f ≠ e := fun a => h (congrArg (fun x : E => omegaHeight o x.1) a)
    have h₁ : previous f ≠ previous e := by
        intro he
        apply h
        have h' := congrArg (fun x : E => omegaStep o x.1 x.2) he
        change omegaStep o (omegaParent o f.1) (omegaIncoming o f.1) =
            omegaStep o (omegaParent o e.1) (omegaIncoming o e.1) at h'
        rw [omegaStep_parent,omegaStep_parent] at h'
        rw [h']
    rw [defect,ite_eq_right h₀,ite_eq_right h₁,neg_zero,add_zero]

theorem block_child (w : TreeN → R) (e : E) (j n : TreeN) :
        block w (next e j) e (s n) n = w j * gap w e n := by
    rw [block,amp_child,(mass_child w e j n).1,mul_assoc (w j) (amplitude w e n) (amplitude w e n),amp_square,mul_assoc]
    unfold defect
    simp only [ite_true]
    change w j * (tailMass w e n * (𝟙 + -(w (ancestor e n).2 * w (ancestor e n).2))) =
        w j * (tailMass w e n + -(tailMass w e n * (w (ancestor e n).2 * w (ancestor e n).2)))
    rw [left_distrib,mul_one,mul_neg]

theorem block_vanish (w : TreeN → R) (e : E) (j m n : TreeN) (hne : m ≠ s n) :
        block w (next e j) e m n = 𝟘 := by
    have h : omegaHeight o (ancestor (next e j) m).1 ≠ omegaHeight o (ancestor e n).1 := by
        intro he
        have hm := ancestor_height (next e j) m
        rw [he] at hm
        exact hne (height_selection e j m n _ hm (ancestor_height e n))
    rw [block,defect_support _ _ _ h,mul_zero]

theorem single_sum (f : TreeN → R) (k M : TreeN)
        (hz : ∀ i, i ≠ k → f i = 𝟘) (hk : TreeN.PathLT k M) : sumBelow f M = f k := by
    have hzero (N : TreeN) (hN : TreeN.PathLE N k) : sumBelow f N = 𝟘 := by
        induction N with
        | nil => rfl
        | cons i n ih =>
            cases i
            have hh := TreeN.lt_of_succ_le hN
            rw [sumBelow,ih (TreeN.le_of_lt hh),hz n (fun he => TreeN.not_lt_of_le
                (he ▸ TreeN.le_refl k) hh),add_zero]
    induction M with
    | nil => exact False.elim (TreeN.not_lt_of_le (TreeN.zero_le k) hk)
    | cons i m ih =>
        cases i
        rw [sumBelow]
        rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hk) with he|hl
        · rw [← he,hzero k (TreeN.le_refl k),zero_add]
        · rw [ih hl,hz m (fun he => TreeN.not_lt_of_le (he ▸ TreeN.le_refl k) hl),add_zero]

theorem child_rectangle (w : TreeN → R) (e : E) (j M N : TreeN) (h : TreeN.PathLT N M) :
        rectangle w (next e j) e M N = w j * edgePrefix w e N := by
    unfold rectangle
    induction N with
    | nil => exact (mul_zero _).symm
    | cons i n ih =>
        cases i
        have hs : sumBelow (fun m => entry w (next e j) e m n) M =
                entry w (next e j) e (s n) n := by
            apply single_sum _ _ _ _ h
            intro m hm
            rw [entry,block_vanish _ _ _ _ _ hm,mul_zero]
        rw [sumBelow,ih (TreeN.lt_of_le_of_lt (TreeN.le_of_lt (TreeN.lt_succ_self n)) h),hs,
            entry,block_child,edgePrefix,left_distrib,mul_left_comm (ofQ (r (s n) n))]

end CNNA.WordPolar
