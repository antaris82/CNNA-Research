module

public import LocalStar.NumberPrerequisites
public import LocalStar.UnaryFractionImage

@[expose] public section

namespace Run2.B01

open Word ListOps TreeZ CSR TriplePath
open LocalStar

variable {α : Type}

def letterFromDistinct (u v : Word α) (hne : u ≠ v) : α := by
  cases u with
  | nil =>
    cases v with
    | nil => exact False.elim (hne rfl)
    | cons a _ => exact a
  | cons a _ => exact a

def pad (a : α) (n : TreeN) (u : Word α) : Word α :=
  appL (rep a n) u

theorem pad_sum (a : α) (n : TreeN) (u : Word α) :
    pathSum (pad a n u) = n + pathSum u := by
  unfold pad
  rw [PathInfo.pathSum_appL, pathSum_rep]

theorem pad_ne (a : α) {u v : Word α} (hne : u ≠ v)
    (hlen : pathSum u = pathSum v) (m n : TreeN) : pad a m u ≠ pad a n v := by
  intro he
  have he' := congrArg (fun w : Word α => pathSum w) he
  simp only [pad_sum, hlen] at he'
  have hmn : m = n := TreeN.add_right_cancel he'
  cases hmn
  exact hne (WordAlg.appL_left_cancel (u := rep a m) he)

theorem swapLast (p d k : TreeN) : p + d + k = p + k + d := by
  rw [TreeN.add_assoc p d k, TreeN.add_assoc p k d, TreeN.add_comm d k]

/-- Two distinct words at one depth give exact raw witnesses with any prescribed denominator. -/
def representFromWords (u v : Word α) (hne : u ≠ v) (hlen : pathSum u = pathSum v)
    (f : Frac) : {t : TriplePath α // toFrac t = f} := by
  let a := letterFromDistinct u v hne
  let p1 := pad a (f.num.pos + f.den) u
  let p2 := pad a (f.num.neg + f.den) v
  let p3 := pad a f.num.neg v
  have gap : pathSum p3 + f.den = pathSum p2 := by
    change pathSum (pad a f.num.neg v) + f.den = pathSum (pad a (f.num.neg + f.den) v)
    simp only [pad_sum]
    exact swapLast f.num.neg (pathSum v) f.den
  have gt : TreeN.PathLT (pathSum p3) (pathSum p2) := by
    rw [← gap]
    exact TreeN.lt_add_of_pos f.pos
  let t : TriplePath α :=
    ⟨p1, p2, p3, pad_ne a hne hlen _ _, pad_ne a hne hlen _ _,
      fun e => TreeN.ne_of_lt gt (congrArg (fun w : Word α => pathSum w) e).symm, gt⟩
  refine ⟨t, Frac.ext ?_ ?_⟩
  · change mkZ (pathSum (pad a (f.num.pos + f.den) u))
        (pathSum (pad a (f.num.neg + f.den) v)) = f.num
    simp only [pad_sum, hlen, TreeN.add_assoc]
    have shifted : mkZ f.num.pos f.num.neg =
        mkZ (f.num.pos + (f.den + pathSum v)) (f.num.neg + (f.den + pathSum v)) :=
      TreeZ.mkZ_sound (NumRep.pairRel_shift (f.num.pos, f.num.neg) (f.den + pathSum v))
    exact shifted.symm.trans (TreeZ.mkZ_self f.num)
  · exact (denom_unique t gap).symm

/-- A supplied representative of rational zero gives a Type-valued uniform construction. -/
def representFromZero (t : TriplePath α) (hz : Frac.Eqv (toFrac t) Frac.zero)
    (f : Frac) : {v : TriplePath α // toFrac v = f} :=
  representFromWords t.p1 t.p2 t.ne12
    (TreeZ.mkZ_eq_zero (Frac.num_eq_zero_of_eqv_zero hz)) f

/-- An existential zero witness gives existence of the entire exact section inside Prop. -/
theorem exactSection_iff_zero :
    (∃ s : Frac → TriplePath α, ∀ f, toFrac (s f) = f) ↔
      ∃ t : TriplePath α, Frac.Eqv (toFrac t) Frac.zero := by
  constructor
  · intro ⟨s, hs⟩
    refine ⟨s Frac.zero, ?_⟩
    exact Eq.mpr (congrArg (fun f => Frac.Eqv f Frac.zero) (hs Frac.zero))
      (Frac.eqv_refl Frac.zero)
  · intro ⟨t, ht⟩
    exact ⟨fun f => (representFromZero t ht f).val, fun f => (representFromZero t ht f).property⟩

/-- The raw image for an arbitrary alphabet, including the cases of no letters and one letter. -/
theorem rawImage_iff (f : Frac) :
    (∃ t : TriplePath α, toFrac t = f) ↔
      (Nonempty α ∧ f.num ≠ 𝟘 ∧ f.num ≠ -ofN f.den) ∨
        ∃ u v : Word α, u ≠ v ∧ pathSum u = pathSum v := by
  constructor
  · rintro ⟨t, rfl⟩
    match TreeZ.decEq (numer t) 𝟘 with
    | isTrue hz => exact Or.inr ⟨t.p1, t.p2, t.ne12, TreeZ.mkZ_eq_zero hz⟩
    | isFalse hz =>
      match TreeZ.decEq (numer t) (-ofN (denom t)) with
      | isTrue hm =>
        have he := NumRep.r202Numer_add_denom t
        rw [hm, CRing.neg_add_cancel] at he
        exact Or.inr ⟨t.p1, t.p3, t.ne13, TreeZ.mkZ_eq_zero he.symm⟩
      | isFalse hm => exact Or.inl ⟨⟨letterFromDistinct t.p1 t.p2 t.ne12⟩, hz, hm⟩
  · intro h
    rcases h with ⟨⟨a⟩, hz, hm⟩ | ⟨u, v, hne, hlen⟩
    · obtain ⟨t, ht⟩ := (NumRep.r202Unary_fraction_image f).mpr ⟨hz, hm⟩
      let embed : UnitChild → α := fun _ => a
      have hi : Function.Injective embed := by
        intro x y _
        exact UnitChild.eq x y
      exact ⟨NumPre.mapA embed hi t, (NumPre.toFrac_mapA embed hi t).trans ht⟩
    · exact ⟨(representFromWords u v hne hlen f).val, (representFromWords u v hne hlen f).property⟩

end Run2.B01

#print axioms Run2.B01.representFromWords
#print axioms Run2.B01.representFromZero
#print axioms Run2.B01.exactSection_iff_zero
#print axioms Run2.B01.rawImage_iff

end
