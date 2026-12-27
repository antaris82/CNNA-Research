import Phase3_0270.IntrinsicCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.LocalGate

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "one" => TreeN.one
local notation "embed" => (TreeR.natR : TreeN → F)

def Band (T r : F) : Prop := 𝟘 ≤ r ∧ r < T

def Spec (T W : F) (m : TreeN) (r : F) : Prop :=
  embed m*T+r = W ∧ Band T r

def Fits (T D : F) (l h : TreeN) : Prop := Band T (D+embed l*T+ -(embed h*T))

private theorem nat_le {a b : TreeN} (h : TreeN.PathLE a b) : embed a ≤ embed b :=
  ofQ_le_ofQ (TOField.natCast_le h)

theorem shifted {T W r : F} {m : TreeN} (ha : Spec T W m r) (l : TreeN) :
    Spec T (W+embed l*T) (m+l) r := by
  refine ⟨?_,ha.2⟩
  rw [TreeR.natR_add,right_distrib,add_right_comm,ha.1]

theorem monotone {T W W' r r' : F} {m m' : TreeN} (hp : 𝟘 < T)
    (ha : Spec T W m r) (hb : Spec T W' m' r') (hw : W ≤ W') : TreeN.PathLE m m' := by
  apply TreeN.le_of_not_lt
  intro hl
  have hv := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp)
    (nat_le (TreeN.succ_le_of_lt hl))
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,mul_comm T,mul_comm T,right_distrib,one_mul] at hv
  have he := TreeR.add_le_add_left (embed m*T) ha.2.1
  rw [add_zero,ha.1] at he
  have hg := TreeR.add_lt_add_right (embed m'*T) hb.2.2
  rw [add_comm r',hb.1,add_comm T] at hg
  exact TreeR.not_lt_of_le (TreeR.le_trans hv (TreeR.le_trans he hw)) hg

theorem unique {T W r r' : F} {m m' : TreeN} (hp : 𝟘 < T)
    (ha : Spec T W m r) (hb : Spec T W m' r') : m = m' ∧ r = r' := by
  have he := TreeN.le_antisymm (monotone hp ha hb (TreeR.le_refl W))
    (monotone hp hb ha (TreeR.le_refl W))
  subst m'
  exact ⟨rfl,add_left_cancel (ha.1.trans hb.1.symm)⟩

theorem increments {T W W' u r r' : F} {m m' : TreeN}
    (hp : 𝟘 < T) (hw : W' = W+u) (hu : 𝟘 ≤ u ∧ u ≤ T)
    (ha : Spec T W m r) (hb : Spec T W' m' r') :
    m' = m ∨ m' = m+one := by
  have hl := TreeR.add_le_add_left W hu.1
  rw [add_zero,← hw] at hl
  have ht := TreeR.add_le_add_left W hu.2
  rw [← hw] at ht
  have hs := shifted ha one
  rw [TreeR.natR_one,one_mul] at hs
  rcases TreeN.eq_or_lt_of_le (monotone hp ha hb hl) with he|hf
  · exact Or.inl he.symm
  · refine Or.inr (TreeN.le_antisymm (monotone hp hb hs ht) ?_)
    rw [TreeN.add_one]
    exact TreeN.succ_le_of_lt hf

theorem local_balance {T W D r : F} {m t l h : TreeN}
    (hp : 𝟘 < T) (ha : Spec T W m r) (hd : W = embed t*T+D)
    (hs : Fits T D l h) :
    m+l = t+h ∧ r = D+embed l*T+ -(embed h*T) := by
  apply unique hp (shifted ha l)
  refine ⟨?_,hs⟩
  rw [TreeR.natR_add,right_distrib,add_assoc (embed t*T),add_left_comm (embed h*T),
    add_neg_cancel,add_zero,← add_assoc,← hd]

private theorem swap (a b c : TreeN) : a+b+c = a+c+b := by
  rw [TreeN.add_assoc,TreeN.add_comm b,← TreeN.add_assoc]

theorem from_offsets {m m' t p l h l' h' : TreeN} (a : m+l = t+h) (b : m'+l' = t+p+h')
    (c : TreeN) : m' = m+c ↔ p+h'+l = h+l'+c := by
  have left : m'+l'+l = t+(p+h'+l) := by rw [b,TreeN.add_assoc t p,TreeN.add_assoc]
  have right : m+c+l'+l = t+(h+l'+c) := by
    rw [swap (m+c) l' l,swap m c l,a,swap (t+h) c l',TreeN.add_assoc t h,TreeN.add_assoc]
  constructor
  · intro he
    rw [he,right] at left
    exact (TreeN.add_left_cancel left).symm
  · intro he
    rw [he,← right] at left
    exact TreeN.add_right_cancel (TreeN.add_right_cancel left)

theorem gate {T W W' u D D' r r' : F} {m m' t p l h l' h' : TreeN}
    (hp : 𝟘 < T) (hw : W' = W+u) (hu : 𝟘 ≤ u ∧ u ≤ T)
    (ha : Spec T W m r) (hb : Spec T W' m' r')
    (hd : W = embed t*T+D) (hd' : W' = embed (t+p)*T+D')
    (hs : Fits T D l h) (hs' : Fits T D' l' h') :
    m+l=t+h ∧ m'+l'=t+p+h' ∧
    (m'=m ↔ p+h'+l=h+l') ∧
    (m'=m+one ↔ p+h'+l=h+l'+one) ∧ (m'=m ∨ m'=m+one) := by
  have a := (local_balance hp ha hd hs).1
  have b := (local_balance hp hb hd' hs').1
  have hh := from_offsets a b o
  rw [TreeN.add_zero,TreeN.add_zero] at hh
  exact ⟨a,b,hh,from_offsets a b one,increments hp hw hu ha hb⟩

end CNNA.LocalGate
