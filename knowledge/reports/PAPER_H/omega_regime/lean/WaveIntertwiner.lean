import Phase3_0092.WaveCore
import Phase3_0137.TwoNonSquare

open CSR CRing TField TOField
namespace LocalStar.Rootless.WaveIntertwiner
open PolyId

abbrev Plane := QStar × QStar

def plus (u v : Plane) : Plane := (u.1 + v.1, u.2 + v.2)

def scale (a : QStar) (u : Plane) : Plane := (a*u.1, a*u.2)

def step (k r : QStar) (u : Plane) : Plane := cnnaWaveMode k r u.1 u.2

structure Link (k r l s : QStar) (T : Plane → Plane) : Prop where
    add : ∀ u v, T (plus u v) = plus (T u) (T v)
    mul : ∀ a u, T (scale a u) = scale a (T u)
    intertwines : ∀ u, T (step k r u) = step l s (T u)
    nonzero : ∃ u, T u ≠ (𝟘,𝟘)

private def A : PE := PE.var TreeN.zero
private def B : PE := PE.var TreeN.one
private def R : PE := PE.var TreeN.two
private def X : PE := PE.var (TreeN.succ TreeN.two)
private def P : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def Y : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
private def V : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
private def XX : PE := A*X+B*P
private def PP : PE := A*P+ -(R*B*X)
private def F : PE := A*A + R*(B*B)

private theorem certX : polyCheck (A*XX+B*PP+F*X) ((A+A)*XX) = true := by decide +kernel
private theorem certP : polyCheck (A*PP+ -(R*B*XX)+F*P) ((A+A)*PP) = true := by decide +kernel
private theorem certGram :
    polyCheck (PP*(A*V+ -(R*B*Y)) + R*(XX*(A*Y+B*V))) (F*(P*V+R*(X*Y))) = true := by
    decide +kernel

theorem gram_preserved (k r : QStar) (h : 𝟙+k*k*r ≠ 𝟘) (u v : Plane) :
    (step k r u).2*(step k r v).2 + r*((step k r u).1*(step k r v).1) =
    u.2*v.2 + r*(u.1*v.1) := by
    have hg : (step k r u).2*(step k r v).2 + r*((step k r u).1*(step k r v).1) =
        (cnnaWaveA k r*cnnaWaveA k r+r*(cnnaWaveB k r*cnnaWaveB k r))*(u.2*v.2+r*(u.1*v.1)) :=
        polyCheck_sound (lookup [cnnaWaveA k r,cnnaWaveB k r,r,u.1,u.2,v.1,v.2]) certGram
    rw [cnnaWaveCayley_unit k r h,one_mul] at hg
    exact hg

theorem recurrence (k r : QStar) (h : 𝟙+k*k*r ≠ 𝟘) (u : Plane) :
    plus (step k r (step k r u)) u = scale (cnnaWaveA k r + cnnaWaveA k r) (step k r u) := by
    let a := cnnaWaveA k r
    let b := cnnaWaveB k r
    let z := step k r u
    have hx : a*z.1+b*z.2+(a*a+r*(b*b))*u.1 = (a+a)*z.1 :=
        polyCheck_sound (lookup [a,b,r,u.1,u.2]) certX
    have hp : a*z.2+ -(r*b*z.1)+(a*a+r*(b*b))*u.2 = (a+a)*z.2 :=
        polyCheck_sound (lookup [a,b,r,u.1,u.2]) certP
    have hu : a*a+r*(b*b) = 𝟙 := cnnaWaveCayley_unit k r h
    rw [hu,one_mul] at hx hp
    exact Prod.ext hx hp

private theorem step_nonzero (k r : QStar) (h : 𝟙+k*k*r ≠ 𝟘) (u : Plane) (hu : u ≠ (𝟘,𝟘)) :
    step k r u ≠ (𝟘,𝟘) := by
    intro hz
    have e := recurrence k r h u
    rw [hz] at e
    simp only [step,cnnaWaveMode,plus,scale,mul_zero,neg_zero,zero_add] at e
    exact hu e

private theorem scale_inj (a b : QStar) (u : Plane) (hu : u ≠ (𝟘,𝟘)) (he : scale a u = scale b u) :
    a = b := by
    cases decEqK u.1 𝟘 with
    | isFalse h =>
        apply TField.mul_left_cancel' h
        rw [mul_comm u.1 a, mul_comm u.1 b]
        exact congrArg Prod.fst he
    | isTrue h =>
        have hn : u.2 ≠ 𝟘 := fun hp => hu (Prod.ext h hp)
        apply TField.mul_left_cancel' hn
        rw [mul_comm u.2 a, mul_comm u.2 b]
        exact congrArg Prod.snd he

private theorem denominator (k r : QStar) (h : 𝟙+k*k*r ≠ 𝟘) :
    (cnnaWaveA k r+𝟙)*(𝟙+k*k*r) = 𝟙+𝟙 := by
    unfold cnnaWaveA
    rw [right_distrib,mul_assoc,TField.inv_mul_cancel' h,mul_one,one_mul,
        add_add_add_comm,neg_add_cancel,add_zero]

theorem necessary (k r l s : QStar) (hk : 𝟙+k*k*r ≠ 𝟘) (hl : 𝟙+l*l*s ≠ 𝟘)
    (T : Plane → Plane) (h : Link k r l s T) : k*k*r = l*l*s := by
    obtain ⟨u,hu⟩ := h.nonzero
    have he := congrArg T (recurrence k r hk u)
    rw [h.add,h.mul,h.intertwines,h.intertwines,recurrence l s hl] at he
    have ha := scale_inj _ _ _ (step_nonzero l s hl (T u) hu) he
    rw [← two_mul' (cnnaWaveA l s),← two_mul' (cnnaWaveA k r)] at ha
    have hc := TField.mul_left_cancel' two_ne_zero' ha
    have hd := denominator l s hl
    have hf := denominator k r hk
    rw [hc] at hd
    have hn : cnnaWaveA k r+𝟙 ≠ 𝟘 := by
        intro hz
        rw [hz,zero_mul] at hf
        exact two_ne_zero' hf.symm
    exact add_left_cancel (TField.mul_left_cancel' hn (hf.trans hd.symm))

def diagonal (k l : QStar) (u : Plane) : Plane := (l*u.1,k*u.2)

theorem sufficient (k r l s : QStar) (hn : k ≠ 𝟘 ∨ l ≠ 𝟘) (he : k*k*r = l*l*s) :
    Link k r l s (diagonal k l) := by
    constructor
    · intro u v
      unfold diagonal plus
      dsimp only
      rw [left_distrib,left_distrib]
    · intro a u
      unfold diagonal scale
      dsimp only
      rw [mul_left_comm l a,mul_left_comm k a]
    · intro u
      have hb : l*cnnaWaveB k r = cnnaWaveB l s*k := by
          unfold cnnaWaveB
          rw [he,← mul_assoc l (k+k),mul_right_comm (l+l),left_distrib l k k,right_distrib l l k]
      have hscale (a b d : QStar) :
          a*(b*((a+a)*d)) = (a*a*b + a*a*b)*d := by
          rw [mul_left_comm a b,← mul_assoc a (a+a),left_distrib a a a,← mul_assoc b,
              left_distrib b,mul_comm b (a*a)]
      have hp : k*(r*cnnaWaveB k r) = s*cnnaWaveB l s*l := by
          unfold cnnaWaveB
          rw [mul_comm _ l,hscale,hscale,he]
      have ha : cnnaWaveA k r = cnnaWaveA l s := by unfold cnnaWaveA; rw [he]
      apply Prod.ext
      · change l*(cnnaWaveA k r*u.1+cnnaWaveB k r*u.2) =
            cnnaWaveA l s*(l*u.1)+cnnaWaveB l s*(k*u.2)
        rw [ha,left_distrib,mul_left_comm l,← mul_assoc l (cnnaWaveB k r),hb,mul_assoc]
      · change k*(cnnaWaveA k r*u.2+ -(r*cnnaWaveB k r*u.1)) =
            cnnaWaveA l s*(k*u.2)+ -(s*cnnaWaveB l s*(l*u.1))
        rw [ha,left_distrib,mul_left_comm k,mul_neg,← mul_assoc k (r*cnnaWaveB k r),hp,mul_assoc]
    · refine ⟨(𝟙,𝟙),?_⟩
      intro hx
      cases hn with
      | inl hk =>
          have hp : k*𝟙 = 𝟘 := congrArg Prod.snd hx
          rw [mul_one] at hp
          exact hk hp
      | inr hl =>
          have hp : l*𝟙 = 𝟘 := congrArg Prod.fst hx
          rw [mul_one] at hp
          exact hl hp

private theorem zero_step (r : QStar) (u : Plane) : step 𝟘 r u = u := by
    simp only [step,cnnaWaveMode,cnnaWaveA,cnnaWaveB,zero_mul,neg_zero,add_zero,
        inv_one,one_mul,mul_zero]

theorem exists_iff (k r l s : QStar) (hk : 𝟙+k*k*r ≠ 𝟘) (hl : 𝟙+l*l*s ≠ 𝟘) :
    (∃ T, Link k r l s T) ↔ k*k*r = l*l*s := by
    constructor
    · rintro ⟨T,ht⟩
      exact necessary k r l s hk hl T ht
    · intro he
      cases decEqK k 𝟘 with
      | isFalse h => exact ⟨_,sufficient k r l s (Or.inl h) he⟩
      | isTrue hz =>
          cases decEqK l 𝟘 with
          | isFalse h => exact ⟨_,sufficient k r l s (Or.inr h) he⟩
          | isTrue hw =>
              rw [hz,hw]
              refine ⟨id,fun _ _ => rfl,fun _ _ => rfl,?_,(𝟙,𝟙),?_⟩
              · intro u
                rw [zero_step,zero_step]
              · intro heq
                exact one_ne_zero' (K := QStar) (congrArg Prod.fst heq)

theorem synchronous (k r s : QStar) (hk : k ≠ 𝟘) (hr : 𝟙+k*k*r ≠ 𝟘) (hs : 𝟙+k*k*s ≠ 𝟘)
    (T : Plane → Plane) (h : Link k r k s T) : r = s :=
    TField.mul_left_cancel' (TField.mul_ne_zero' hk hk) (necessary k r k s hr hs T h)

theorem binary_obstruction (k l : QStar) (hn : k ≠ 𝟘 ∨ l ≠ 𝟘) :
    ¬ ∃ T, Link k 𝟙 l (𝟙+𝟙) T := by
    have hk : 𝟙+k*k*𝟙 ≠ 𝟘 := by
        rw [mul_one]
        exact ne_zero_of_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_self_nonneg k)))
    have hl : 𝟙+l*l*(𝟙+𝟙) ≠ 𝟘 := by
        rw [left_distrib,mul_one]
        exact ne_zero_of_pos (lt_of_lt_of_le zero_lt_one
            (le_add_of_nonneg_right (le_trans (mul_self_nonneg l) (le_add_of_nonneg_right (mul_self_nonneg l)))))
    intro h
    have he := (exists_iff k 𝟙 l (𝟙+𝟙) hk hl).mp h
    rw [mul_one] at he
    have hl0 : l ≠ 𝟘 := by
        intro hz
        cases hn with
        | inr ha => exact ha hz
        | inl ha =>
            rw [hz,zero_mul,zero_mul] at he
            exact TField.mul_ne_zero' ha ha he
    apply LocalStar.FiveSq.p3ep_two_not_square (inv l*k)
    apply TField.mul_left_cancel' (TField.mul_ne_zero' hl0 hl0)
    have hc : l*(inv l*k) = k := by rw [← mul_assoc,TField.mul_inv_cancel' hl0,one_mul]
    rw [mul_assoc l l,mul_left_comm l (inv l*k),hc,← mul_assoc l (inv l*k),hc,he]

end LocalStar.Rootless.WaveIntertwiner

#print axioms LocalStar.Rootless.WaveIntertwiner.gram_preserved
#print axioms LocalStar.Rootless.WaveIntertwiner.recurrence
#print axioms LocalStar.Rootless.WaveIntertwiner.necessary
#print axioms LocalStar.Rootless.WaveIntertwiner.sufficient
#print axioms LocalStar.Rootless.WaveIntertwiner.exists_iff
#print axioms LocalStar.Rootless.WaveIntertwiner.synchronous
#print axioms LocalStar.Rootless.WaveIntertwiner.binary_obstruction
