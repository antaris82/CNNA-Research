import Return
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.ReturnCheck
open CNNA.Lab CNNA.Contact CNNA.Return CNNA.Return.Port
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "i" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "Sq" => ffDRPSquareSum
variable (p : N)

def book (j : Port) (k : TreeN) (bs : List R) := ffDRPBank p (g j) k bs
/-- Three circulating amplitudes and the two complete archives. -/
def tri (x y z : R) (as bs : List R) : H p :=
  A p (A p (S p x (v p a)) (A p (S p y (v p b)) (S p z (v p ext)))) (A p (book p a o as) (book p b o bs))

theorem stepZero : Return.step p (Z p) = Z p := by
  have h := Return.scale p 𝟘 (Z p)
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
  exact h

theorem older (j : Port) (h : j ≠ ext) (k : TreeN) (bs : List R) :
    Return.step p (book p j k bs) = book p j (s k) bs := by
  induction bs generalizing k with
  | nil => exact stepZero p
  | cons b bs ih =>
    have e := ih (s k)
    unfold book at e ⊢
    rw [ffDRPBank,ffDRPBank,Return.add,Return.scale,e]
    have f : Return.step p (ffLateralOut p (g j) (s k)) = ffLateralOut p (g j) (s (s k)) := tick p j h k
    rw [f]

theorem front (j : Port) (b : R) (bs : List R) :
    A p (S p b (out p j i)) (book p j i bs) = book p j o (b::bs) := rfl

theorem four (a b c d : H p) : A p (A p a b) (A p c d) = A p (A p a c) (A p b d) := by
  rw [omegaHaarCompletion_add_assoc,← omegaHaarCompletion_add_assoc p b c d,
    omegaHaarCompletion_add_comm p b c,omegaHaarCompletion_add_assoc p c b d,
    ← omegaHaarCompletion_add_assoc]

theorem spread (t : R) (x y : H p) : S p t (A p x y) = A p (S p t x) (S p t y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,left_distrib]
theorem twice (t u : R) (x : H p) : S p t (S p u x) = S p (t*u) x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_scale_right,mul_assoc]

theorem law (x y z : R) (as bs : List R) :
    Return.step p (tri p x y z as bs) =
    tri p (y*coeff) z (x*coeff) (x*coupling::as) (y*coupling::bs) := by
  unfold tri
  rw [← front,← front]
  simp only [Return.add,Return.scale]
  rw [older p a (by decide),older p b (by decide),echo,respond,ingress]
  simp only [spread,twice]
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_add_right]
  simp only [add_assoc,add_comm,add_left_comm]
  rfl

theorem reads (x y z : R) (as bs : List R) :
    E p (P p (ffDRPFuelVisible (g a)) (tri p x y z as bs)) = Sq as ∧
    E p (P p (ffDRPFuelVisible (g b)) (tri p x y z as bs)) = Sq bs := by
  have sv (l j : Port) (h : l ≠ ext) (t : R) :
      P p (ffDRPFuelVisible (g l)) (S p t (v p j)) = Z p := by
    have e : P p (ffDRPFuelVisible (g l)) (v p j) = Z p := by
      by_cases k : j = l
      · subst k
        exact ff_record_foreign_transverse_dark p _ _ (ready j)
      · rw [← omegaHaarCompletion_reminimize_nested_down p _ _ (sub l).1,
          Twin.zeroAcross p _ _ _ (home p j) (separate l j (Ne.symm k)),
          omegaHaarCompletion_reminimize_zero]
    rw [omegaHaarCompletion_reminimize_scale,e,Twin.sz]
  have sb (l j : Port) (h : l ≠ j) (k : TreeN) (bs : List R) :
      P p (ffDRPFuelVisible (g l)) (book p j k bs) = Z p := by
    have e := liftCut p (sub j).1 (Twin.bankFix p (g j) k bs)
    rw [← omegaHaarCompletion_reminimize_nested_down p _ _ (sub l).1,
      show P p (cut l) (book p j k bs) = Z p from Twin.zeroAcross p _ _ _ e (separate l j h),
      omegaHaarCompletion_reminimize_zero]
  have fa : P p (ffDRPFuelVisible (g a)) (book p a o as) = book p a o as := Twin.bankFix p _ _ _
  have fb : P p (ffDRPFuelVisible (g b)) (book p b o bs) = book p b o bs := Twin.bankFix p _ _ _
  constructor
  · unfold tri
    simp only [omegaHaarCompletion_reminimize_add]
    rw [sv a a (by decide),sv a b (by decide),sv a ext (by decide),fa,sb a b (by decide)]
    simp only [omegaHaarCompletion_add_zero]
    rw [omegaHaarCompletion_zero_add]
    exact ff_drp_bank_energy p _ _ _
  · unfold tri
    simp only [omegaHaarCompletion_reminimize_add]
    rw [sv b a (by decide),sv b b (by decide),sv b ext (by decide),fb,sb b a (by decide)]
    simp only [omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
    exact ff_drp_bank_energy p _ _ _

/-- Repeated use of the reduced law: amplitudes and archives after n steps. -/
def orbit : Nat → R × R × R × List R × List R → R × R × R × List R × List R
  | 0, q => q
  | n+1, q => let r := orbit n q
      (r.2.1*coeff,r.2.2.1,r.1*coeff,r.1*coupling::r.2.2.2.1,r.2.1*coupling::r.2.2.2.2)
def state (q : R × R × R × List R × List R) : H p := tri p q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

theorem orbitLaw (n : Nat) (q : R × R × R × List R × List R) :
    Return.run p n (state p q) = state p (orbit n q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Return.run,ih,state,law]; rfl

/-- Coordinatewise sum of two reduced states with archives of equal length. -/
def zip : List R → List R → List R
  | x::as, y::bs => (x+y)::zip as bs
  | _, _ => []
def join (q r : R × R × R × List R × List R) : R × R × R × List R × List R :=
  (q.1+r.1,q.2.1+r.2.1,q.2.2.1+r.2.2.1,zip q.2.2.2.1 r.2.2.2.1,zip q.2.2.2.2 r.2.2.2.2)

theorem joinOrbit (n : Nat) (q r : R × R × R × List R × List R) :
    orbit n (join q r) = join (orbit n q) (orbit n r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,ih]; simp only [join,orbit,zip,right_distrib]

/-- No product between the two contributions, in any amplitude or archive entry. -/
def clear : List R → List R → Prop
  | x::as, y::bs => x*y = 𝟘 ∧ clear as bs
  | [], [] => True
  | _, _ => False
def apart (q r : R × R × R × List R × List R) : Prop :=
  q.1*r.1 = 𝟘 ∧ q.2.1*r.2.1 = 𝟘 ∧ q.2.2.1*r.2.2.1 = 𝟘 ∧
  clear q.2.2.2.1 r.2.2.2.1 ∧ clear q.2.2.2.2 r.2.2.2.2

theorem apartOrbit (n : Nat) (q r : R × R × R × List R × List R) (h : apart q r) :
    apart (orbit n q) (orbit n r) := by
  have k (x y t : R) (e : x*y = 𝟘) : (x*t)*(y*t) = 𝟘 := by
    rw [mul_mul_mul_comm,e,zero_mul]
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih
    exact ⟨k _ _ _ h2,h3,k _ _ _ h1,⟨k _ _ _ h1,h4⟩,⟨k _ _ _ h2,h5⟩⟩

theorem clearSum (as bs : List R) (h : clear as bs) : Sq (zip as bs) = Sq as + Sq bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact (add_zero _).symm
    | cons y bs => exact False.elim h
  | cons x as ih =>
    cases bs with
    | nil => exact False.elim h
    | cons y bs =>
      have q : (x+y)*(x+y) = x*x+y*y := by
        rw [left_distrib,right_distrib,right_distrib,mul_comm y x,h.1,add_zero,zero_add]
      rw [zip,ffDRPSquareSum,ffDRPSquareSum,ffDRPSquareSum,q,ih bs h.2,add_add_add_comm]

/-- The pulse after its first step, and the exterior mode after its first step. -/
def pulse (x : R) : R × R × R × List R × List R := (𝟘,𝟘,x*(-omegaRealTwo),[x*coeff],[𝟘])
def outer (t : R) : R × R × R × List R × List R := (𝟘,t,𝟘,[𝟘],[𝟘])

theorem firstStep (x t : R) :
    Return.run p 1 (Return.start p x (S p t (v p ext))) = state p (join (pulse x) (outer t)) := by
  have e (q : H p) : S p 𝟘 q = Z p := omegaHaarCompletion_scale_zero p q
  simp only [Return.run,Return.start,Return.add,Return.scale,launch,ingress,state,tri,join,pulse,outer,zip,
    book,ffDRPBank,spread,twice,e,add_zero,zero_add,omegaHaarCompletion_add_zero,
    omegaHaarCompletion_zero_add]
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_add_right]
  simp only [add_comm,add_left_comm]
  rfl

/-- At every time both register energies are the sum of a part from the pulse alone and a part from
the exterior alone. The two never interfere. -/
theorem noInterference (n : Nat) (x t : R) :
    let y := Return.run p n (Return.run p 1 (Return.start p x (S p t (v p ext))))
    E p (P p (ffDRPFuelVisible (g a)) y) = Sq (orbit n (pulse x)).2.2.2.1 + Sq (orbit n (outer t)).2.2.2.1 ∧
    E p (P p (ffDRPFuelVisible (g b)) y) = Sq (orbit n (pulse x)).2.2.2.2 + Sq (orbit n (outer t)).2.2.2.2 := by
  have h : apart (pulse x) (outer t) :=
    ⟨mul_zero _,zero_mul _,mul_zero _,⟨mul_zero _,trivial⟩,⟨mul_zero _,trivial⟩⟩
  obtain ⟨_,_,_,l,r⟩ := apartOrbit n _ _ h
  dsimp only
  rw [firstStep,orbitLaw,joinOrbit]
  unfold state
  rw [(reads p _ _ _ _ _).1,(reads p _ _ _ _ _).2]
  exact ⟨clearSum _ _ l,clearSum _ _ r⟩

theorem runAdditive (n : Nat) (x y : H p) :
    Return.run p n (A p x y) = A p (Return.run p n x) (Return.run p n y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Return.run,ih,Return.add]; rfl

/-- Two stores with one common outlet: what the outlet cannot remove is shared by both stores. -/
theorem commonOutlet (x y k l : R) (hk : k ≠ 𝟘) (hl : l ≠ 𝟘) (dark : x*k+y*l = 𝟘) :
    x ≠ 𝟘 ↔ y ≠ 𝟘 := by
  constructor
  · intro h z
    rw [z,zero_mul,add_zero] at dark
    exact TreeR.mul_ne_zero' h hk dark
  · intro h z
    rw [z,zero_mul,zero_add] at dark
    exact TreeR.mul_ne_zero' h hl dark
end CNNA.ReturnCheck
