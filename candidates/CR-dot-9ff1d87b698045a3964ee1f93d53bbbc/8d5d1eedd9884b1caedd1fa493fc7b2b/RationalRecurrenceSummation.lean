import Rootless_Global.G0j49FiniteEdgeEnergyConvergence
import LocalStar.PolyIdentity

open CSR CRing TField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.RationalRecurrenceSummation

local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "SeqQ" => (TreeN → QStar)

def difference (q : QStar) (f : SeqQ) : SeqQ :=
  fun n => f (s n) + -(q*f n)

def annihilate : List QStar → SeqQ → SeqQ
  | [], f => f
  | q :: qs, f => annihilate qs (difference q f)

def partialSum (f : SeqQ) : TreeN → QStar
  | [] => 𝟘
  | _ :: n => partialSum f n + f n

def rationalSum : List QStar → SeqQ → QStar
  | [], _ => 𝟘
  | q :: qs, f => inv (𝟙 + -q) * (rationalSum qs (difference q f) + f z)

private theorem telescopingStep {K : Type} [CRing K] (q t x y b : K) :
    ((𝟙 + -q)*t+x+-b)+(y+ -(q*x)) = (𝟙 + -q)*(t+x)+y+-b := by
  let Q := PE.var TreeN.zero
  let T := PE.var TreeN.one
  let X := PE.var TreeN.two
  let Y := PE.var (s TreeN.two)
  let B := PE.var (s (s TreeN.two))
  let O := PE.one
  have hc : polyCheck (((O+ -Q)*T+X+-B)+(Y+ -(Q*X))) ((O+ -Q)*(T+X)+Y+-B) = true := by
    decide +kernel
  exact polyCheck_sound (lookup [q,t,x,y,b]) hc

theorem finite_telescope (q : QStar) (f : SeqQ) (n : TreeN) :
    partialSum (difference q f) n = (𝟙 + -q)*partialSum f n + f n + -f z := by
  induction n with
  | nil =>
      change 𝟘 = (𝟙 + -q)*𝟘 + f z + -f z
      rw [mul_zero,zero_add,add_neg_cancel]
  | cons c n ih =>
      cases c
      change partialSum (difference q f) n + (f (s n)+ -(q*f n)) =
        (𝟙+ -q)*(partialSum f n+f n)+f (s n)+ -f z
      rw [ih]
      exact telescopingStep q (partialSum f n) (f n) (f (s n)) (f z)

private theorem shift_limit {f : TreeN → F} {a : F} (h : TreeR.ConvergesTo f a) :
    TreeR.ConvergesTo (fun n => f (s n)) a := by
  intro k
  obtain ⟨N,hN⟩ := h k
  exact ⟨N,fun n hn => hN (s n) (TreeN.le_trans hn (TreeN.le_succ n))⟩

theorem difference_limit_zero (q : QStar) (f : SeqQ)
    (h : TreeR.ConvergesTo (fun n => ofQ (f n)) 𝟘) :
    TreeR.ConvergesTo (fun n => ofQ (difference q f n)) 𝟘 := by
  have ht := TreeR.converges_mul (omegaRealConverges_constant (ofQ q)) h
  have hh := TreeR.converges_add (shift_limit h) (TreeR.converges_neg ht)
  simpa only [mul_zero,neg_zero,add_zero,difference,ofQ_add,ofQ_neg,ofQ_mul] using hh

theorem filtered_sum_limit (q : QStar) (f : SeqQ) (L : F)
    (h : TreeR.ConvergesTo (fun n => ofQ (f n)) 𝟘)
    (hL : TreeR.ConvergesTo (fun n => ofQ (partialSum f n)) L) :
    TreeR.ConvergesTo (fun n => ofQ (partialSum (difference q f) n))
      (ofQ (𝟙 + -q)*L + -ofQ (f z)) := by
  have ha := TreeR.converges_mul (omegaRealConverges_constant (ofQ (𝟙 + -q))) hL
  have hb := TreeR.converges_add ha h
  have hc := TreeR.converges_add hb (omegaRealConverges_constant (-ofQ (f z)))
  simpa only [add_zero,finite_telescope,ofQ_add,ofQ_neg,ofQ_mul,ofQ_one] using hc

private theorem partial_zero (f : SeqQ) (h : ∀ n, f n = 𝟘) (n : TreeN) :
    partialSum f n = 𝟘 := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      change partialSum f n + f n = 𝟘
      rw [ih,h n,add_zero]

theorem exact_embedded_sum (qs : List QStar) (f : SeqQ) (L : F)
    (hcuts : ∀ q, InL q qs → (𝟙 + -q : QStar) ≠ 𝟘)
    (hrec : ∀ n, annihilate qs f n = 𝟘)
    (hz : TreeR.ConvergesTo (fun n => ofQ (f n)) 𝟘)
    (hL : TreeR.ConvergesTo (fun n => ofQ (partialSum f n)) L) :
    L = ofQ (rationalSum qs f) := by
  induction qs generalizing f L with
  | nil =>
      change L = ofQ (𝟘 : QStar)
      apply TreeR.limit_unique hL
      have hh : (fun n => ofQ (partialSum f n)) = fun _ => ofQ (𝟘 : QStar) :=
        funext (fun n => congrArg ofQ (partial_zero f hrec n))
      rw [hh]
      exact omegaRealConverges_constant _
  | cons q qs ih =>
      let u : QStar := 𝟙 + -q
      have hu : u ≠ 𝟘 := hcuts q (Or.inl rfl)
      have hd := ih (difference q f) (ofQ u*L + -ofQ (f z))
        (fun t ht => hcuts t (Or.inr ht)) hrec (difference_limit_zero q f hz)
        (filtered_sum_limit q f L hz hL)
      have he : ofQ u*L = ofQ (rationalSum qs (difference q f) + f z) := by
        rw [ofQ_add (rationalSum qs (difference q f)) (f z),← hd,add_assoc,neg_add_cancel,add_zero]
      have hun : ofQ u ≠ (𝟘 : F) := by
        intro h
        rw [← ofQ_zero] at h
        exact hu (ofQ_injective h)
      apply TreeR.mul_left_cancel_of_ne hun
      change ofQ u * L = ofQ u * ofQ (inv u * (rationalSum qs (difference q f) + f z))
      rw [← ofQ_mul,← mul_assoc,mul_inv_cancel' hu,one_mul]
      exact he

theorem summand_decay_gives_exact_sum (qs : List QStar) (f : SeqQ)
    (hcuts : ∀ q, InL q qs → (𝟙 + -q : QStar) ≠ 𝟘)
    (hrec : ∀ n, annihilate qs f n = 𝟘)
    (hz : TreeR.ConvergesTo (fun n => ofQ (f n)) 𝟘) :
    TreeR.ConvergesTo (fun n => ofQ (partialSum f n)) (ofQ (rationalSum qs f)) := by
  induction qs generalizing f with
  | nil =>
      change TreeR.ConvergesTo (fun n => ofQ (partialSum f n)) (ofQ (𝟘 : QStar))
      have hh : (fun n => ofQ (partialSum f n)) = fun _ => ofQ (𝟘 : QStar) :=
        funext (fun n => congrArg ofQ (partial_zero f hrec n))
      rw [hh]
      exact omegaRealConverges_constant _
  | cons q qs ih =>
      let u : QStar := 𝟙 + -q
      have hu : u ≠ 𝟘 := hcuts q (Or.inl rfl)
      have hd := ih (difference q f) (fun t ht => hcuts t (Or.inr ht)) hrec (difference_limit_zero q f hz)
      have ht (n : TreeN) :
          partialSum f n = inv u*(partialSum (difference q f) n + -f n + f z) := by
        rw [finite_telescope]
        change partialSum f n = inv u*(u*partialSum f n+f n+ -f z + -f n + f z)
        have he : u*partialSum f n+f n+ -f z + -f n + f z = u*partialSum f n := by
          let U := PE.var TreeN.zero
          let T := PE.var TreeN.one
          let X := PE.var TreeN.two
          let B := PE.var (s TreeN.two)
          exact polyCheck_sound (lookup [u,partialSum f n,f n,f z]) (show
            polyCheck (U*T+X+-B+-X+B) (U*T) = true from by decide +kernel)
        rw [he,← mul_assoc,inv_mul_cancel' hu,one_mul]
      have hsum := TreeR.converges_add (TreeR.converges_add hd (TreeR.converges_neg hz))
        (omegaRealConverges_constant (ofQ (f z)))
      have hp := TreeR.converges_mul (omegaRealConverges_constant (ofQ (inv u))) hsum
      change TreeR.ConvergesTo (fun n => ofQ (partialSum f n))
        (ofQ (inv u*(rationalSum qs (difference q f)+f z)))
      have hfun : (fun n => ofQ (partialSum f n)) = fun n =>
          ofQ (inv u)*(ofQ (partialSum (difference q f) n)+ -ofQ (f n)+ofQ (f z)) := by
        funext n
        rw [ht n,ofQ_mul,ofQ_add,ofQ_add,ofQ_neg]
      rw [hfun,ofQ_mul,ofQ_add]
      simpa only [neg_zero,add_zero] using hp

end LocalStar.Rootless.RationalRecurrenceSummation
