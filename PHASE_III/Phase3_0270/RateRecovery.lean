import Phase3_0270.NullPair

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.RateRecovery

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus TreeN.one
local notation "O" => ffFoilAdjacentCoord o
local notation "c" => O.1
local notation "d" => O.2
local notation "P" => NullPair.pair
local notation "T" => NullPair.rate

theorem coupling_ne : c*d+c*d ≠ 𝟘 := by
  have ha : 𝟘 < -c := by
    have hh : 𝟘 < threeQuarterQ :=
      TOField.lt_trans (show 𝟘 < quarterQ from eps_pos (s TreeN.one))
        (TOField.lt_add_of_pos_right (show 𝟘 < halfQ from eps_pos TreeN.one))
    have ht := TreeR.ofQ_lt_ofQ hh
    rw [binary_first,phaseC,ofQ_neg,neg_neg]
    rwa [ofQ_zero] at ht
  have hb : 𝟘 < d := by
    have hh := TreeR.ofQ_lt_ofQ (show 𝟘 < quarterQ from eps_pos (s TreeN.one))
    rw [ofQ_zero] at hh
    rw [binary_second apparatus.out]
    exact TreeR.mul_pos hh r162SqrtSevenReal_pos
  have hp := TreeR.mul_pos ha hb
  have hh := TreeR.add_lt_add_right (-c*d) hp
  rw [zero_add] at hh
  have hn := TreeR.lt_trans hp hh
  intro h
  rw [neg_mul,← neg_add,h,neg_zero] at hn
  exact TreeR.lt_irrefl _ hn

def relation (v : ResponseCone.NullPair) (b r : F) : Prop :=
  b = d*d*v.1 + c*c*v.2 + (c*d+c*d)*r

theorem decoder (p : N) (q : C) (k n m : TreeN) (r : F) :
    relation (P p q k n) (P p q (s k) m).2 r ↔ r = T p q k n := by
  have hx := congrArg (fun z : ResponseCone.NullPair × F => z.1.2) (NullPair.update p q k n m)
  change relation (P p q k n) (P p q (s k) m).2 (T p q k n) at hx
  constructor
  · intro h
    unfold relation at h hx
    have he := h.symm.trans hx
    exact TreeR.mul_left_cancel_of_ne coupling_ne (add_left_cancel he)
  · intro h
    rw [h]
    exact hx

private theorem gain_ne : G ≠ 𝟘 := by
  intro h
  have hp := site_gain.2
  rw [h] at hp
  exact TreeR.lt_irrefl _ hp

variable {p p' : N} {q q' : C} {k k' n n' m m' : TreeN}

theorem rate_eq (h : P p q k n = P p' q' k' n')
    (h' : (P p q (s k) m).2 = (P p' q' (s k') m').2) :
    T p q k n = T p' q' k' n' := by
  apply (decoder p' q' k' n' m' _).1
  rw [← h,← h']
  exact (decoder p q k n m _).2 rfl

theorem identify (h : P p q k n = P p' q' k' n')
    (h' : P p q (s k) m = P p' q' (s k') m') :
    T p q k n = T p' q' k' n' ∧ capacity q = capacity q' ∧
    ∀ i, potentialAt i (turn q k) = potentialAt i (turn q' k') := by
  have ht := rate_eq h (congrArg Prod.snd h')
  refine ⟨ht,?_⟩
  rw [(NullPair.coordinates p q k n).1,(NullPair.coordinates p' q' k' n').1] at h
  rw [(NullPair.coordinates p q k n).2,(NullPair.coordinates p' q' k' n').2] at ht
  have hx := TreeR.mul_left_cancel_of_ne gain_ne (Prod.mk.inj h).1
  have hy := TreeR.mul_left_cancel_of_ne gain_ne (Prod.mk.inj h).2
  have hz := TreeR.mul_left_cancel_of_ne gain_ne ht
  constructor
  · rw [capacity,capacity,← turn_norm q k,← turn_norm q' k',r173RotationNorm,
      r173RotationNorm,hx,hy]
  · intro i
    unfold potentialAt firstPotential quadForm
    rw [hx,hy,hz]

def rationalFactor : QStar := phaseC*quarterQ+phaseC*quarterQ

def inverse : F := ofQ (inv rationalFactor) * reciprocal

theorem inverse_ok : (c*d+c*d)*inverse = 𝟙 := by
  have he : c*d+c*d = ofQ rationalFactor * r162SqrtSevenReal := by
    rw [binary_first,binary_second apparatus.out,rationalFactor,ofQ_add,ofQ_mul,
      right_distrib,mul_assoc]
  have hn : rationalFactor ≠ 𝟘 := by
    intro hz
    rw [hz,ofQ_zero,zero_mul] at he
    exact coupling_ne he
  have hs : r162SqrtSevenReal*reciprocal = 𝟙 := by rw [mul_comm,reciprocal_ok]
  rw [he,inverse,mul_mul_mul_comm,hs,mul_one,← ofQ_mul,TField.mul_inv_cancel' hn,ofQ_one]

def infer (v : ResponseCone.NullPair) (b : F) : F :=
  inverse * (b + -(d*d*v.1 + c*c*v.2))

theorem infer_ok (p : N) (q : C) (k n m : TreeN) :
    infer (P p q k n) (P p q (s k) m).2 = T p q k n := by
  have h := (decoder p q k n m _).2 rfl
  unfold relation at h
  rw [infer,h,add_right_comm,add_neg_cancel,zero_add,← mul_assoc,mul_comm inverse,
    inverse_ok,one_mul]

theorem one_insufficient (p : N) (n : TreeN) :
    P p (𝟙,𝟙) o n = P p (𝟙,-𝟙) o n ∧ T p (𝟙,𝟙) o n ≠ T p (𝟙,-𝟙) o n := by
  rw [(NullPair.coordinates p (𝟙,𝟙) o n).1,(NullPair.coordinates p (𝟙,-𝟙) o n).1,
    (NullPair.coordinates p (𝟙,𝟙) o n).2,(NullPair.coordinates p (𝟙,-𝟙) o n).2,
    turn_zero,turn_zero]
  dsimp only
  rw [neg_mul,mul_neg (𝟙 : F),neg_neg,one_mul,mul_one,mul_neg,mul_one]
  refine ⟨rfl,?_⟩
  intro h
  have hh := TreeR.add_lt_add_right G site_gain.2
  have hz : G+G = 𝟘 := (congrArg (fun x : F => x+G) h).trans (neg_add_cancel G)
  rw [zero_add,hz] at hh
  exact TreeR.lt_irrefl _ (TreeR.lt_trans site_gain.2 hh)

end CNNA.PaperEPrototype.RateRecovery
