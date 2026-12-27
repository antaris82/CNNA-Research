import Phase3_0267.ConcreteRun
import Phase3_0267.BornBridge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.Rootless.PortBridge CNNA.PaperFNativeBinary
namespace CNNA.PaperETemporal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "u" => TreeN.one

def cFourth : QStar := (qc*qc)*(qc*qc)
def lateQ : QStar := inv (𝟙+cFourth)
def earlyQ : QStar := cFourth*lateQ

private theorem fourth_pos : 𝟘 < cFourth := by
  have hc : qc ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)
  exact TOField.mul_pos (mul_self_pos hc) (mul_self_pos hc)

private theorem denom_pos : 𝟘 < (𝟙 : QStar)+cFourth :=
  TOField.lt_trans TOField.zero_lt_one (TOField.lt_add_of_pos_right fourth_pos)

theorem splitQ : earlyQ + lateQ = 𝟙 := by
  unfold earlyQ
  refine Eq.trans (b := (𝟙+cFourth)*lateQ) ?_ (TField.mul_inv_cancel' (TOField.ne_of_lt denom_pos).symm)
  rw [right_distrib,one_mul,add_comm]

theorem splitQ_pos : 𝟘 < earlyQ ∧ 𝟘 < lateQ :=
  ⟨TOField.mul_pos fourth_pos (TOField.inv_pos denom_pos),TOField.inv_pos denom_pos⟩

theorem splitQ_exact :
    let t := (𝟙 : QStar)+𝟙
    let x := t+𝟙
    let y := t+t
    let L := (x*x)*(x*x)
    let M := (y*y)*(y*y)
    qc*y = -x ∧ (L+M)*earlyQ = L ∧ (L+M)*lateQ = M := by
  let t := (𝟙 : QStar)+𝟙
  let x := t+𝟙
  let y := t+t
  let L := (x*x)*(x*x)
  let M := (y*y)*(y*y)
  have eq : qc*y = -x := of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  have prod (z w : QStar) : z*z*(w*w) = z*w*(z*w) := by
    rw [← mul_assoc (z*z) w w, mul_right_comm z z w, mul_assoc (z*w) z w]
  have h : cFourth*M = L := by
    unfold cFourth M L
    rw [prod,prod,eq,neg_mul x (-x),mul_neg x x,neg_neg]
  have h' : (L+M)*lateQ = M := by
    have e : L+M = (𝟙+cFourth)*M := by rw [right_distrib,one_mul,h,add_comm]
    have m : (𝟙+cFourth)*lateQ = 𝟙 := TField.mul_inv_cancel' (TOField.ne_of_lt denom_pos).symm
    rw [e,mul_right_comm,m,one_mul]
  refine ⟨eq,?_,h'⟩
  rw [earlyQ,mul_left_comm,h',h]

local notation "two" => omegaRealTwo
local notation "W" => fresh
local notation "G" => ffDRPRecordGain apparatus u

private theorem packet_factor (x z : F) :
    two * square (x*x*x*z) =
      (x*x)*(x*x)*(two * square ((-x)*z)) := by
  let X := PE.var o
  let Z := PE.var u
  let D := PE.one + PE.one
  let A := X*X*X*Z
  let B := (-X)*Z
  exact polyCheck_sound (lookup [x,z]) (show polyCheck
    (D*(A*A)) ((X*X)*(X*X)*(D*(B*B))) = true from by decide +kernel)

theorem write_factor (p : N) (a b : F) (i : Bool) :
    let z := W p apparatus u a b i
    two * square (z TreeN.two) = ofQ cFourth * (two * square (z (s TreeN.two))) := by
  obtain ⟨_,_,hl,hr,_⟩ := all_writes p apparatus u rfl (TreeN.zero_le u) a b i
  dsimp only
  rw [hl,hr,cFourth,ofQ_mul,ofQ_mul,← site_c]
  let q := ffRecordSelfAmplitude apparatus u
  cases i with
  | false => exact packet_factor q a
  | true =>
    have hn (z : F) : square (-z) = square z := by
      rw [square,square,neg_mul,mul_neg,neg_neg]
    change two * square (-(q*q*q*b)) = (q*q)*(q*q)*(two * square (-((-q)*b)))
    rw [hn,hn,packet_factor]

theorem write_ledger (p : N) (a b : F) (i : Bool) :
    let z := W p apparatus u a b i
    ffDRPRecordE p apparatus u a b o i =
      two * square (z (s TreeN.two)) + two * square (z TreeN.two) := by
  obtain ⟨_,_,hl,hr,_⟩ := all_writes p apparatus u rfl (TreeN.zero_le u) a b i
  dsimp only
  rw [hl,hr,finite_ledger p apparatus u rfl (TreeN.zero_le u),
      tally_packet p apparatus u rfl (TreeN.zero_le u),left_distrib]

theorem write_split (p : N) (a b : F) (i : Bool) :
    let z := W p apparatus u a b i
    let E := ffDRPRecordE p apparatus u a b o i
    two * square (z TreeN.two) = ofQ earlyQ * E ∧
    two * square (z (s TreeN.two)) = ofQ lateQ * E := by
  let z := W p apparatus u a b i
  let E := ffDRPRecordE p apparatus u a b o i
  have invd : ofQ lateQ * (𝟙 + ofQ cFourth) = 𝟙 := by
    rw [← ofQ_one,← ofQ_add,← ofQ_mul]
    exact congrArg (fun q : QStar => ofQ q) (TField.inv_mul_cancel' (TOField.ne_of_lt denom_pos).symm)
  have key (d : F) : ofQ lateQ * (d + ofQ cFourth * d) = d := by
    have e : d + ofQ cFourth * d = (𝟙 + ofQ cFourth)*d := by rw [right_distrib,one_mul]
    rw [e,← mul_assoc,invd,one_mul]
  have hl : two * square (z (s TreeN.two)) = ofQ lateQ * E := by
    unfold E
    rw [write_ledger,write_factor,key]
  refine ⟨?_,hl⟩
  change two * square (z TreeN.two) = ofQ earlyQ * E
  have hf := write_factor p a b i
  change two * square (z TreeN.two) = ofQ cFourth * (two * square (z (s TreeN.two))) at hf
  rw [hf,hl,earlyQ,ofQ_mul,mul_assoc]

theorem weighted_writes (p : N) (k : TreeN) :
    let z := phasePoint (phaseOrbit k)
    let a := z.1+z.2
    let b := z.1 + -z.2
    let en := omegaHaarCompletion_energy p (ffDRPSourceOnly p apparatus u a b)
    let r := W p apparatus u a b
    𝟘 < en ∧
    two * square (r false TreeN.two) = en*(ofQ earlyQ*eval (weight k)) ∧
    two * square (r false (s TreeN.two)) = en*(ofQ lateQ*eval (weight k)) ∧
    two * square (r true TreeN.two) = en*(ofQ earlyQ*eval (counterWeight k)) ∧
    two * square (r true (s TreeN.two)) = en*(ofQ lateQ*eval (counterWeight k)) := by
  let z := phasePoint (phaseOrbit k)
  let a := z.1+z.2
  let b := z.1 + -z.2
  let en := omegaHaarCompletion_energy p (ffDRPSourceOnly p apparatus u a b)
  obtain ⟨he,ha,hb⟩ := RegisterTransfer.calibrated_phase_weight p apparatus rfl u
    (TreeN.zero_le u) apparatus.out k o
  change en = G+G at he
  change ffDRPRecordE p apparatus u a b o false = en * eval (weight k) at ha
  change ffDRPRecordE p apparatus u a b o true = en * eval (counterWeight k) at hb
  obtain ⟨a₀,a₁⟩ := write_split p a b false
  obtain ⟨b₀,b₁⟩ := write_split p a b true
  rw [ha,mul_left_comm (ofQ earlyQ) en] at a₀
  rw [ha,mul_left_comm (ofQ lateQ) en] at a₁
  rw [hb,mul_left_comm (ofQ earlyQ) en] at b₀
  rw [hb,mul_left_comm (ofQ lateQ) en] at b₁
  refine ⟨?_,a₀,a₁,b₀,b₁⟩
  change 𝟘 < en
  rw [he]
  have hp := TreeR.add_lt_add_right G site_gain.2
  rw [zero_add] at hp
  exact TreeR.lt_trans site_gain.2 hp

end CNNA.PaperETemporal
