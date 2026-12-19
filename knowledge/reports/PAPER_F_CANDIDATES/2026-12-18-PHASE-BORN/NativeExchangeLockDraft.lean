import NativeCollectiveCompetitionDraft
import Phase3_0189.GenesisDRPExclusiveRecord

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102 PolyId
open CNNA.PaperFCutCompetition CNNA.PaperFCollectiveCompetition
namespace CNNA.PaperFExchangeLock

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "k" => TreeN.two
local notation "Q" => QStar
local notation "E" => omegaHaarCompletion_energy

def trajectory {X : Type} (step : TreeN → X → X) (x : X) : TreeN → X
  | [] => x
  | _::n => step n (trajectory step x n)

theorem mirror_trajectory {X : Type} (step : TreeN → X → X) (J : X → X)
    (hs : ∀ n y, step n (J y) = J (step n y)) (x : X) :
    trajectory step (J x) = J ∘ trajectory step x := by
  funext n
  induction n with
  | nil => rfl
  | cons u n ih =>
    change step n (trajectory step (J x) n) = J (step n (trajectory step x n))
    rw [ih]
    exact hs n _

theorem locked_history {X : Type} (step : TreeN → X → X) (J : X → X)
    (hs : ∀ n y, step n (J y) = J (step n y)) (x : X) (hx : J x = x) :
    J ∘ trajectory step x = trajectory step x := by
  rw [← mirror_trajectory step J hs x,hx]

theorem no_exclusive_history {X : Type} (step : TreeN → X → X) (J : X → X)
    (hs : ∀ n y, step n (J y) = J (step n y)) (x : X) (hx : J x = x)
    (hit : Bool → (TreeN → X) → Prop)
    (he : ∀ t, hit true t ↔ hit false (J ∘ t)) :
    ¬ FFDRPExactlyOne (hit false (trajectory step x)) (hit true (trajectory step x)) := by
  have hh := he (trajectory step x)
  rw [locked_history step J hs x hx] at hh
  intro h
  rcases h with ha | hb
  · exact ha.2 (hh.mpr ha.1)
  · exact hb.2 (hh.mp hb.1)

def swap (A : Coeff) : Coeff
  | [] => A (s o)
  | [_] => A o
  | u::v::n => A (u::v::n)

theorem swap_twice (A : Coeff) : swap (swap A) = A := by
  funext i
  cases i with
  | nil => rfl
  | cons u n =>
    cases u
    cases n <;> rfl

theorem swap_balanced (A : Coeff) (hA : balanced k A) : balanced k (swap A) := by
  change 𝟘 + A o + A (s o) + A k + A (s k) = 𝟘 at hA
  change 𝟘 + A (s o) + A o + A k + A (s k) = 𝟘
  rw [zero_add,add_comm (A (s o)) (A o),← zero_add (A o)]
  exact hA

theorem swap_energy (p : N) (A : Coeff) (hA : balanced k A) :
    E p (r249Block p k [] (swap A)) = E p (r249Block p k [] A) := by
  have hb := swap_balanced A hA
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    actual_qpair p k _ _ hb hb,actual_qpair p k _ _ hA hA]
  unfold qpair
  apply congrArg (fun z => ofQ (factor k * z))
  change 𝟘 + A (s o) * A (s o) + A o * A o + A k * A k + A (s k) * A (s k) =
    𝟘 + A o * A o + A (s o) * A (s o) + A k * A k + A (s k) * A (s k)
  rw [zero_add,zero_add,add_comm (A o * A o)]

theorem swap_reads (p : N) (A : Coeff) (hA : balanced k A) :
    sample p k (swap A) axisA = sample p k A axisB ∧
    sample p k (swap A) axisB = sample p k A axisA := by
  rw [sample_eq p k _ (swap_balanced A hA),sample_eq p k _ (swap_balanced A hA),
    sample_eq p k _ hA,sample_eq p k _ hA]
  exact ⟨rfl,rfl⟩

def ready : Coeff := packet 𝟙

theorem symmetric_ready : balanced k ready ∧ swap ready = ready := by
  refine ⟨packet_balanced _,?_⟩
  funext i
  cases i with
  | nil => rfl
  | cons u i => cases i <;> rfl

theorem both_unit (p : N) :
    sample p k ready axisA = 𝟙 ∧ sample p k ready axisB = 𝟙 := by
  rw [sample_eq p k ready symmetric_ready.1,sample_eq p k ready symmetric_ready.1]
  exact ⟨ofQ_one,ofQ_one⟩

def mirror {M : Type} (J : M → M) (x : Coeff × M) : Coeff × M := (swap x.1,J x.2)

theorem symmetric_obstruction {M : Type} (J : M → M) (m : M) (hm : J m = m)
    (step : TreeN → Coeff × M → Coeff × M)
    (hs : ∀ n x, step n (mirror J x) = mirror J (step n x))
    (hit : Bool → (TreeN → Coeff × M) → Prop)
    (he : ∀ t, hit true t ↔ hit false (mirror J ∘ t)) :
    ¬ FFDRPExactlyOne (hit false (trajectory step (ready,m))) (hit true (trajectory step (ready,m))) :=
  no_exclusive_history step (mirror J) hs _ (by
    change (swap ready,J m) = (ready,m)
    rw [symmetric_ready.2,hm]) hit he

local notation "Ch" => Child (r248Arity k)
local notation "a" => axisA
local notation "b" => axisB

theorem distinct : b ≠ a := fun e => TreeN.succ_ne_zero _ (congrArg Child.idx e)

def firstTwice (i j : Ch) (A : Coeff) (n : TreeN) : Coeff :=
  damp k j (damp k i A n) n

theorem twice_balanced (i j : Ch) (A : Coeff) (hA : balanced k A) (n : TreeN) :
    balanced k (firstTwice i j A n) :=
  damp_balanced k j _ (damp_balanced k i A hA n) n

theorem twice_balance (p : N) (i j : Ch) (A : Coeff) (hA : balanced k A) (n : TreeN) :
    E p (r249Block p k [] (firstTwice i j A n)) +
      E p (radiation p k j (damp k i A n) n) + E p (radiation p k i A n) =
    E p (r249Block p k [] A) := by
  rw [firstTwice,actual_balance p k j _ (damp_balanced k i A hA n),actual_balance p k i A hA]

theorem same_emissions (p : N) (n : TreeN) :
    radiation p k a ready n = radiation p k b ready n ∧
    radiation p k b (damp k a ready n) n = radiation p k a (damp k b ready n) n := by
  refine ⟨rfl,?_⟩
  rw [radiation,radiation,damp_neighbor k a b distinct,
    damp_neighbor k b a (Ne.symm distinct)]
  rfl

theorem same_residual_energy (p : N) (n : TreeN) :
    E p (r249Block p k [] (firstTwice a b ready n)) =
    E p (r249Block p k [] (firstTwice b a ready n)) := by
  have ha := twice_balance p a b ready symmetric_ready.1 n
  have hb := twice_balance p b a ready symmetric_ready.1 n
  rw [(same_emissions p n).1,(same_emissions p n).2,← hb] at ha
  exact CRing.add_right_cancel (CRing.add_right_cancel ha)

theorem twice_reads (i j : Ch) (hij : i ≠ j) (hi : ready i.idx = 𝟙)
    (hj : ready j.idx = 𝟙) (n : TreeN) :
    firstTwice i j ready n i.idx = decay k n + coupling k n * (𝟙 + coupling k n) ∧
    firstTwice i j ready n j.idx = decay k n * (𝟙 + coupling k n) := by
  rw [firstTwice,damp_neighbor k j i hij,damp_selected,damp_selected,
    damp_neighbor k i j (Ne.symm hij),hi,hj,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem gap_identity (n : TreeN) :
    decay k n + coupling k n * (𝟙 + coupling k n) =
      decay k n * (𝟙 + coupling k n) + r249P k * (coupling k n * coupling k n) := by
  have hm : r249M k ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) k
  have he : r249M k * coupling k n = 𝟙 + -decay k n := by
    rw [coupling,mul_left_comm,mul_comm (r249M k),inv_mul_cancel' hm,mul_one]
  have hp : r249P k = 𝟙 + r249M k := rfl
  rw [hp,right_distrib (𝟙 : Q) (r249M k),← mul_assoc (r249M k),he,one_mul]
  let x := PE.var o
  let y := PE.var (s o)
  exact polyCheck_sound (lookup [decay k n,coupling k n]) (show polyCheck
    (x + y*(PE.one+y)) (x*(PE.one+y)+(y*y + (PE.one + -x)*y)) = true from by decide +kernel)

theorem strict_gap (n : TreeN) :
    decay k (s n) * (𝟙 + coupling k (s n)) <
    decay k (s n) + coupling k (s n) * (𝟙 + coupling k (s n)) := by
  rw [gap_identity]
  exact TOField.lt_add_of_pos_right (TOField.mul_pos (natCast_pos (TreeN.zero_lt_succ _))
    (TOField.mul_pos (coupling_interval k n).1 (coupling_interval k n).1))

theorem opposite_read_bias (p : N) (n : TreeN) :
    sample p k (firstTwice a b ready (s n)) b < sample p k (firstTwice a b ready (s n)) a ∧
    sample p k (firstTwice b a ready (s n)) a < sample p k (firstTwice b a ready (s n)) b := by
  have ha := twice_balanced a b ready symmetric_ready.1 (s n)
  have hb := twice_balanced b a ready symmetric_ready.1 (s n)
  have hu := twice_reads a b (Ne.symm distinct) rfl rfl (s n)
  have hv := twice_reads b a distinct rfl rfl (s n)
  rw [sample_eq p k _ ha,sample_eq p k _ ha,sample_eq p k _ hb,sample_eq p k _ hb,
    hu.1,hu.2,hv.1,hv.2]
  exact ⟨ofQ_lt_ofQ (strict_gap n),ofQ_lt_ofQ (strict_gap n)⟩

local notation "V" => Q × Q × Q

def block (v : V) : Coeff
  | [] => v.1 + v.2.1
  | [_] => v.1 + -v.2.1
  | [_,_] => -v.1 + v.2.2
  | _::_::_::_ => -v.1 + -v.2.2

def reflect (v : V) : V := (v.1,-v.2.1,v.2.2)

def coupled (m n : TreeN) (v : V) : V :=
  (decay k m * v.1,decay k n * v.2.1,v.2.2)

theorem block_balanced (v : V) : balanced k (block v) := by
  rcases v with ⟨x,y,z⟩
  change 𝟘 + (x+y) + (x + -y) + (-x+z) + (-x + -z) = 𝟘
  rw [zero_add,add_add_add_comm x y x (-y),add_neg_cancel,add_zero,
    add_assoc (x+x),add_add_add_comm (-x) z (-x) (-z),add_neg_cancel,add_zero,
    ← neg_add,add_neg_cancel]

theorem symmetric_block : block (𝟙,𝟘,𝟘) = ready := by
  funext i
  cases i with
  | nil => exact add_zero _
  | cons u i =>
    cases i with
    | nil =>
      change (𝟙 : Q) + -𝟘 = 𝟙
      rw [neg_zero,add_zero]
    | cons v i =>
      cases i with
      | nil => exact add_zero _
      | cons w i =>
        change -(𝟙 : Q) + -𝟘 = -𝟙
        rw [neg_zero,add_zero]

theorem block_exchange (v : V) : block (reflect v) = swap (block v) := by
  rcases v with ⟨x,y,z⟩
  funext i
  cases i with
  | nil => rfl
  | cons u i =>
    cases i with
    | nil =>
      change x + - -y = x+y
      rw [neg_neg]
    | cons w i => cases i <;> rfl

theorem block_reads (p : N) (v : V) (m n : TreeN) :
    sample p k (block (coupled m n v)) a =
      ofQ (decay k m * v.1 + decay k n * v.2.1) ∧
    sample p k (block (coupled m n v)) b =
      ofQ (decay k m * v.1 + -(decay k n * v.2.1)) := by
  rw [sample_eq p k _ (block_balanced _),sample_eq p k _ (block_balanced _)]
  exact ⟨rfl,rfl⟩

theorem coupled_exchange (v : V) (m n : TreeN) :
    coupled m n (reflect v) = reflect (coupled m n v) := by
  unfold coupled reflect
  dsimp only
  rw [mul_neg]

def adapt (clock : TreeN → V → TreeN × TreeN) (t : TreeN) (v : V) : V :=
  coupled (clock t v).1 (clock t v).2 v

theorem adaptive_obstruction (clock : TreeN → V → TreeN × TreeN)
    (hc : ∀ t v, clock t (reflect v) = clock t v)
    (x z : Q) (hit : Bool → (TreeN → Coeff) → Prop)
    (he : ∀ t, hit true t ↔ hit false (swap ∘ t)) :
    ¬ FFDRPExactlyOne (hit false (block ∘ trajectory (adapt clock) (x,𝟘,z)))
      (hit true (block ∘ trajectory (adapt clock) (x,𝟘,z))) := by
  apply no_exclusive_history (adapt clock) reflect _ (x,𝟘,z) _
    (fun side t => hit side (block ∘ t))
  · intro t
    change hit true (block ∘ t) ↔ hit false (block ∘ (reflect ∘ t))
    have hh : block ∘ (reflect ∘ t) = swap ∘ (block ∘ t) := funext (fun n => block_exchange (t n))
    rw [hh]
    exact he _
  · intro t v
    rw [adapt,adapt,hc,coupled_exchange]
  · change (x,-(𝟘 : Q),z) = (x,𝟘,z)
    rw [neg_zero]

def wave (x y z : Q) : Q := ((x*x + x*x) + y*y) + z*z

def weight : Q := factor k * (𝟙 + 𝟙)

theorem block_square (u v w : Q) :
    (u+v)*(u+v) + (u + -v)*(u + -v) + (-u+w)*(-u+w) + (-u + -w)*(-u + -w) =
      (𝟙 + 𝟙) * wave u v w := by
  let x := PE.var o
  let y := PE.var (s o)
  let z := PE.var k
  exact polyCheck_sound (lookup [u,v,w]) (show polyCheck
    ((x+y)*(x+y) + (x + -y)*(x + -y) + (-x+z)*(-x+z) + (-x + -z)*(-x + -z))
    ((PE.one + PE.one) * ((x*x + x*x + y*y) + z*z)) = true from by decide +kernel)

theorem block_energy (p : N) (v : V) :
    E p (r249Block p k [] (block v)) = ofQ (weight * wave v.1 v.2.1 v.2.2) := by
  rw [← omegaHaarCompletion_pair_self,actual_qpair p k _ _ (block_balanced v) (block_balanced v),
    weight,mul_assoc]
  unfold qpair
  apply congrArg (fun z => ofQ (factor k * z))
  rcases v with ⟨x,y,z⟩
  change 𝟘 + (x+y)*(x+y) + (x + -y)*(x + -y) + (-x+z)*(-x+z) + (-x + -z)*(-x + -z) =
    (𝟙 + 𝟙) * wave x y z
  rw [zero_add,block_square]

def missing (x : Q) (m : TreeN) : Q := lost k a (fun _ => x) m

def emitted (p : N) (x : Q) (m : TreeN) := E p (radiation p k a (fun _ => x) m)

theorem single_budget (x : Q) (m : TreeN) :
    decay k m * x * (decay k m * x) + missing x m = x*x := by
  change decay k m*x*(decay k m*x) + x*x*(𝟙 + -(decay k m*decay k m)) = x*x
  rw [mul_mul_mul_comm (decay k m),mul_comm (decay k m * decay k m),left_distrib,mul_one,
    mul_neg,add_comm (x*x),← add_assoc,add_neg_cancel,zero_add]

theorem wave_budget (x y z : Q) (m n : TreeN) :
    wave (decay k m*x) (decay k n*y) z + (missing x m + missing x m + missing y n) =
    wave x y z := by
  rw [wave,wave,add_comm _ (z*z),add_assoc,add_add_add_comm _ _ (missing x m + missing x m),
    add_add_add_comm _ _ (missing x m),single_budget,single_budget,add_comm]

theorem coupled_energy (p : N) (v : V) (m n : TreeN) :
    E p (r249Block p k [] (block (coupled m n v))) +
      ofQ weight * (emitted p v.1 m + emitted p v.1 m + emitted p v.2.1 n) =
    E p (r249Block p k [] (block v)) := by
  rw [block_energy,block_energy,emitted,emitted,outlet_loss,outlet_loss,← ofQ_add,← ofQ_add,
    ← ofQ_mul,← ofQ_add,← left_distrib]
  exact congrArg (fun z => ofQ (weight * z)) (wave_budget v.1 v.2.1 v.2.2 m n)

def tuned (t : TreeN) : V := (𝟙,decay k (s t),𝟘)

theorem tuned_ready (p : N) (t : TreeN) :
    𝟘 < sample p k (block (tuned t)) b ∧
    sample p k (block (tuned t)) b < sample p k (block (tuned t)) a := by
  obtain ⟨hl,hu⟩ := amplitude_interval k
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hl) (decay_interval k t).2
  rw [mul_one] at hh
  have hv : decay k (s t) < 𝟙 := TOField.lt_of_le_of_lt hh hu
  have hw := TOField.add_lt_add_right (-decay k (s t)) hv
  rw [add_neg_cancel] at hw
  have hp := (decay_interval k (s t)).1
  have hm := TOField.neg_lt_neg hp
  rw [neg_zero] at hm
  rw [sample_eq p k _ (block_balanced _),sample_eq p k _ (block_balanced _)]
  change 𝟘 < ofQ (𝟙 + -decay k (s t)) ∧
    ofQ (𝟙 + -decay k (s t)) < ofQ (𝟙 + decay k (s t))
  rw [← ofQ_zero]
  exact ⟨ofQ_lt_ofQ hw,ofQ_lt_ofQ (TOField.add_lt_add_left 𝟙 (TOField.lt_trans hm hp))⟩

theorem tuned_zero (p : N) (t n : TreeN) :
    sample p k (block (coupled (n+s t) n (tuned t))) a =
      ofQ (decay k (n+s t) + decay k (n+s t)) ∧
    sample p k (block (coupled (n+s t) n (tuned t))) b = 𝟘 := by
  rw [(block_reads p (tuned t) (n+s t) n).1,(block_reads p (tuned t) (n+s t) n).2]
  unfold tuned
  dsimp only
  rw [mul_one,← decay_add,add_neg_cancel,ofQ_zero]
  exact ⟨rfl,rfl⟩

theorem mirrored_zero (p : N) (t n : TreeN) :
    let m := n+s t
    let x := block (coupled m n (tuned t))
    let y := block (coupled m n (reflect (tuned t)))
    E p (r249Block p k [] x) = E p (r249Block p k [] y) ∧
    𝟘 < sample p k x a ∧ sample p k x b = 𝟘 ∧ sample p k y a = 𝟘 ∧
      𝟘 < sample p k y b := by
  dsimp only
  have h := tuned_zero p t n
  have hx := block_balanced (coupled (n+s t) n (tuned t))
  have hs := swap_reads p _ hx
  have hu : 𝟘 < sample p k (block (coupled (n+s t) n (tuned t))) a := by
    rw [h.1,← ofQ_zero]
    have hw := (decay_interval k (n+s t)).1
    exact ofQ_lt_ofQ (TOField.lt_trans hw (TOField.lt_add_of_pos_right hw))
  rw [coupled_exchange,block_exchange,swap_energy p _ hx,hs.1,hs.2]
  exact ⟨rfl,hu,h.2,h.2,hu⟩

theorem dark_iff (p : N) (v : V) (t n : TreeN) :
    sample p k (block (coupled (n+t) n v)) b = 𝟘 ↔ decay k t * v.1 = v.2.1 := by
  rw [(block_reads p v (n+t) n).2,decay_add,mul_assoc,← ofQ_zero]
  constructor
  · intro h
    exact TField.mul_left_cancel' (Ne.symm (TOField.ne_of_lt (decay_interval k n).1))
      ((LocalStar.sub_eq_zero_iff _ _).mp (TreeR.ofQ_injective h))
  · intro h
    rw [h,add_neg_cancel]

theorem one_tick_return (p : N) (t n : TreeN) :
    𝟘 < sample p k (block (coupled (n+s t) (s n) (tuned t))) b := by
  rw [(block_reads p (tuned t) (n+s t) (s n)).2,← ofQ_zero]
  unfold tuned
  dsimp only
  rw [mul_one,decay_add]
  have h := TOField.mul_lt_mul_of_pos_left (decay_interval k n).1 (amplitude_interval k).2
  rw [mul_one,mul_comm] at h
  have hh : decay k (s n) < decay k n := h
  have hv := TOField.mul_lt_mul_of_pos_left (decay_interval k (s t)).1 hh
  rw [mul_comm,mul_comm (decay k (s t))] at hv
  have hw := TOField.add_lt_add_right (-(decay k (s n) * decay k (s t))) hv
  rw [add_neg_cancel] at hw
  exact ofQ_lt_ofQ hw

end CNNA.PaperFExchangeLock
