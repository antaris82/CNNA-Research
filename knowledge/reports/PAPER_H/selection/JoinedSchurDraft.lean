import Rootless_Global.G145OmegaFiniteHaarCoordinates
import Rootless_Global.G133OmegaMarkedStarEnergy
import Rootless_Global.G237FiniteFullSiblingCurrentBalance
open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.JoinedSchur

local notation "N" => OmegaNode TreeN.zero
local notation "step" => omegaStep TreeN.zero

structure Side where
  ids : List TreeN
  values : TreeN → QStar
  nonempty : ∃ c, InL c ids

def size (L : Side) : QStar := natCast (countL L.ids)
def mean (L : Side) : QStar := omegaFiniteMean L.ids L.values
def variance (L : Side) : QStar := omegaHaarVariance L.ids L.values
def sq (u : QStar) : QStar := u*u
def sideEnergy (L : Side) (x : QStar) : QStar := sumL L.ids (fun c => sq (x + -L.values c))
def sideFlux (L : Side) (x : QStar) : QStar := sumL L.ids (fun c => x + -L.values c)
def energy (L R : Side) (x y : QStar) : QStar := sideEnergy L x + sideEnergy R y + sq (x + -y)
def balance (L R : Side) (x y : QStar) : Prop :=
  sideFlux L x = -(x + -y) ∧ sideFlux R y = x + -y

def trace (v : N) (cs : List TreeN) (hc : ∃ c, InL c cs) (U : N → QStar) : Side :=
  ⟨cs, fun c => U (step v c),hc⟩

theorem primitive (v : N) (c : TreeN) (cs ds : List TreeN)
    (hc : ∃ i, InL i cs) (hd : ∃ j, InL j ds) (U : N → QStar) :
    omegaMarkedStarEnergy v (c :: cs) U + omegaMarkedStarEnergy (step v c) ds U =
      energy (trace v cs hc U) (trace (step v c) ds hd U) (U v) (U (step v c)) := by
  unfold omegaMarkedStarEnergy omegaMarkedStarEdges omegaEnergyOn
  rw [omegaSiblingSumMap,omegaSiblingSumMap]
  change sq (U v + -U (step v c)) + sideEnergy (trace v cs hc U) (U v) +
    sideEnergy (trace (step v c) ds hd U) (U (step v c)) = _
  rw [add_assoc,add_comm]
  rfl

variable (L R : Side)
local notation "u" => mean L
local notation "v" => mean R
local notation "n" => size L
local notation "m" => size R

theorem size_pos : 𝟘 < n := omegaFiniteCountPositive L.ids L.nonempty

theorem flux (x : QStar) : sideFlux L x = n * (x + -u) :=
  omegaFiniteSibling_netCurrent_meanShift L.ids L.nonempty L.values x

theorem split_energy (x : QStar) : sideEnergy L x = variance L + n * sq (x + -u) := by
  unfold sideEnergy variance sq mean size
  rw [omegaHaar_energy_decomposition _ L.nonempty]
  unfold omegaHaarLongEnergy
  rw [omegaFiniteSumConstant]

def resistance : QStar := 𝟙 + (inv n + inv m)
def current : QStar := inv (resistance L R) * (u + -v)
local notation "I" => current L R
def left : QStar := -(inv n * I) + u
def right : QStar := inv m * I + v
local notation "X" => left L R
local notation "Y" => right L R

theorem resistance_gt : 𝟙 < resistance L R :=
  lt_add_of_pos_right (lt_trans (inv_pos (size_pos L)) (lt_add_of_pos_right (inv_pos (size_pos R))))

theorem series : resistance L R * I = u + -v := by
  have hp := lt_trans (zero_lt_one (K := QStar)) (resistance_gt L R)
  unfold current
  rw [← mul_assoc,LocalStar.mul_inv_self (ne_of_lt hp).symm,one_mul]

theorem link : X + -Y = I := by
  unfold left right
  rw [neg_add,add_add_add_comm,← neg_add,← right_distrib,← series L R]
  unfold resistance
  rw [right_distrib 𝟙,one_mul,add_comm I,← add_assoc,neg_add_cancel,zero_add]

theorem solved : balance L R X Y := by
  unfold balance
  rw [link,flux,flux]
  constructor
  · unfold left
    rw [add_sub_cancel_right,mul_neg,← mul_assoc,LocalStar.mul_inv_self (ne_of_lt (size_pos L)).symm,
      one_mul]
  · unfold right
    rw [add_sub_cancel_right,← mul_assoc,LocalStar.mul_inv_self (ne_of_lt (size_pos R)).symm,one_mul]

theorem independent_iff : balance L R u v ↔ u = v := by
  constructor
  · intro h
    have e := h.2
    rw [flux,add_neg_cancel,mul_zero] at e
    exact (eq_add_of_sub_eq e.symm).trans (zero_add _)
  · intro h
    unfold balance
    rw [flux,flux,add_neg_cancel,add_neg_cancel,h,add_neg_cancel,mul_zero,mul_zero,neg_zero]
    exact ⟨rfl,rfl⟩

private theorem bridge_gap (x y a b : QStar) :
    sq (x + -y) = sq (a + -b) + sq ((x + -a) + -(y + -b)) +
      (𝟙 + 𝟙) * (((x + -a) + -(y + -b)) * (a + -b)) := by
  have h : (x + -y) + -(a + -b) = (x + -a) + -(y + -b) := by
    rw [neg_add,neg_add,add_add_add_comm]
  have hs := omegaSquareShift 𝟘 (a + -b) (x + -y)
  rw [neg_zero,add_zero,add_zero,h] at hs
  exact hs

private theorem side_gap (x a : QStar) : sideEnergy L x =
    sideEnergy L a + n * sq (x + -a) + (𝟙 + 𝟙) * ((x + -a) * sideFlux L a) := by
  unfold sideEnergy size sq sideFlux
  rw [omegaFiniteVarianceDecomposition _ _ a,omegaFiniteSumConstant]

private theorem vanish (p q i : QStar) :
    ((𝟙 + 𝟙) * (p * -i) + (𝟙 + 𝟙) * (q * i)) + (𝟙 + 𝟙) * ((p + -q) * i) = 𝟘 := by
  rw [← left_distrib,← left_distrib,sub_mul,mul_neg,add_add_add_comm,neg_add_cancel,
    add_neg_cancel,zero_add,mul_zero]

private theorem rearrange (a b c d e f g h i : QStar) :
    (a+b+c) + (d+e+f) + (g+h+i) = (a+d+g) + (b+e+h) + (c+f+i) := by
  rw [add_add_add_comm (a+b) c (d+e) f,add_add_add_comm a b d e,
    add_add_add_comm _ (c+f) (g+h) i,add_add_add_comm (a+d) (b+e) g h]

theorem excess (a b : QStar) (h : balance L R a b) (x y : QStar) :
    energy L R x y = energy L R a b +
      (n * sq (x + -a) + m * sq (y + -b) + sq ((x + -a) + -(y + -b))) := by
  unfold energy
  rw [side_gap L x a,side_gap R y b,bridge_gap x y a b,h.1,h.2,rearrange,vanish,add_zero]

private theorem weighted_nonneg (z : QStar) : 𝟘 ≤ n * sq z :=
  mul_nonneg (le_of_lt (size_pos L)) (mul_self_nonneg z)

theorem minimal (a b : QStar) (h : balance L R a b) (x y : QStar) :
    energy L R a b ≤ energy L R x y := by
  have hn := weighted_nonneg L (x + -a)
  have hm := weighted_nonneg R (y + -b)
  have hz : 𝟘 ≤ sq ((x + -a) + -(y + -b)) := mul_self_nonneg _
  have hs := add_le_add (add_le_add hn hm) hz
  rw [zero_add,zero_add] at hs
  rw [excess L R a b h x y]
  exact le_add_of_nonneg_right hs

private theorem eq_of_small (x a : QStar) (h : n * sq (x + -a) ≤ 𝟘) : x = a := by
  have hz := eq_zero_of_mul_eq_zero_left (ne_of_lt (size_pos L)).symm
    (le_antisymm h (weighted_nonneg L _))
  have hs : x + -a = 𝟘 := by
    cases TOField.le_total (x + -a) 𝟘 with
    | inl hl =>
      exact le_antisymm hl (by
        apply le_of_not_lt
        intro he
        exact (ne_of_lt he) (eq_zero_of_mul_eq_zero_left (ne_of_lt he) hz))
    | inr hr =>
      exact le_antisymm (by
        apply le_of_not_lt
        intro he
        exact (ne_of_lt he).symm (eq_zero_of_mul_eq_zero_left (ne_of_lt he).symm hz)) hr
  exact (eq_add_of_sub_eq hs).trans (zero_add _)

theorem unique (a b : QStar) (h : balance L R a b) (x y : QStar)
    (he : energy L R x y ≤ energy L R a b) : x = a ∧ y = b := by
  rw [excess L R a b h x y] at he
  have hsum : n * sq (x + -a) + m * sq (y + -b) + sq ((x + -a) + -(y + -b)) ≤ 𝟘 := by
    apply le_of_add_le_add_left (z := energy L R a b)
    rw [add_zero]
    exact he
  have hz : 𝟘 ≤ sq ((x + -a) + -(y + -b)) := mul_self_nonneg _
  have hpair := le_trans (le_add_of_nonneg_right hz) hsum
  constructor
  · exact eq_of_small L _ _ (le_trans (le_add_of_nonneg_right (weighted_nonneg R _)) hpair)
  · rw [add_comm] at hpair
    exact eq_of_small R _ _ (le_trans (le_add_of_nonneg_right (weighted_nonneg L _)) hpair)

theorem reduced : energy L R X Y = variance L + variance R + I * (u + -v) := by
  have ha := (solved L R).1
  have hb := (solved L R).2
  rw [flux,link] at ha hb
  have he : -(X + -u) + (Y + -v) + I = u + -v := by
    rw [neg_sub',add_assoc,add_comm (Y + -v) I,← link L R,sub_add_sub,sub_add_sub]
  unfold energy
  rw [split_energy,split_energy,link,add_add_add_comm (variance L),add_assoc]
  unfold sq
  rw [← mul_assoc n,← mul_assoc m,ha,hb,neg_mul,← mul_neg,
    ← left_distrib,← left_distrib,he]

theorem independent_minimal_iff :
    energy L R u v ≤ energy L R X Y ↔ u = v := by
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := unique L R X Y (solved L R) u v h
    apply (independent_iff L R).mp
    rw [hl,hr]
    exact solved L R
  · intro h
    exact minimal L R u v ((independent_iff L R).mpr h) X Y

theorem solve_iff (a b : QStar) : balance L R a b ↔ a = X ∧ b = Y := by
  constructor
  · intro h
    exact unique L R X Y (solved L R) a b (minimal L R a b h _ _)
  · intro h
    rw [h.1,h.2]
    exact solved L R

def update (y : QStar) : QStar := inv (𝟙 + n) * (y + n*u)

private theorem update_eq (x y : QStar) (h : sideFlux L x = -(x + -y)) :
    update L y = x := by
  have hp := lt_trans (zero_lt_one (K := QStar)) (lt_add_of_pos_right (size_pos L))
  rw [flux,mul_sub,neg_sub'] at h
  have e : y + n*u = (𝟙 + n)*x := by
    rw [right_distrib,one_mul,add_comm x,eq_add_of_sub_eq h,add_assoc,
      add_comm (n*u) x,← add_assoc,LocalStar.sub_add_cancel']
  unfold update
  rw [e,← mul_assoc,LocalStar.inv_mul_self (ne_of_lt hp).symm,one_mul]

theorem fixed : update L Y = X ∧ update R X = Y := by
  refine ⟨update_eq L _ _ (solved L R).1,update_eq R _ _ ?_⟩
  rw [neg_sub']
  exact (solved L R).2

theorem update_error (y b : QStar) :
    update L y + -update L b = inv (𝟙 + n) * (y + -b) := by
  unfold update
  rw [← mul_sub,neg_add,add_add_add_comm,add_neg_cancel,add_zero]

def gain : QStar := inv (𝟙 + n) * inv (𝟙 + m)

theorem return_error (x : QStar) :
    update L (update R x) + -X = gain L R * (x + -X) := by
  have he : update L (update R X) = X := by rw [(fixed L R).2,(fixed L R).1]
  calc
    _ = update L (update R x) + -update L (update R X) := by rw [he]
    _ = gain L R * (x + -X) := by rw [update_error,update_error,gain,mul_assoc]

private theorem factor_bounds : 𝟘 < inv (𝟙 + n) ∧ inv (𝟙 + n) < 𝟙 := by
  have hp := lt_trans (zero_lt_one (K := QStar)) (lt_add_of_pos_right (size_pos L))
  have hi := inv_pos hp
  refine ⟨hi,?_⟩
  have h : inv (𝟙 + n) < inv (𝟙 + n) + n * inv (𝟙 + n) :=
    lt_add_of_pos_right (mul_pos (size_pos L) hi)
  have he := LocalStar.mul_inv_self (ne_of_lt hp).symm
  rw [right_distrib 𝟙,one_mul] at he
  rw [he] at h
  exact h

theorem gain_bounds : 𝟘 < gain L R ∧ gain L R < 𝟙 := by
  obtain ⟨hl,hu⟩ := factor_bounds L
  obtain ⟨hr,hv⟩ := factor_bounds R
  have h := mul_le_mul_of_nonneg_left (le_of_lt hl) (le_of_lt hv)
  rw [mul_one] at h
  exact ⟨mul_pos hl hr,lt_of_le_of_lt h hu⟩

theorem no_unit_return (x : QStar) (hx : update L (update R x) = x) : x = X := by
  have h := return_error L R x
  rw [hx] at h
  have hfac : 𝟙 + -gain L R ≠ 𝟘 := by
    intro he
    have e := (eq_add_of_sub_eq he).trans (zero_add _)
    exact (ne_of_lt (gain_bounds L R).2).symm e
  have hz : (𝟙 + -gain L R) * (x + -X) = 𝟘 := by
    rw [sub_mul,one_mul,← h,add_neg_cancel]
  exact (eq_add_of_sub_eq (eq_zero_of_mul_eq_zero_left hfac hz)).trans (zero_add _)

theorem primitive_excess (p : N) (c : TreeN) (cs ds : List TreeN)
    (hc : ∃ i, InL i cs) (hd : ∃ j, InL j ds) (U : N → QStar) :
    let q := step p c
    let A := trace p cs hc U
    let B := trace q ds hd U
    let dx := U p + -left A B
    let dy := U q + -right A B
    omegaMarkedStarEnergy p (c :: cs) U + omegaMarkedStarEnergy q ds U =
      (variance A + variance B + current A B * (mean A + -mean B)) +
      (size A * sq dx + size B * sq dy + sq (dx + -dy)) := by
  intro q A B dx dy
  rw [primitive p c cs ds hc hd U]
  change energy A B (U p) (U q) = _
  rw [excess A B _ _ (solved A B),reduced]

end LocalStar.Rootless.JoinedSchur
