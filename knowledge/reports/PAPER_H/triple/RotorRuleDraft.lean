import ThirdWriteDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RotorRule
open JoinedStar JoinedMean SharedTicks MutualRead ThirdWrite

inductive Place where
    | both
    | high
    | low

open Place

def leftBit : Place → Bool
    | low => false
    | _ => true

def rightBit : Place → Bool
    | high => false
    | _ => true

def step : Place → Bool → Place
    | both, true => high
    | both, false => low
    | high, true => low
    | high, false => both
    | low, true => both
    | low, false => high

def invert : Place → Bool → Bool
    | both, _ => false
    | high, b => b
    | low, b => !b

def oneWay (a : Place → Bool) := ∀ j, a j = a both
def separates (a : Place → Bool) := ∀ j k, step j (a j) = step k (a k) → j = k

theorem forced (a : Place → Bool) : separates a ↔ oneWay a := by
    constructor
    · intro h j
      cases j
      · rfl
      · cases hb : a both <;> cases hh : a high
        · rfl
        · have e := h both high (by rw [hb,hh]; rfl)
          cases e
        · cases hl : a low
          · have e := h both low (by rw [hb,hl]; rfl)
            cases e
          · have e := h high low (by rw [hh,hl]; rfl)
            cases e
        · rfl
      · cases hb : a both <;> cases hl : a low
        · rfl
        · cases hh : a high
          · have e := h high low (by rw [hh,hl]; rfl)
            cases e
          · have e := h both high (by rw [hb,hh]; rfl)
            cases e
        · have e := h both low (by rw [hb,hl]; rfl)
          cases e
        · rfl
    · intro h j k e
      rw [h j,h k] at e
      have g (t : Place) (b : Bool) : step (step t b) (!b) = t := by
        cases t <;> cases b <;> rfl
      exact (g j (a both)).symm.trans
        ((congrArg (fun t => step t (!(a both))) e).trans (g k (a both)))

variable (p : OmegaNode TreeN.zero) (i : Child (r248Arity TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "G" => omegaHaarCompletion_neg p
local notation "X" => prep p i
local notation "T" => first p
local notation "S" => second p i
local notation "W" => write p i

def input (j : Place) (s : Bool) := signed p s (X (leftBit j) (rightBit j))

def move : Place → Bool → H → H
    | both, true => T
    | both, false => S
    | high, true => W
    | high, false => T
    | low, true => S
    | low, false => W

theorem sensed (j : Place) (s : Bool) :
    (𝟘 < up p i (input p i j s) ↔ leftBit j = true) ∧
    (𝟘 < down p i (input p i j s) ↔ rightBit j = true) := by
    cases s
    · unfold input
      change (𝟘 < up p i (G _) ↔ _) ∧ (𝟘 < down p i (G _) ↔ _)
      rw [up_neg,down_neg]
      exact on_off p i _ _
    · exact on_off p i _ _

theorem read_unique (j k : Place) (s t : Bool)
    (h : input p i j s = input p i k t) : j = k := by
    obtain ⟨hl,hr⟩ := sensed p i j s
    rw [h] at hl hr
    obtain ⟨gl,gr⟩ := sensed p i k t
    have l := hl.symm.trans gl
    have r := hr.symm.trans gr
    cases j <;> cases k
    · rfl
    · exact Bool.noConfusion (r.mp rfl)
    · exact Bool.noConfusion (l.mp rfl)
    · exact Bool.noConfusion (r.mpr rfl)
    · rfl
    · exact Bool.noConfusion (l.mp rfl)
    · exact Bool.noConfusion (l.mpr rfl)
    · exact Bool.noConfusion (l.mpr rfl)
    · rfl

theorem negated (j : Place) (s : Bool) : G (input p i j s) = input p i j (!s) := by
    cases s
    · change G (G _) = _
      apply omegaHaarCompletion_pair_ext p
      intro x
      rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
      rfl
    · rfl

theorem move_neg (j : Place) (b : Bool) (x : H) :
    move p i j b (G x) = G (move p i j b x) := by
    have ht : T (G x) = G (T x) := by
      unfold first triple
      rw [Interleave.turn_neg0,Interleave.turn_neg0,Interleave.turn_neg0]
    have hs : S (G x) = G (S x) := by
      have f (y : H) : W1 p i (G y) = G (W1 p i y) := by
        unfold W1
        rw [omegaHaarCompletion_rebase_neg,JoinedStar.turn_neg,
          omegaHaarCompletion_rebase_neg]
      unfold second triple
      rw [f,f,f]
    cases j <;> cases b <;> first | exact ht | exact hs | exact write_neg p i x

theorem advance (j : Place) (b s : Bool) :
    move p i j b (input p i j s) = input p i (step j b) (s ^^ invert j b) := by
    have h : move p i j b (input p i j true) =
        input p i (step j b) (true ^^ invert j b) := by
      cases j <;> cases b
      · exact lower_block p i true true
      · exact upper_block p i true true
      · exact upper_block p i true false
      · exact write_prep p i true false
      · exact write_prep p i false true
      · exact lower_block p i false true
    cases s
    · change move p i j b (G (input p i j true)) = _
      rw [move_neg,h,negated]
      cases invert j b <;> rfl
    · exact h

def acts (F : H → H) (a : Place → Bool) :=
    ∀ j s, F (input p i j s) = move p i j (a j) (input p i j s)

theorem choice (F : H → H) (a : Place → Bool) (h : acts p i F a)
    (hin : ∀ j k s t, F (input p i j s) = F (input p i k t) →
      input p i j s = input p i k t) : oneWay a := by
    apply (forced a).mp
    intro j k e
    apply read_unique p i j k (invert j (a j)) (invert k (a k))
    apply hin
    rw [h,h,advance,advance,e]
    cases invert j (a j) <;> cases invert k (a k) <;> rfl

theorem three (F : H → H) (a : Place → Bool) (h : acts p i F a)
    (ha : oneWay a) (j : Place) (s : Bool) :
    F (F (F (input p i j s))) = G (input p i j s) := by
    rw [h,ha j,advance,h,ha (step j _),advance,h,ha (step (step j _) _),advance,negated]
    cases j <;> cases s <;> cases a both <;> rfl

theorem six (F : H → H) (a : Place → Bool) (h : acts p i F a)
    (ha : oneWay a) (j : Place) (s : Bool) :
    F (F (F (F (F (F (input p i j s)))))) = input p i j s := by
    rw [three p i F a h ha j s,negated,three p i F a h ha,negated,Bool.not_not]

def code (b : Bool) (x : Place × Bool) :=
    (step x.1 b, x.2 ^^ invert x.1 b)

def realize (x : Place × Bool) := input p i x.1 x.2

theorem implements (b : Bool) (x : Place × Bool) :
    realize p i (code b x) = move p i x.1 b (realize p i x) :=
    (advance p i x.1 b x.2).symm

theorem opposite (b : Bool) (x : Place × Bool) :
    code b (code b (code b x)) = (x.1,!x.2) := by
    obtain ⟨j,s⟩ := x
    cases b <;> cases j <;> cases s <;> rfl

theorem cycle (b : Bool) (x : Place × Bool) :
    code b (code b (code b (code b (code b (code b x))))) = x := by
    rw [opposite b x,opposite]
    change (x.1,!(!x.2)) = x
    rw [Bool.not_not]

theorem reference (j : Place) (s : Bool) :
    omegaHaarCompletion_pair p (z p i) (input p i j s) =
      if s then (𝟙 : TreeR QStar) else -𝟙 := by
    have hh : omegaHaarCompletion_pair p (z p i)
        (X (leftBit j) (rightBit j)) = 𝟙 := by
      have h := ContrastMemory.M_self p i (z p i) (X (leftBit j) (rightBit j))
      rw [same_mean,retained,z_unit] at h
      exact h.symm
    cases s
    · change omegaHaarCompletion_pair p _ (G _) = -𝟙
      rw [omegaHaarCompletion_pair_neg_right,hh]
    · exact hh

theorem faithful (x y : Place × Bool) (h : realize p i x = realize p i y) : x = y := by
    obtain ⟨j,s⟩ := x
    obtain ⟨k,t⟩ := y
    change input p i j s = input p i k t at h
    have e := read_unique p i j k s t h
    have h' := congrArg (omegaHaarCompletion_pair p (z p i)) h
    rw [reference,reference] at h'
    have hne : (𝟙 : TreeR QStar) ≠ -𝟙 := by
      intro he
      have hr := TreeR.add_lt_add_right (𝟙 : TreeR QStar) TreeR.zero_lt_one
      rw [zero_add] at hr
      have hz := add_neg_cancel (𝟙 : TreeR QStar)
      rw [← he] at hz
      rw [hz] at hr
      exact TreeR.lt_irrefl _ (TreeR.lt_trans TreeR.zero_lt_one hr)
    rw [e]
    cases s <;> cases t
    · rfl
    · exact (hne h'.symm).elim
    · exact (hne h').elim
    · rfl

end LocalStar.Rootless.RotorRule
