import StrictChoiceDraft

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MutualRead
open JoinedStar JoinedMean SharedTicks

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "I" => Child (r248Arity o)
local notation "F" => TreeR QStar

variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "L" => omegaHaarCompletion_scale p
local notation "M" => keep p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "T" => first p
local notation "S" => second p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "r" => z p i
local notation "u" => M (U R)
local notation "v" => M (V Q)

def signed (a : Bool) (x : H) := if a then x else G x
def prep (a b : Bool) := A r (A (signed p a R) (signed p b Q))
def probe (w : H) := A (L (E w) r) w
def square (t : F) := t * t
def up (x : H) := square (B (probe p i u) (M (U x)))
def down (x : H) := square (B (probe p i v) (M (V x)))

private theorem twice (x : H) : G (G x) = x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

private theorem at_zero (a : Bool) : signed p a Z = Z := by
  cases a
  · change G Z = Z
    apply omegaHaarCompletion_pair_ext p
    intro x
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
  · rfl

private theorem flip (a : Bool) (x : H) : signed p a (G x) = signed p (!a) x := by
  cases a
  · exact twice p x
  · rfl

private theorem superpose (f : H → H)
    (ha : ∀ x y, f (A x y) = A (f x) (f y)) (hn : ∀ x, f (G x) = G (f x))
    (hr : f r = r) (a b : Bool) :
    f (prep p i a b) = A r (A (signed p a (f R)) (signed p b (f Q))) := by
  have hs (c : Bool) (x : H) : f (signed p c x) = signed p c (f x) := by
    cases c
    · exact hn x
    · rfl
  rw [prep,ha,ha,hr,hs,hs]

theorem same_mean (a b : Bool) : M (prep p i a b) = r := by
  rw [superpose p i M (Interleave.keep_add p i) (Interleave.keep_neg p i) (retained p i),
    Interleave.erased,ReverseRead.erased,at_zero,at_zero,
    omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero]

private theorem lower_add (x y : H) : V (A x y) = A (V x) (V y) := by
  unfold W1
  rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]

private theorem lower_neg (x : H) : V (G x) = G (V x) := by
  unfold W1
  rw [omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]

private theorem lower_ref : V r = r := second_stays p i old

theorem upper_output (a b : Bool) : M (U (prep p i a b)) = A r (signed p a u) := by
  have ha (x y : H) : M (U (A x y)) = A (M (U x)) (M (U y)) := by
    rw [W0,turn_add,Interleave.keep_add]
  have hn (x : H) : M (U (G x)) = G (M (U x)) := by
    rw [Interleave.turn_neg0,Interleave.keep_neg]
  have hr : M (U r) = r := by rw [z_stays,retained]
  have h := superpose p i (fun x => M (U x)) ha hn hr a b
  rw [StrictChoice.first_blind,at_zero,omegaHaarCompletion_add_zero] at h
  exact h

theorem lower_output (a b : Bool) : M (V (prep p i a b)) = A r (signed p b v) := by
  have ha (x y : H) : M (V (A x y)) = A (M (V x)) (M (V y)) := by
    rw [lower_add,Interleave.keep_add]
  have hn (x : H) : M (V (G x)) = G (M (V x)) := by
    rw [lower_neg,Interleave.keep_neg]
  have hr : M (V r) = r := by rw [lower_ref,retained]
  have h := superpose p i (fun x => M (V x)) ha hn hr a b
  rw [StrictChoice.second_blind,at_zero,omegaHaarCompletion_zero_add] at h
  exact h

theorem upper_block (a b : Bool) : T (prep p i a b) = prep p i a (!b) := by
  have ha (x y : H) : T (A x y) = A (T x) (T y) := by
    unfold first triple W0
    rw [turn_add,turn_add,turn_add]
  have hn (x : H) : T (G x) = G (T x) := by
    unfold first triple
    rw [Interleave.turn_neg0,Interleave.turn_neg0,Interleave.turn_neg0]
  rw [superpose p i T ha hn (z_first p i),Interleave.fixed_first,ReverseRead.negative,flip]
  rfl

theorem lower_block (a b : Bool) : S (prep p i a b) = prep p i (!a) b := by
  have ha (x y : H) : S (A x y) = A (S x) (S y) := by
    unfold second triple
    rw [lower_add,lower_add,lower_add]
  have hn (x : H) : S (G x) = G (S x) := by
    unfold second triple
    rw [lower_neg,lower_neg,lower_neg]
  rw [superpose p i S ha hn (z_second p i),Interleave.flip_three,ReverseRead.positive,flip]
  rfl

theorem same_energy (a b : Bool) : E (prep p i a b) = E (prep p i true true) := by
  have ht (x : H) : E (T x) = E x := by
    rw [← omegaHaarCompletion_pair_self,first_self,first_square,omegaHaarCompletion_pair_self]
  have hs (x : H) : E (S x) = E x := by
    rw [← omegaHaarCompletion_pair_self,second_pair,omegaHaarCompletion_pair_self]
  have ha (c : Bool) : E (prep p i c b) = E (prep p i true b) := by
    cases c
    · exact (congrArg E (lower_block p i true b).symm).trans (hs _)
    · rfl
  rw [ha]
  cases b
  · exact (congrArg E (upper_block p i true true).symm).trans (ht _)
  · rfl

theorem same_cost (a b : Bool) :
    E (ContrastMemory.C p i (prep p i a b)) =
    E (ContrastMemory.C p i (prep p i true true)) := by
  have h := ContrastMemory.split_energy p i (prep p i a b)
  have g := ContrastMemory.split_energy p i (prep p i true true)
  rw [same_mean,same_energy] at h
  rw [same_mean] at g
  exact add_left_cancel (h.trans g.symm)

private theorem orthogonal : B r u = 𝟘 ∧ B r v = 𝟘 := by
  have hh (x : H) : B r (M x) = B r x :=
    JoinedMean.read p i _ _ ⟨z_first p i,z_second p i⟩
  have hu := StrictChoice.upper_pair p r R
  have hv := StrictChoice.lower_pair p i r Q
  rw [z_stays] at hu
  rw [lower_ref] at hv
  rw [hh,hh,hu,hv,← hh R,← hh Q,Interleave.erased,ReverseRead.erased,
    omegaHaarCompletion_pair_zero_right]
  exact ⟨rfl,rfl⟩

private theorem exact_read (w : H) (ho : B r w = 𝟘) (a : Bool) :
    B (probe p i w) (A r (signed p a w)) = if a then E w + E w else 𝟘 := by
  have hz : B w r = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans ho
  cases a
  · change B (A (L (E w) r) w) (A r (G w)) = 𝟘
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
      z_unit,ho,hz,omegaHaarCompletion_pair_self,neg_zero,add_zero,mul_one,zero_add,add_neg_cancel]
  · change B (A (L (E w) r) w) (A r w) = E w + E w
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      z_unit,ho,hz,omegaHaarCompletion_pair_self,add_zero,mul_one,zero_add]

theorem channels (a b : Bool) :
    up p i (prep p i a b) = square (if a then E u + E u else 𝟘) ∧
    down p i (prep p i a b) = square (if b then E v + E v else 𝟘) := by
  rw [up,down,upper_output,lower_output,exact_read p i u (orthogonal p i).1,
    exact_read p i v (orthogonal p i).2]
  exact ⟨rfl,rfl⟩

def fires (w x : H) : Prop := 𝟘 < square (B (probe p i w) x)

theorem recognizes (w : H) (ho : B r w = 𝟘) (he : 𝟘 < E w) (a : Bool) :
    fires p i w (A r (signed p a w)) ↔ a = true := by
  rw [fires,exact_read p i w ho]
  cases a
  · change (𝟘 : F) < 𝟘 * 𝟘 ↔ false = true
    rw [zero_mul]
    exact ⟨fun h => (TreeR.lt_irrefl _ h).elim,fun h => Bool.noConfusion h⟩
  · have hh := TreeR.add_lt_add_right (E w) he
    rw [zero_add] at hh
    have hg := TreeR.lt_trans he hh
    exact ⟨fun _ => rfl,fun _ => TreeR.mul_pos hg hg⟩

theorem on_off (a b : Bool) :
    (𝟘 < up p i (prep p i a b) ↔ a = true) ∧
    (𝟘 < down p i (prep p i a b) ↔ b = true) := by
  rw [up,down,upper_output,lower_output]
  exact ⟨recognizes p i _ (orthogonal p i).1 (StrictChoice.upper_pos p i) a,
    recognizes p i _ (orthogonal p i).2 (StrictChoice.lower_pos p i) b⟩

def issue (a b : Bool) (x : H) :=
  if a then (if b then T (S x) else T x) else (if b then S x else x)

theorem issued (a b j l : Bool) :
    issue p i j l (prep p i a b) = prep p i (a ^^ l) (b ^^ j) := by
  cases j <;> cases l <;>
    simp only [issue,ite_true,ite_false,Bool.false_eq_true,upper_block,lower_block,
      Bool.xor_false,Bool.xor_true]

def Responds (f : H → Prop) (w : H) (c : Bool) :=
  ∀ a, f (A r (signed p a w)) ↔ (a ^^ c) = true

def Round (f g : H → Prop) (x y : H) : Prop :=
  ∃ j l : Bool, (f (M (U x)) ↔ j = true) ∧ (g (M (V x)) ↔ l = true) ∧
    y = issue p i j l x

theorem positive_controls :
    Responds p i (fires p i u) u false ∧ Responds p i (fires p i v) v false := by
  constructor
  · intro a
    rw [Bool.xor_false]
    exact recognizes p i _ (orthogonal p i).1 (StrictChoice.upper_pos p i) a
  · intro b
    rw [Bool.xor_false]
    exact recognizes p i _ (orthogonal p i).2 (StrictChoice.lower_pos p i) b

private theorem eq_bits (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact h.mpr rfl
  · exact (h.mp rfl).symm
  · rfl

variable (f g : OmegaHaarNamedEnergyCompletion p → Prop) (c d : Bool)

theorem round_iff (hf : Responds p i f u c) (hg : Responds p i g v d)
    (a b : Bool) (y : H) :
    Round p i f g (prep p i a b) y ↔
      y = prep p i (a ^^ (b ^^ d)) (b ^^ (a ^^ c)) := by
  unfold Round
  rw [upper_output,lower_output,hf a,hg b]
  constructor
  · rintro ⟨j,l,hj,hl,hy⟩
    rw [hy,← eq_bits _ _ hj,← eq_bits _ _ hl,issued]
  · intro h
    exact ⟨a ^^ c,b ^^ d,Iff.rfl,Iff.rfl,h.trans (issued p i a b _ _).symm⟩

theorem two_rounds (hf : Responds p i f u c) (hg : Responds p i g v d)
    (a b : Bool) (y : H) :
    (∃ x, Round p i f g (prep p i a b) x ∧ Round p i f g x y) ↔ y = prep p i c d := by
  have hh : prep p i ((a ^^ (b ^^ d)) ^^ ((b ^^ (a ^^ c)) ^^ d))
      ((b ^^ (a ^^ c)) ^^ ((a ^^ (b ^^ d)) ^^ c)) = prep p i c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  constructor
  · rintro ⟨x,hx,hy⟩
    rw [(round_iff p i f g c d hf hg a b x).mp hx,round_iff p i f g c d hf hg,hh] at hy
    exact hy
  · intro h
    refine ⟨_,(round_iff p i f g c d hf hg a b _).mpr rfl,?_⟩
    rw [round_iff p i f g c d hf hg,hh]
    exact h

theorem at_rest (hf : Responds p i f u c) (hg : Responds p i g v d) (y : H) :
    Round p i f g (prep p i c d) y ↔ y = prep p i c d := by
  rw [round_iff p i f g c d hf hg]
  cases c <;> cases d <;> rfl

theorem identifiable (a b j l : Bool) (h : prep p i a b = prep p i j l) :
    a = j ∧ b = l := by
  obtain ⟨hu,hv⟩ := on_off p i a b
  rw [h] at hu hv
  obtain ⟨hj,hl⟩ := on_off p i j l
  exact ⟨eq_bits _ _ (hu.symm.trans hj),eq_bits _ _ (hv.symm.trans hl)⟩

def Upper (h : H → Prop) (x y : H) :=
  ∃ j : Bool, (h (M (U x)) ↔ j = true) ∧ y = issue p i j false x

def Lower (h : H → Prop) (x y : H) :=
  ∃ l : Bool, (h (M (V x)) ↔ l = true) ∧ y = issue p i false l x

def Sweep (h k' : H → Prop) (x y : H) :=
  ∃ w, Upper p i h x w ∧ Lower p i k' w y

def Reverse (h k' : H → Prop) (x y : H) :=
  ∃ w, Lower p i k' x w ∧ Upper p i h w y

theorem upper_iff (hf : Responds p i f u c) (a b : Bool) (y : H) :
    Upper p i f (prep p i a b) y ↔ y = prep p i a (b ^^ (a ^^ c)) := by
  unfold Upper
  rw [upper_output,hf a]
  constructor
  · rintro ⟨j,hj,hy⟩
    rw [hy,← eq_bits _ _ hj,issued,Bool.xor_false]
  · intro h
    refine ⟨_,Iff.rfl,?_⟩
    rw [issued,Bool.xor_false,h]

theorem lower_iff (hg : Responds p i g v d) (a b : Bool) (y : H) :
    Lower p i g (prep p i a b) y ↔ y = prep p i (a ^^ (b ^^ d)) b := by
  unfold Lower
  rw [lower_output,hg b]
  constructor
  · rintro ⟨l,hl,hy⟩
    rw [hy,← eq_bits _ _ hl,issued,Bool.xor_false]
  · intro h
    refine ⟨_,Iff.rfl,?_⟩
    rw [issued,Bool.xor_false,h]

theorem sweep_iff (hf : Responds p i f u c) (hg : Responds p i g v d)
    (a b : Bool) (y : H) :
    Sweep p i f g (prep p i a b) y ↔
      y = prep p i (b ^^ (c ^^ d)) (b ^^ (a ^^ c)) := by
  have he : (a ^^ ((b ^^ (a ^^ c)) ^^ d)) = (b ^^ (c ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  constructor
  · rintro ⟨x,hx,hy⟩
    rw [(upper_iff p i f c hf a b x).mp hx,lower_iff p i g d hg,he] at hy
    exact hy
  · intro h
    refine ⟨_,(upper_iff p i f c hf a b _).mpr rfl,?_⟩
    rw [lower_iff p i g d hg,he,h]

theorem reverse_iff (hf : Responds p i f u c) (hg : Responds p i g v d)
    (a b : Bool) (y : H) :
    Reverse p i f g (prep p i a b) y ↔
      y = prep p i (a ^^ (b ^^ d)) (a ^^ (c ^^ d)) := by
  have he : (b ^^ ((a ^^ (b ^^ d)) ^^ c)) = (a ^^ (c ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  constructor
  · rintro ⟨x,hx,hy⟩
    rw [(lower_iff p i g d hg a b x).mp hx,upper_iff p i f c hf,he] at hy
    exact hy
  · intro h
    refine ⟨_,(lower_iff p i g d hg a b _).mpr rfl,?_⟩
    rw [upper_iff p i f c hf,he,h]

theorem double_sweep (hf : Responds p i f u c) (hg : Responds p i g v d)
    (a b : Bool) (y : H) :
    (∃ x, Sweep p i f g (prep p i a b) x ∧ Sweep p i f g x y) ↔
      Reverse p i f g (prep p i a b) y := by
  rw [reverse_iff p i f g c d hf hg]
  have he : prep p i ((b ^^ (a ^^ c)) ^^ (c ^^ d))
      ((b ^^ (a ^^ c)) ^^ ((b ^^ (c ^^ d)) ^^ c)) =
      prep p i (a ^^ (b ^^ d)) (a ^^ (c ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  constructor
  · rintro ⟨x,hx,hy⟩
    rw [(sweep_iff p i f g c d hf hg a b x).mp hx,sweep_iff p i f g c d hf hg,he] at hy
    exact hy
  · intro h
    refine ⟨_,(sweep_iff p i f g c d hf hg a b _).mpr rfl,?_⟩
    rw [sweep_iff p i f g c d hf hg,he,h]

theorem three_sweeps (hf : Responds p i f u c) (hg : Responds p i g v d)
    (a b : Bool) (y : H) :
    (∃ x, (∃ w, Sweep p i f g (prep p i a b) w ∧ Sweep p i f g w x) ∧
      Sweep p i f g x y) ↔ y = prep p i a b := by
  have he : prep p i ((a ^^ (c ^^ d)) ^^ (c ^^ d))
      ((a ^^ (c ^^ d)) ^^ ((a ^^ (b ^^ d)) ^^ c)) = prep p i a b := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have hh (x : H) := (double_sweep p i f g c d hf hg a b x).trans
    (reverse_iff p i f g c d hf hg a b x)
  constructor
  · rintro ⟨x,hx,hy⟩
    rw [(hh x).mp hx,sweep_iff p i f g c d hf hg,he] at hy
    exact hy
  · intro h
    refine ⟨_,(hh _).mpr rfl,?_⟩
    rw [sweep_iff p i f g c d hf hg,he,h]

theorem only_fixed (hf : Responds p i f u c) (hg : Responds p i g v d) (a b : Bool) :
    Sweep p i f g (prep p i a b) (prep p i a b) ↔ a = c ∧ b = d := by
  rw [sweep_iff p i f g c d hf hg]
  constructor
  · intro h
    have hh := identifiable p i _ _ _ _ h
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,
        Bool.true_eq_false,Bool.false_eq_true,true_and,false_and,and_false] at hh ⊢ <;>
      exact hh.elim
  · rintro ⟨rfl,rfl⟩
    cases a <;> cases b <;> rfl

end LocalStar.Rootless.MutualRead
