import Phase3_0270.PortWindows

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperETemporal.ElasticPort
open LocalStar.Rootless.PortBridge CNNA.PaperELimit.PortWindows
namespace CNNA.PaperELimit.ParityHit

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "cn" => (natCast : TreeN → QStar)
local notation "U" => r173RotationOne

def anchor : Pair := (z o,z u)
def flip (x : Pair) : Pair := (x.2,x.1)
def prepared (x : Pair) : Prop := x = anchor ∨ x = flip anchor
def follows (x : TreeN → Pair) : Prop := prepared (x o) ∧ ∀ n, hit (x n) (x (s n))

private theorem fixed_zero : z o = U := phase_power apparatus.out o

private theorem fixed_one : (z u).1 = ofQ phaseC := by
  change (z (s o)).1 = _
  rw [advance apparatus.out,fixed_zero,r173Rotation_mul_one]
  exact binary_first

private theorem first_hit : hit anchor (flip anchor) := by
  have hh : Elastic.mix (z u) (z o) = z u := by
    rw [fixed_zero,Elastic.mix]
    have hi : r173RotationInv U = U := by
      change ((𝟙 : F),-(𝟘 : F))=(𝟙,𝟘)
      rw [neg_zero]
    rw [hi,r173Rotation_mul_one]
  have h := matched (z u) (z o) (phase_unit apparatus.out u) (phase_unit apparatus.out o)
  rw [hh] at h
  exact h

private theorem return_hit : hit (flip anchor) anchor := by
  have hf : CNNA.Elastic.future (CNNA.Elastic.directions (z u) (z o)) := by
    have hu : r173RotationNorm (z u) = 𝟙 := phase_unit apparatus.out u
    have ho : r173RotationNorm (z o) = 𝟙 := phase_unit apparatus.out o
    change 𝟘 < r173RotationNorm (z u) ∧ 𝟘 < r173RotationNorm (z o)
    rw [hu,ho]
    exact ⟨TreeR.zero_lt_one,TreeR.zero_lt_one⟩
  obtain ⟨w,hw⟩ := hit_exists (flip anchor) hf
  rwa [hit_twice first_hit hw] at hw

private theorem unique {x y w : Pair} (h : hit x y) (g : hit x w) : y = w := by
  obtain ⟨hf,q,hq,rfl⟩ := h
  obtain ⟨_,r,hr,rfl⟩ := g
  rw [CNNA.Elastic.scatter_unique hf hq hr]

private theorem next {x : Pair} (h : prepared x) : hit x (flip x) ∧ prepared (flip x) := by
  rcases h with hx|hx
  · rw [hx]
    exact ⟨first_hit,Or.inr rfl⟩
  · rw [hx]
    exact ⟨return_hit,Or.inl rfl⟩

def sequence : TreeN → Pair
  | [] => anchor
  | _::n => flip (sequence n)

theorem sequence_follows : follows sequence := by
  have h (n : TreeN) : prepared (sequence n) := by
    induction n with
    | nil => exact Or.inl rfl
    | cons d n ih => exact (next ih).2
  exact ⟨h o,fun n => (next (h n)).1⟩

theorem states {x : TreeN → Pair} (h : follows x) (n : TreeN) : prepared (x n) := by
  induction n with
  | nil => exact h.1
  | cons d n ih =>
    cases d
    change prepared (x (s n))
    rw [unique (h.2 n) (next ih).1]
    exact (next ih).2

theorem exchange {x : TreeN → Pair} (h : follows x) (n : TreeN) :
    x (s n) = flip (x n) := unique (h.2 n) (next (states h n)).1

def signal (x : Pair) := x.1.1 + -x.2.1

theorem alternating {x : TreeN → Pair} (h : follows x) (n : TreeN) :
    signal (x (s n)) = -signal (x n) := by
  rw [exchange h,signal,signal,neg_add,neg_neg,add_comm]
  rfl

def gap : QStar := 𝟙 + threeQuarterQ
def scaled (x : Pair) : F := signal x * ofQ (inv gap)

private theorem full : scaled anchor = 𝟙 := by
  have hp : 𝟘 < threeQuarterQ :=
    TOField.lt_trans (show 𝟘 < quarterQ from eps_pos (s TreeN.one))
      (TOField.lt_add_of_pos_right (show 𝟘 < halfQ from eps_pos TreeN.one))
  have hg : 𝟘 < gap :=
    TOField.lt_trans TOField.zero_lt_one (TOField.lt_add_of_pos_right hp)
  have he : signal anchor = ofQ gap := by
    change (z o).1 + -(z u).1 = _
    rw [fixed_zero,fixed_one,phaseC,ofQ_neg,neg_neg,gap,ofQ_add,ofQ_one]
    rfl
  rw [scaled,he,← ofQ_mul,mul_inv_self (LocalStar.ne_zero_of_pos hg),ofQ_one]

private theorem reversed : scaled (flip anchor) = -𝟙 := by
  have hh : signal (flip anchor) = -signal anchor := alternating sequence_follows o
  rw [scaled,hh,neg_mul]
  exact congrArg Neg.neg full

def reading (x y : Pair) : F := ofQ quarterQ*(𝟙 + -(scaled x*scaled y))

theorem same {x : Pair} (h : prepared x) : reading x x = 𝟘 := by
  unfold reading
  rcases h with hx|hx
  · rw [hx,full,one_mul,add_neg_cancel,mul_zero]
  · rw [hx,reversed,neg_mul,one_mul,neg_neg,add_neg_cancel,mul_zero]

theorem different {x : Pair} (h : prepared x) : reading x (flip x) = c109Half := by
  have hh : ofQ quarterQ*(𝟙 + -(-(𝟙 : F))) = c109Half := by
    rw [neg_neg,left_distrib,mul_one,← ofQ_add,quarter_double,halfR_agree]
  unfold reading
  rcases h with hx|hx
  · rw [hx,full,reversed,one_mul,hh]
  · rw [hx,reversed]
    change ofQ quarterQ*(𝟙 + -(-(𝟙 : F)*scaled anchor)) = _
    rw [full,mul_one,hh]

private theorem plus_half (n : TreeN) :
    halfLength (s n) = halfLength n + c109Half := by
  unfold halfLength
  rw [← TreeN.add_one,natCast_add,natCast_one,ofQ_add,ofQ_one,right_distrib,one_mul]

private theorem split {x : TreeN → Pair} (h : follows x) (m n : TreeN) :
    ∃ t : TreeN,
      (x (m+n) = x m ∧ halfLength n = ofQ (cn t)) ∨
      (x (m+n) = flip (x m) ∧ halfLength n = ofQ (cn t) + c109Half) := by
  induction n with
  | nil =>
    refine ⟨o,Or.inl ⟨TreeN.add_zero m |> congrArg x,?_⟩⟩
    change ofQ (𝟘 : QStar)*c109Half = ofQ 𝟘
    rw [ofQ_zero,zero_mul]
  | cons d n ih =>
    cases d
    change ∃ t : TreeN,
      (x (m+s n) = x m ∧ halfLength (s n) = ofQ (cn t)) ∨
      (x (m+s n) = flip (x m) ∧ halfLength (s n) = ofQ (cn t) + c109Half)
    obtain ⟨t,ht⟩ := ih
    rw [TreeN.add_succ,exchange h,plus_half]
    rcases ht with ht|ht
    · exact ⟨t,Or.inr ⟨congrArg flip ht.1,congrArg (fun y : F => y+c109Half) ht.2⟩⟩
    · refine ⟨s t,Or.inl ⟨?_,?_⟩⟩
      · rw [ht.1]
        rfl
      · rw [ht.2,add_assoc,← halfR_agree,← ofQ_add,half_double,← TreeN.add_one,
          natCast_add,natCast_one,ofQ_add]

theorem parity {x : TreeN → Pair} (h : follows x) (m n : TreeN) :
    let p := reading (x m) (x (m+n))
    (p = 𝟘 ∨ p = c109Half) ∧ ∃ t : TreeN, halfLength n = ofQ (cn t) + p := by
  dsimp only
  obtain ⟨t,ht⟩ := split h m n
  rcases ht with ht|ht
  · rw [ht.1,same (states h m),ht.2]
    exact ⟨Or.inl rfl,t,(add_zero _).symm⟩
  · rw [ht.1,different (states h m),ht.2]
    exact ⟨Or.inr rfl,t,rfl⟩

def phase (n : TreeN) := reading anchor (sequence n)

theorem canonical (n : TreeN) :
    (phase n = 𝟘 ∨ phase n = c109Half) ∧
      ∃ t : TreeN, halfLength n = ofQ (cn t) + phase n :=
  parity sequence_follows o n

theorem cold_binding {x : TreeN → Pair} (h : follows x) (p q : N) (m n : TreeN) (d : F)
    (hd : windowLaw (portRead p m) (portRead p (s m))
      (portRead q (m+n)) (portRead q (s (m+n))) d) :
    let y := reading (x (s m)) (x (s m+n))
    ∃ t : TreeN,
      account (s m) false n = ofQ (cn t) + (y+d) ∧
      account (s m) true n = ofQ (cn t) + (y+ -d) := by
  obtain ⟨t,ht⟩ := (parity h (s m) n).2
  refine ⟨t,?_⟩
  rw [(cold m n).1,(cold m n).2,(decode_iff p q m n d).mp hd,ht,add_assoc,
    add_assoc (ofQ (cn t)) _ (-_)]
  exact ⟨rfl,rfl⟩

theorem hidden_binding {x : TreeN → Pair} (hx : follows x) (p q : N) (r h n : TreeN) (d : F)
    (hd : windowLaw (portRead p (r+h)) (portRead p (s (r+h)))
      (portRead q (r+h+n)) (portRead q (s (r+h+n))) d) :
    let y := reading (x (s (r+h))) (x (s (r+h)+n))
    ∃ t : TreeN,
      account r false (s h+n) + -account r false (s h) = ofQ (cn t) + (y+d) ∧
      account r true (s h+n) + -account r true (s h) = ofQ (cn t) + (y+ -d) ∧
      residueSum 𝟘 𝟘 (stream r false) (stream r true) (s h+n) = 𝟙 ∧
      Exclusive 𝟘 𝟘 (stream r false) (stream r true) (s h+n) := by
  obtain ⟨t,ha,hb⟩ := cold_binding hx p q (r+h) n d hd
  refine ⟨t,?_⟩
  rw [increment,increment,TreeN.succ_add h n]
  exact ⟨ha,hb,warm_balance r (h+n),warm_selection r (h+n)⟩

end CNNA.PaperELimit.ParityHit
