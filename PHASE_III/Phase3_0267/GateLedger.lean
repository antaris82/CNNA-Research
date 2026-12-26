import Phase3_0267.CausalSubstep
import Phase3_0247.CR56640a52MemoryDuration

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal.Substep
namespace CNNA.PaperETemporal.GateLedger

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "child" => Child (r248Arity o)

structure Gate where
  a : TreeN
  b : TreeN
  earlyA : Bool
  lateA : Bool
  earlyB : Bool
  lateB : Bool
  extraA : Bool
  extraB : Bool

def mark : TreeN → Bool
  | [] => false
  | _::_ => true

def bit (x : Bool) : TreeN := if x then u else o

def selected (w : TreeN → Quad) (k : TreeN) (e l : Bool) :=
  (e && mark (first w k).1) || (l && mark (second w k).1)

def left (g : Gate) := selected weight g.a g.earlyA g.lateA
def right (g : Gate) := selected counterWeight g.b g.earlyB g.lateB
def signals (g : Gate) := left g && right g
def observed (g : Gate) := (left g || g.extraA) && (right g || g.extraB)
def added (g : Gate) := !(signals g) && observed g
def different (g : Gate) := if g.a = g.b then false else true
def background (g : Gate) := g.extraA || g.extraB

def tally (f : Gate → Bool) : List Gate → TreeN
  | [] => o
  | g::gs => bit (f g) + tally f gs

private theorem quiet (w : TreeN → Quad) (k : TreeN) (e l : Bool)
    (h : (refined w k).1 = o) : selected w k e l = false := by
  change (first w k).1 + (second w k).1 = o at h
  unfold selected
  rw [TreeN.eq_zero_of_add_eq_zero_left h,TreeN.eq_zero_of_add_eq_zero_right h]
  change ((e && false) || (l && false)) = false
  rw [Bool.and_false,Bool.and_false]
  rfl

theorem same_block (j : child) (g : Gate) (h : g.a = g.b) : signals g = false := by
  unfold signals left right
  rw [← h]
  have aux : ∀ k, (refined weight k).1 = o ∨ (refined counterWeight k).1 = o := by
    intro k
    cases k with
    | nil =>
      have hz := regroup o
      rw [(startup j).2.1,(startup j).2.2.1,TreeN.zero_add] at hz
      exact Or.inl (TreeN.eq_zero_of_add_eq_zero_left hz.symm)
    | cons d n =>
      cases d
      change (refined weight (s n)).1 = o ∨ (refined counterWeight (s n)).1 = o
      rw [(native_refinement j (s n)).1,(native_refinement j (s n)).2]
      exact (pulse_pair j n).elim (fun e => Or.inr e.2) (fun e => Or.inl e.1)
  rcases aux g.a with t|t
  · rw [quiet _ _ _ _ t,Bool.false_and]
  · rw [quiet _ _ _ _ t,Bool.and_false]

private theorem mark_sum (w : TreeN → Quad) (k : TreeN) :
    selected w k true true = mark (refined w k).1 := by
  change ((true && mark (first w k).1) || (true && mark (second w k).1)) =
    mark ((first w k).1 + (second w k).1)
  cases (first w k).1 with
  | nil => rfl
  | cons d n =>
    cases d
    rfl

theorem full_gate (j : child) (k : TreeN) :
    bit (selected weight k true true) + bit (selected counterWeight k true true) = bit (mark k) := by
  rw [mark_sum,mark_sum]
  cases k with
  | nil =>
    have hz := regroup o
    rw [(startup j).2.1,(startup j).2.2.1,TreeN.zero_add] at hz
    change bit (mark (refined weight o).1) + bit (mark (refined counterWeight o).1) = _
    rw [TreeN.eq_zero_of_add_eq_zero_left hz.symm,TreeN.eq_zero_of_add_eq_zero_right hz.symm]
    rfl
  | cons d n =>
    cases d
    change bit (mark (refined weight (s n)).1) + bit (mark (refined counterWeight (s n)).1) = u
    rw [(native_refinement j (s n)).1,(native_refinement j (s n)).2]
    change bit (mark (pulse weight n)) + bit (mark (pulse counterWeight n)) = u
    rcases pulse_pair j n with t|t
    · rw [t.1,t.2]; rfl
    · rw [t.1,t.2]; rfl

private theorem point_split (g : Gate) :
    bit (observed g) = bit (signals g) + bit (added g) := by
  unfold added observed signals
  cases left g <;> cases right g <;> cases g.extraA <;> cases g.extraB <;> rfl

theorem triple_decomposition (gs : List Gate) :
    tally observed gs = tally signals gs + tally added gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [tally,tally,tally,ih,point_split,TreeN.add_assoc,TreeN.add_left_comm (bit (added g)),
      ← TreeN.add_assoc]

private theorem union_le {x y a b : TreeN} (h : L x y) (k : L a b) : L (x+a) (y+b) :=
  TreeN.le_trans (TreeN.add_le_add_right a h) (TreeN.add_le_add_left y k)

private theorem restrict (f g : Gate → Bool) (gs : List Gate)
    (h : ∀ a, a ∈ gs → f a = true → g a = true) : L (tally f gs) (tally g gs) := by
  induction gs with
  | nil => exact TreeN.le_refl _
  | cons a gs ih =>
    rw [tally,tally]
    refine union_le ?_ (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    cases hf : f a with
    | false => exact TreeN.zero_le _
    | true =>
      rw [h a (List.mem_cons_self ..) hf]
      exact TreeN.le_refl _

theorem signal_budget (j : child) (gs : List Gate) : L (tally signals gs) (tally different gs) := by
  apply restrict
  intro g _ hs
  unfold different
  by_cases h : g.a = g.b
  · rw [same_block j g h] at hs
    cases hs
  · rw [ite_eq_right h]

theorem background_budget (gs : List Gate) : L (tally added gs) (tally background gs) := by
  apply restrict
  intro g _ hs
  unfold added observed signals at hs
  unfold background
  cases ha : g.extraA <;> cases hb : g.extraB
  · rw [ha,hb,Bool.or_false,Bool.or_false] at hs
    cases ht : (left g && right g) <;> rw [ht] at hs <;> cases hs
  · rfl
  · rfl
  · rfl

theorem accidental_budget (j : child) (gs : List Gate) :
    L (tally observed gs) (tally different gs + tally background gs) := by
  rw [triple_decomposition]
  exact union_le (signal_budget j gs) (background_budget gs)

def Near (x y r : F) : Prop := x ≤ y+r ∧ y ≤ x+r

def Separated (t : TreeN → F) (radius : F) : Prop :=
  ∀ i k, TreeN.PathLT i k → t i + radius < t k

def InWindow (g : Gate) (t : TreeN → F) (eA eB wA wB : F) : Prop :=
  ∃ h x y : F,
    (left g = true → Near x (t g.a) eA ∧ Near x h wA) ∧
    (right g = true → Near y (t g.b) eB ∧ Near y h wB)

private theorem projected {x h t e w : F} (he : Near x t e) (hw : Near x h w) :
    Near t h (e+w) := by
  constructor
  · have hh := TreeR.le_trans he.2 (TreeR.add_le_add_right e hw.1)
    rwa [add_assoc,add_comm w e] at hh
  · have hh := TreeR.le_trans hw.2 (TreeR.add_le_add_right w he.1)
    rwa [add_assoc] at hh

private theorem close_sources {x y h a b : F} (hx : Near x h a) (hy : Near y h b) :
    y ≤ x + (a+b) := by
  have hh := TreeR.le_trans hy.1 (TreeR.add_le_add_right b hx.2)
  rwa [add_assoc] at hh

theorem unique_source (t : TreeN → F) (g : Gate) (eA eB wA wB : F)
    (ht : Separated t ((eA+wA)+(eB+wB))) (hw : InWindow g t eA eB wA wB)
    (hl : left g = true) (hr : right g = true) : g.a = g.b := by
  obtain ⟨h,x,y,a,b⟩ := hw
  have ha := projected (a hl).1 (a hl).2
  have hb := projected (b hr).1 (b hr).2
  rcases TreeN.lt_or_eq_or_gt g.a g.b with m|m|m
  · exact False.elim (TreeR.not_lt_of_le (close_sources ha hb) (ht g.a g.b m))
  · exact m
  · have hba := close_sources hb ha
    rw [add_comm (eB+wB) (eA+wA)] at hba
    exact False.elim (TreeR.not_lt_of_le hba (ht g.b g.a m))

theorem isolated (j : child) (t : TreeN → F) (g : Gate) (eA eB wA wB : F)
    (ht : Separated t ((eA+wA)+(eB+wB))) (hw : InWindow g t eA eB wA wB) :
    signals g = false := by
  cases hs : signals g with
  | false => rfl
  | true =>
    have h := (Bool.and_eq_true _ _).mp hs
    exact hs.symm.trans (same_block j g (unique_source t g eA eB wA wB ht hw h.1 h.2))

theorem gated_counts (j : child) (t : TreeN → F) (gs : List Gate) (eA eB wA wB : F)
    (ht : Separated t ((eA+wA)+(eB+wB))) (hw : ∀ g, g ∈ gs → InWindow g t eA eB wA wB) :
    tally signals gs = o ∧ L (tally observed gs) (tally background gs) := by
  have hz : tally signals gs = o := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [tally,isolated j t g eA eB wA wB ht (hw g (List.mem_cons_self ..)),
        ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))]
      rfl
  refine ⟨hz,?_⟩
  rw [triple_decomposition,hz,TreeN.zero_add]
  exact background_budget gs

theorem clock_separation (step radius : F) (hp : 𝟘 < step) (hr : radius < step) :
    Separated (MemoryDuration.elapsed step) radius := by
  intro i k h
  have h0 := TreeR.add_lt_add_right (MemoryDuration.elapsed step i) hr
  rw [add_comm radius,← MemoryDuration.step] at h0
  rcases TreeN.lt_or_eq_or_gt (s i) k with h1|h1|h1
  · exact TreeR.lt_trans h0 (MemoryDuration.increasing step hp h1)
  · rwa [← h1]
  · exact False.elim (TreeN.not_lt_of_le (TreeN.succ_le_of_lt h) h1)

theorem delay_calibration (x t e d : F) :
    Near (x+d) (t+d) e ↔ Near x t e := by
  unfold Near
  rw [add_right_comm t d e,add_right_comm x d e]
  constructor
  · intro h
    have hu := TreeR.add_le_add_right (-d) h.1
    have hv := TreeR.add_le_add_right (-d) h.2
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hu hv
    exact ⟨hu,hv⟩
  · intro h
    exact ⟨TreeR.add_le_add_right _ h.1,TreeR.add_le_add_right _ h.2⟩

def chance (q : F) (x : Bool) : F := if x then 𝟙 else q

def total (f : Gate → F) : List Gate → F
  | [] => 𝟘
  | g::gs => f g + total f gs

def massA (q : F) (gs : List Gate) := total (fun g => chance q (left g)) gs
def massB (q : F) (gs : List Gate) := total (fun g => chance q (right g)) gs
def massAB (a b : F) (gs : List Gate) :=
  total (fun g => chance a (left g) * chance b (right g)) gs
def massH (gs : List Gate) := total (fun _ => 𝟙) gs
def asReal (n : TreeN) : F := ofQ (natCast n)

private theorem add_total (f g : Gate → F) (gs : List Gate) :
    total (fun x => f x + g x) gs = total f gs + total g gs := by
  induction gs with
  | nil => exact (zero_add _).symm
  | cons a gs ih =>
    rw [total,total,total,ih,add_add_add_comm]

private theorem scale_total (a : F) (f : Gate → F) (gs : List Gate) :
    total (fun x => a * f x) gs = a * total f gs := by
  induction gs with
  | nil => exact (mul_zero _).symm
  | cons g gs ih => rw [total,total,ih,left_distrib]

theorem total_tally (f : Gate → Bool) (gs : List Gate) :
    total (fun g => chance 𝟘 (f g)) gs = asReal (tally f gs) := by
  have h (x : Bool) : chance 𝟘 x = asReal (bit x) := by
    cases x with
    | true =>
      change 𝟙 = ofQ (natCast u)
      rw [natCast_one,ofQ_one]
    | false =>
      change 𝟘 = ofQ (𝟘 : Q)
      rw [ofQ_zero]
  induction gs with
  | nil => exact ofQ_zero.symm
  | cons a gs ih =>
    rw [total,tally,h,ih]
    unfold asReal
    rw [natCast_add,ofQ_add]

theorem herald_mass (gs : List Gate) :
    massH gs = asReal (tally (fun _ => true) gs) := total_tally (fun _ => true) gs

private theorem local_noise (a b : F) (x y : Bool) :
    chance a x * chance b y + (a*b)*𝟙 = b*chance a x + a*chance b y +
    ((𝟙+ -a)*(𝟙+ -b))*chance 𝟘 (x && y) := by
  rw [mul_one]
  cases x <;> cases y
  · change a*b+a*b = b*a+a*b+_*𝟘
    rw [mul_zero,add_zero,mul_comm b a]
  · change a*𝟙+a*b = b*a+a*𝟙+_*𝟘
    rw [mul_zero,add_zero,mul_one,mul_comm b a,add_comm]
  · change 𝟙*b+a*b = b*𝟙+a*b+_*𝟘
    rw [mul_zero,add_zero,mul_one,one_mul]
  · change 𝟙*𝟙+a*b = b*𝟙+a*𝟙+((𝟙+ -a)*(𝟙+ -b))*𝟙
    let A := PE.var o
    let B := PE.var u
    let E := PE.one
    exact polyCheck_sound (lookup [a,b]) (show polyCheck (E*E+A*B)
      (B*E+A*E+((E + -A)*(E + -B))*E) = true from by decide +kernel)

theorem accidental_identity (a b : F) (gs : List Gate) :
    massAB a b gs + (a*b)*massH gs =
    b*massA a gs + a*massB b gs + ((𝟙+ -a)*(𝟙+ -b))*asReal (tally signals gs) := by
  unfold massAB massA massB massH
  rw [← total_tally,← scale_total,← scale_total,← scale_total,← scale_total,
    ← add_total,← add_total,← add_total]
  exact congrArg (fun f => total f gs)
    (funext fun g => local_noise a b (left g) (right g))

theorem isolated_noise (j : child) (t : TreeN → F) (gs : List Gate) (eA eB wA wB : F)
    (ht : Separated t ((eA+wA)+(eB+wB))) (hw : ∀ g, g ∈ gs → InWindow g t eA eB wA wB)
    (a b : F) :
    massAB a b gs + (a*b)*massH gs = b*massA a gs + a*massB b gs := by
  rw [accidental_identity,(gated_counts j t gs eA eB wA wB ht hw).1,
    show asReal o = 𝟘 from ofQ_zero,mul_zero,add_zero]

theorem tight_pair (j : child) (g : Gate) (t : TreeN → F) (eA eB wA wB : F)
    (hw : InWindow g t eA eB wA wB) (hf : signals g = true) :
    g.a ≠ g.b ∧ Near (t g.a) (t g.b) ((eA+wA)+(eB+wB)) := by
  obtain ⟨h,x,y,a,b⟩ := hw
  obtain ⟨hl,hr⟩ := (Bool.and_eq_true _ _).mp hf
  have ha := projected (a hl).1 (a hl).2
  have hb := projected (b hr).1 (b hr).2
  refine ⟨?_,?_,close_sources ha hb⟩
  · intro he
    rw [same_block j g he] at hf
    cases hf
  · rw [add_comm (eA+wA) (eB+wB)]
    exact close_sources hb ha

theorem finite_overlap_budget (j : child) (t : TreeN → F) (gs : List Gate)
    (eA eB wA wB : F) (hw : ∀ g, g ∈ gs → InWindow g t eA eB wA wB)
    (risk : Gate → Bool) (hc : ∀ g, g ∈ gs → g.a ≠ g.b →
      Near (t g.a) (t g.b) ((eA+wA)+(eB+wB)) → risk g = true) :
    L (tally observed gs) (tally risk gs + tally background gs) := by
  rw [triple_decomposition]
  refine union_le (restrict signals risk gs ?_) (background_budget gs)
  intro g h sgn
  have hp := tight_pair j g t eA eB wA wB (hw g h) sgn
  exact hc g h hp.1 hp.2

end CNNA.PaperETemporal.GateLedger
