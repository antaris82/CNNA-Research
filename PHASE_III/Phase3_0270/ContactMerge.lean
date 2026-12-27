import Phase3_0270.ContactDynamics
import Phase3_0270.Drift

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
open CNNA.PaperECalibration
namespace CNNA.PaperEContact

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "three" => (s TreeN.two)

def Repeatable (T W : F) (m : TreeN) : Prop :=
  ∃ (A : TreeN → TreeN) (R : F), A o = o ∧ A u = m ∧ ∀ n,
    num (A n)*T ≤ num n*W ∧ num n*W ≤ num (A n)*T + R ∧
    L (A (s n)) (A n + s m)

theorem closed_band {T W : F} {m : TreeN} (hp : 𝟘 < T) (h : Repeatable T W m) :
    num m*T ≤ W ∧ W ≤ num (s m)*T := by
  obtain ⟨A,R,hz,ho,hr⟩ := h
  have hc (n : TreeN) : num (A n) ≤ num n*num (s m) := by
    induction n with
    | nil =>
      change num (A o) ≤ num o * _
      rw [hz,show num o = 𝟘 from rfl,zero_mul]
      exact TreeR.le_refl _
    | cons d n ih =>
      cases d
      change num (A (s n)) ≤ num (s n)*_
      apply TreeR.le_trans (cast_le (hr n).2.2)
      rw [TreeR.natR_add,successor n,right_distrib,one_mul]
      exact TreeR.add_le_add_right _ ih
  have hl := (hr u).1
  rw [ho,TreeR.natR_one,one_mul] at hl
  refine ⟨hl,?_⟩
  have hs : W + -(num (s m)*T) ≤ 𝟘 := by
    apply slope (T := R)
    intro n
    have hg := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) (hc n)
    rw [mul_comm T,mul_comm T,mul_assoc (num n)] at hg
    have hy := TreeR.le_trans (hr n).2.1 (TreeR.add_le_add_right R hg)
    rw [left_distrib,mul_neg,suble,add_comm R]
    exact hy
  rwa [suble,zero_add] at hs

private theorem scale_counts {T : F} (hp : 𝟘 < T) {m n : TreeN} (h : L m n) :
    num m*T ≤ num n*T := by
  rw [mul_comm _ T,mul_comm (num n)]
  exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) (cast_le h)

theorem merge_unique {T W : F} {m j : TreeN} (hp : 𝟘 < T)
    (h : Repeatable T W m) (hj : Cell T W j) (hi : num j*T < W) : m = j := by
  obtain ⟨hl,hu⟩ := closed_band hp h
  apply TreeN.le_antisymm
  · apply TreeN.le_of_not_lt
    intro ht
    exact TreeR.not_lt_of_le (TreeR.le_trans (scale_counts hp (TreeN.succ_le_of_lt ht)) hl) hj.2
  · apply TreeN.le_of_not_lt
    intro ht
    exact TreeR.not_lt_of_le (TreeR.le_trans hu (scale_counts hp (TreeN.succ_le_of_lt ht))) hi

theorem merge_of_cells {T W : F} (hp : 𝟘 < T) {A : TreeN → TreeN}
    (h : ∀ n, Cell T (num n*W) (A n)) : Repeatable T W (A u) := by
  have hz : Cell T (num o*W) o := by
    rw [show num o = 𝟘 from rfl,zero_mul]
    change 𝟘*T ≤ 𝟘 ∧ 𝟘 < num u*T
    rw [zero_mul,TreeR.natR_one,one_mul]
    exact ⟨TreeR.le_refl _,hp⟩
  refine ⟨A,T,(LocalGate.unique hp ((cell_iff _ _ _).mp (h o))
    ((cell_iff _ _ _).mp hz)).1,rfl,?_⟩
  intro n
  have hb := (h n).2
  have hc := (h u).2
  rw [TreeR.natR_one,one_mul] at hc
  refine ⟨(h n).1,?_,?_⟩
  · rw [successor,right_distrib,one_mul] at hb
    exact TreeR.le_of_lt hb
  · apply TreeN.le_of_not_lt
    intro ht
    have hs := TreeR.le_trans (scale_counts hp (TreeN.succ_le_of_lt ht)) (h (s n)).1
    rw [← TreeN.succ_add,TreeR.natR_add,right_distrib,successor n,right_distrib (num n),one_mul] at hs
    exact TreeR.not_lt_of_le hs (pluslt hb (TreeR.le_of_lt hc))

def repeats (z : Quad) (k n : TreeN) : TreeN :=
  select (portion (natCast n) z) (n*s k)

theorem quad_cells (z : Quad) (k : TreeN) (h : Cell 𝟙 (eval z) k) (n : TreeN) :
    Cell 𝟙 (num n*eval z) (repeats z k n) := by
  have he : eval (portion (natCast n) z) = num n*eval z := portion_eval _ _
  have hn : 𝟘 ≤ num n := cast_le (TreeN.zero_le n)
  have hk : 𝟘 ≤ num k := cast_le (TreeN.zero_le k)
  have hw := h.1
  have hu := h.2
  rw [mul_one] at hw hu
  have hl := r84C_mul_nonneg hn (TreeR.le_trans hk hw)
  have hh := TreeR.mul_le_mul_of_nonneg_left hn (TreeR.le_of_lt hu)
  rw [← TreeR.natR_mul] at hh
  have ht := TreeR.lt_of_le_of_lt hh (ofQ_lt_ofQ (TOField.natCast_lt (TreeN.lt_succ_self _)))
  rw [← he] at hl ht
  have hg := (maximal_iff _ _).mp (selected _ _ hl ht)
  rw [← he]
  apply of_spec (r := eval (gap (portion (natCast n) z) (repeats z k n)))
  rw [LocalGate.Spec,mul_one]
  exact hg

theorem quad_repeat (z : Quad) (k : TreeN) (h : Cell 𝟙 (eval z) k) :
    Repeatable 𝟙 (eval z) k := by
  have hc := quad_cells z k h u
  rw [TreeR.natR_one,one_mul] at hc
  have he := (LocalGate.unique TreeR.zero_lt_one
    ((cell_iff _ _ _).mp hc) ((cell_iff _ _ _).mp h)).1
  rw [← he]
  exact merge_of_cells TreeR.zero_lt_one (quad_cells z k h)

theorem ideal_interior (i e : Bool) (k : TreeN) :
    Cell 𝟙 (crossing ideal i e k) (book i e k).1 ∧ num (book i e k).1*𝟙 < crossing ideal i e k := by
  obtain ⟨hl,hu⟩ := contact_interior apparatus.out i e k
  rw [crossing_input,mul_one]
  refine ⟨of_spec (r := eval (book i e k).2) ?_,?_⟩
  · rw [LocalGate.Spec,mul_one]
    exact ⟨ledger i e k,TreeR.le_of_lt hl,hu⟩
  · have hh := TreeR.add_lt_add_right (num (book i e k).1) hl
    have he : num (book i e k).1 + eval (book i e k).2 = eval (input i e k) := ledger i e k
    rwa [zero_add,add_comm (eval _),he] at hh

theorem ideal_repeat (i e : Bool) (k m : TreeN) :
    Repeatable 𝟙 (crossing ideal i e k) m ↔ m = (book i e k).1 := by
  obtain ⟨hc,hi⟩ := ideal_interior i e k
  refine ⟨fun h => merge_unique TreeR.zero_lt_one h hc hi,?_⟩
  intro he
  rw [he,crossing_input]
  rw [crossing_input] at hc
  exact quad_repeat _ _ hc

local notation "G" => ffDRPRecordGain apparatus u

def cash (p : N) (q : C) (i e : Bool) (k : TreeN) :=
  (G+G)*acc i q k + energy p q i true k + (if e then 𝟘 else energy p q i false k)

theorem cash_eq (p : N) (q : C) (i e : Bool) (k : TreeN) :
    cash p q i e k = (G+G)*crossing q i e k := by
  rw [cash,binding,binding,← left_distrib]
  cases e
  · change (G+G)*earlyInput q i k + (G+G)*part q i false k = (G+G)*acc i q (s k)
    rw [whole,left_distrib]
  · change (G+G)*earlyInput q i k + 𝟘 = (G+G)*earlyInput q i k
    rw [add_zero]

theorem reprice {T W d : F} {m : TreeN} (hd : 𝟘 < d) (h : Repeatable T W m) :
    Repeatable (d*T) (d*W) m := by
  obtain ⟨A,R,hz,ho,hr⟩ := h
  refine ⟨A,d*R,hz,ho,?_⟩
  intro n
  obtain ⟨hl,hu,hs⟩ := hr n
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) hl
  have hg := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) hu
  rw [mul_left_comm d,mul_left_comm d (num n)] at hh
  rw [left_distrib,mul_left_comm d (num (A n)),mul_left_comm d (num n)] at hg
  exact ⟨hh,hg,hs⟩

theorem reprice_iff {T W d : F} {m : TreeN} (hd : 𝟘 < d) :
    Repeatable (d*T) (d*W) m ↔ Repeatable T W m := by
  refine ⟨?_,reprice hd⟩
  intro h
  obtain ⟨a,ha⟩ := TreeR.exists_inv_of_apart (Or.inr hd : RApart d 𝟘)
  rw [mul_comm] at ha
  have hp : 𝟘 < a := c109_pos_of_mul_pos hd (by rw [ha]; exact TreeR.zero_lt_one)
  have hg := reprice hp h
  rwa [← mul_assoc,← mul_assoc,ha,one_mul,one_mul] at hg

theorem contact_price (p : N) (q : C) (i e : Bool) (k m : TreeN) (T : F) :
    Repeatable ((G+G)*T) (cash p q i e k) m ↔ Repeatable T (crossing q i e k) m := by
  rw [cash_eq]
  exact reprice_iff (CNNA.Elastic.sum_pos site_gain.2 site_gain.2)

theorem contact_output (p : N) (i e : Bool) (k m : TreeN) :
    Repeatable ((G+G)*capacity ideal) (cash p ideal i e k) m ↔ m = (book i e k).1 := by
  rw [contact_price,ideal_unit,ideal_repeat]

theorem delay_fails (p : N) :
    ¬Repeatable ((G+G)*capacity ideal) (cash p ideal false true three) (pick false three) := by
  intro hd
  have he := (contact_output p false true three _).mp hd
  obtain ⟨r,h⟩ := ideal_midpoint false three
  have hm := h.1
  rw [← he,earlyInput,← identity ideal false three,add_assoc] at hm
  have hr := h.2.2
  rw [add_left_cancel hm] at hr
  exact TreeR.not_lt_of_le first_contact hr

private theorem scale_interior {x : TreeN → C} (h : tends x ideal)
    {t : TreeN → F} (ht : ConvergesTo t 𝟙) (i e : Bool) (k : TreeN) :
    ∃ K, ∀ j, L K j → 𝟘 < t j ∧
      num (book i e k).1*t j < crossing (x j) i e k := by
  have hc : ConvergesTo (fun j => crossing (x j) i e k) (crossing ideal i e k) := by
    cases e
    · exact acc_limit h i (s k)
    · exact TreeR.converges_add (acc_limit h i k) (TreeR.converges_mul
        (omegaRealConverges_constant (ofQ earlyQ)) (deposit_limit h i k))
  have hr := TreeR.converges_add hc (TreeR.converges_neg
    (TreeR.converges_mul (omegaRealConverges_constant (num (book i e k).1)) ht))
  obtain ⟨a,ha⟩ := positive_eventually ht TreeR.zero_lt_one
  obtain ⟨b,hb⟩ := positive_eventually hr (ltgap.mpr (ideal_interior i e k).2)
  exact ⟨TreeN.maxN a b,fun j hj => ⟨ha j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj),
    ltgap.mp (hb j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj))⟩⟩

theorem finite_output (p : N) {x : TreeN → C} (h : tends x ideal)
    {t : TreeN → Bool → F} (ht : ∀ i, ConvergesTo (fun j => t j i) 𝟙) (n : TreeN) :
    ∃ K, ∀ j, L K j → ∀ k, L k (s n) → ∀ i e m,
      Repeatable ((G+G)*t j i) (cash p (x j) i e k) m → m = (book i e k).1 := by
  let f := fun (i e : Bool) (k K : TreeN) => ∀ j, L K j →
    𝟘 < t j i ∧ num (book i e k).1*t j i < crossing (x j) i e k
  obtain ⟨a,ha⟩ := common_precision f
    (fun _ _ _ _ _ hl hw j hj => hw j (TreeN.le_trans hl hj))
    (fun i e k => scale_interior h (ht i) i e k) (s n)
  obtain ⟨b,hb⟩ := two_thresholds h ht n
  refine ⟨TreeN.maxN a b,?_⟩
  intro j hj k hk i e m hm
  obtain ⟨hp,hi⟩ := ha k hk i e j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj)
  have hc := hb j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj) k hk i e
  exact merge_unique hp ((contact_price _ _ _ _ _ _ _).mp hm) hc hi

theorem local_born_output (p : N) (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ j, L K j → ∀ k, L k (s n) → ∀ i e m,
      Repeatable ((G+G)*firstScale (launch p w j) i) (cash p (launch p w j) i e k) m →
        m = (book i e k).1 := by
  have hl := launch_limit p w hw
  exact finite_output p hl (t := fun j => firstScale (launch p w j)) (first_limit hl) n

private def previous : TreeN → TreeN
  | [] => o
  | _::n => n

theorem boundary (T : F) (hp : 𝟘 < T) : Repeatable T T o ∧ Repeatable T T u := by
  constructor
  · refine ⟨previous,T,rfl,rfl,?_⟩
    intro n
    cases n with
    | nil =>
      change num o*T ≤ num o*T ∧ num o*T ≤ num o*T + T ∧ L o (o + s o)
      refine ⟨TreeR.le_refl _,?_,TreeN.zero_le _⟩
      have hh := TreeR.add_le_add_left (num o*T) (TreeR.le_of_lt hp)
      rwa [add_zero] at hh
    | cons d n =>
      cases d
      change num n*T ≤ num (s n)*T ∧ num (s n)*T ≤ num n*T + T ∧ L (s n) (n + u)
      rw [successor,right_distrib,one_mul,TreeN.add_one]
      refine ⟨?_,TreeR.le_refl _,TreeN.le_refl _⟩
      have hh := TreeR.add_le_add_left (num n*T) (TreeR.le_of_lt hp)
      rwa [add_zero] at hh
  · refine ⟨fun n => n,𝟘,rfl,rfl,?_⟩
    intro n
    rw [add_zero,← TreeN.add_one]
    exact ⟨TreeR.le_refl _,TreeR.le_refl _,TreeN.add_le_add_left n (TreeN.le_succ _)⟩

end CNNA.PaperEContact
