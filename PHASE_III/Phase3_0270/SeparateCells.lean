import Phase3_0270.Calibration

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

local notation "C" => r173RotationCoord

def Cell (T W : F) (m : TreeN) : Prop :=
  num m*T ≤ W ∧ W < num (s m)*T

theorem successor (m : TreeN) : num (s m) = num m + 𝟙 := by
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

theorem cell_iff (T W : F) (m : TreeN) :
    Cell T W m ↔ Spec T W m (W + -(num m*T)) := by
  unfold Cell
  rw [successor,right_distrib,one_mul]
  constructor
  · intro h
    have hl := TreeR.add_le_add_right (-(num m*T)) h.1
    have hu := TreeR.add_lt_add_right (-(num m*T)) h.2
    rw [add_neg_cancel] at hl
    rw [add_right_comm,add_neg_cancel,zero_add] at hu
    exact ⟨by rw [add_left_comm,add_neg_cancel,add_zero],hl,hu⟩
  · intro h
    have hl := TreeR.add_le_add_left (num m*T) h.2.1
    rw [add_zero,h.1] at hl
    have hu := TreeR.add_lt_add_right (num m*T) h.2.2
    rw [add_assoc,neg_add_cancel,add_zero,add_comm T] at hu
    exact ⟨hl,hu⟩

theorem of_spec {T W r : F} {m : TreeN} (h : Spec T W m r) : Cell T W m := by
  apply (cell_iff _ _ _).mpr
  rw [← h.1,add_right_comm,add_neg_cancel,zero_add]
  exact ⟨rfl,h.2⟩

def ContactCells (q : C) (scale : Bool → F) (n : TreeN) : Prop :=
  ∀ k, L k (s n) → ∀ i e, Cell (scale i) (crossing q i e k) (book i e k).1

theorem contact_unique {q : C} {scale : Bool → F} {n : TreeN}
    (h : ContactCells q scale n) (hp : ∀ i, 𝟘 < scale i)
    (k : TreeN) (hk : L k (s n)) (i e : Bool) (m : TreeN) :
    Cell (scale i) (crossing q i e k) m ↔ m = (book i e k).1 := by
  exact ⟨fun hm => (unique (hp i) ((cell_iff _ _ _).mp hm)
    ((cell_iff _ _ _).mp (h k hk i e))).1,fun he => he ▸ h k hk i e⟩

theorem scale_cell {x : TreeN → C} (h : tends x ideal)
    {t : TreeN → F} (ht : ConvergesTo t 𝟙) (i e : Bool) (n : TreeN) :
    ∃ k, ∀ j, L k j → Cell (t j) (crossing (x j) i e n) (book i e n).1 := by
  let m := (book i e n).1
  let r := eval (book i e n).2
  have ha : ConvergesTo (fun j => crossing (x j) i e n) (crossing ideal i e n) := by
    cases e
    · exact acc_limit h i (s n)
    · exact TreeR.converges_add (acc_limit h i n) (TreeR.converges_mul
        (omegaRealConverges_constant (ofQ earlyQ)) (deposit_limit h i n))
  have hr := TreeR.converges_add ha (TreeR.converges_neg
    (TreeR.converges_mul (omegaRealConverges_constant (num m)) ht))
  have hl : num m + r = crossing ideal i e n := by
    rw [crossing_input]
    exact ledger i e n
  rw [mul_one,← hl,add_right_comm,add_neg_cancel,zero_add] at hr
  have hu := TreeR.converges_add ht (TreeR.converges_neg hr)
  have hs := contact_interior apparatus.out i e n
  obtain ⟨a,ha⟩ := positive_eventually hr hs.1
  have hd := TreeR.add_lt_add_right (-r) hs.2
  change r + -r < 𝟙 + -r at hd
  rw [add_neg_cancel] at hd
  obtain ⟨b,hb⟩ := positive_eventually hu hd
  refine ⟨TreeN.maxN a b,?_⟩
  intro j hj
  let w := crossing (x j) i e n
  have low := ha j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj)
  have high := TreeR.add_lt_add_right (w + -(num m*t j))
    (hb j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj))
  change 𝟘 + (w + -(num m*t j)) < t j + -(w + -(num m*t j)) + (w + -(num m*t j)) at high
  rw [zero_add,add_assoc (t j),neg_add_cancel,add_zero] at high
  exact (cell_iff _ _ _).mpr ⟨by rw [add_left_comm,add_neg_cancel,add_zero],
    TreeR.le_of_lt low,high⟩

theorem two_thresholds {x : TreeN → C} (h : tends x ideal)
    {t : TreeN → Bool → F} (ht : ∀ i, ConvergesTo (fun j => t j i) 𝟙) (n : TreeN) :
    ∃ K, ∀ j, L K j → ContactCells (x j) (t j) n := by
  let f := fun (i e : Bool) (k K : TreeN) => ∀ j, L K j →
    Cell (t j i) (crossing (x j) i e k) (book i e k).1
  obtain ⟨a,ha⟩ := common_precision f
    (fun _ _ _ _ _ hl hw j hj => hw j (TreeN.le_trans hl hj))
    (fun i e k => scale_cell h (ht i) i e k) (s n)
  exact ⟨a,fun j hj k hk i e => ha k hk i e j hj⟩

def firstScale (q : C) (i : Bool) := deposit i q + deposit i q

theorem first_limit {x : TreeN → C} (h : tends x ideal) (i : Bool) :
    ConvergesTo (fun j => firstScale (x j) i) 𝟙 := by
  have hg := deposit_limit h i o
  have he : deposit i (turn ideal o) = H := by
    rw [turn_zero,deposit]
    cases i
    · change H*(𝟙*𝟙) = H
      rw [one_mul,mul_one]
    · change H*((-𝟙)*(-𝟙)) = H
      rw [neg_mul,mul_neg (𝟙 : F),neg_neg,one_mul,mul_one]
  rw [he] at hg
  have hh := TreeR.converges_add hg hg
  rw [c109_half_double] at hh
  have heq : (fun j => firstScale (x j) i) =
      fun j => deposit i (turn (x j) o) + deposit i (turn (x j) o) := by
    funext j
    rw [turn_zero,firstScale]
  rwa [heq]

theorem separate_local (p : OmegaNode o) (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ j, L K j → Instrument p (launch p w j) n ∧
      ContactCells (launch p w j) (firstScale (launch p w j)) n := by
  have h := launch_limit p w hw
  obtain ⟨a,ha⟩ := two_thresholds h (t := fun j => firstScale (launch p w j)) (first_limit h) n
  obtain ⟨b,hb⟩ := long_instrument p w hw n
  exact ⟨TreeN.maxN a b,fun j hj => ⟨hb j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj),
    ha j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj)⟩⟩

end CNNA.PaperECalibration
