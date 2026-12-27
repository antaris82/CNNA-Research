import Phase3_0270.GainLaw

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

open CNNA.PaperEContact
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u


def sweep (p : N) (q : C) (i e : Bool) (k n : TreeN) :=
  cash p (boost q n) i e k

def Envelope (T : F) (W : TreeN → F) (m : TreeN) : Prop :=
  ∃ (A : TreeN → TreeN) (R : F), A o=m ∧ ∀ n,
    num (A n)*T ≤ W n ∧ W n ≤ num (A n)*T+R ∧
    L (s (A (s n))) (quadN (s (A n)))

def power : TreeN → TreeN
  | [] => u
  | _::n => quadN (power n)

theorem power_bound (n : TreeN) : L (s n) (power n) := by
  induction n with
  | nil => exact TreeN.le_refl _
  | cons d n ih =>
    cases d
    change L (s (s n)) (quadN (power n))
    have hu := TreeN.le_trans (show L u (s n) from TreeN.PathLE.succ_le _ _ (TreeN.zero_le n)) ih
    rw [← TreeN.add_one]
    exact TreeN.le_trans (TreeN.le_trans (TreeN.add_le_add_right u ih)
      (TreeN.add_le_add_left _ hu)) (TreeN.le_add _ _)

private theorem qmul (k : TreeN) (x : F) : num (quadN k)*x = quadR (num k*x) := by
  rw [cast_quad,quadR,quadR,right_distrib,right_distrib]

private theorem qle {a b : F} (h : a ≤ b) : quadR a ≤ quadR b :=
  TreeR.add_le_add (TreeR.add_le_add h h) (TreeR.add_le_add h h)

private theorem qlt {a b : F} (h : a < b) : quadR a < quadR b :=
  pluslt (pluslt h (TreeR.le_of_lt h)) (TreeR.add_le_add (TreeR.le_of_lt h) (TreeR.le_of_lt h))

private theorem price_le {T : F} (hp : 𝟘<T) {a b : TreeN} (h : L a b) :
    num a*T ≤ num b*T := by
  rw [mul_comm,mul_comm (num b)]
  exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) (cast_le h)

theorem envelope_bound {T : F} {W : TreeN → F} {m : TreeN}
    (hp : 𝟘<T) (hw : ∀ n, W (s n) = quadR (W n)) (h : Envelope T W m) :
    num m*T ≤ W o ∧ W o ≤ num (s m)*T := by
  obtain ⟨A,R,ho,hr⟩ := h
  refine ⟨by rw [← ho]; exact (hr o).1,?_⟩
  have cap (n : TreeN) : num (s (A n))*T ≤ num (power n)*(num (s m)*T) := by
    induction n with
    | nil =>
      change num (s (A o))*T ≤ num u*(num (s m)*T)
      rw [ho,TreeR.natR_one,one_mul]
      exact TreeR.le_refl _
    | cons d n ih =>
      cases d
      change num (s (A (s n)))*T ≤ num (quadN (power n))*(num (s m)*T)
      apply TreeR.le_trans (price_le hp (hr n).2.2)
      rw [qmul,qmul]
      exact qle ih
  have val (n : TreeN) : W n = num (power n)*W o := by
    induction n with
    | nil =>
      change W o = num u*W o
      rw [TreeR.natR_one,one_mul]
    | cons d n ih =>
      cases d
      change W (s n) = num (quadN (power n))*W o
      rw [hw,ih,qmul]
  apply TreeR.le_of_not_lt
  intro hv
  have hd := ltgap.mpr hv
  apply TreeR.not_lt_of_le (slope (T:=R) ?_) hd
  intro n
  have hco := TreeR.le_trans (price_le hp (TreeN.le_succ (A n))) (cap n)
  have hh := TreeR.le_trans (hr n).2.1 (TreeR.add_le_add_right R hco)
  rw [val,add_comm _ R] at hh
  have hx := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd)
    (cast_le (TreeN.le_trans (TreeN.le_succ n) (power_bound n)))
  rw [mul_comm,mul_comm _ (num (power n))] at hx
  apply TreeR.le_trans hx
  rw [left_distrib,mul_neg]
  exact suble.mpr hh

theorem envelope_exists {T : F} {W : TreeN → F} {A : TreeN → TreeN}
    (hp : 𝟘<T) (hw : ∀ n, W (s n) = quadR (W n))
    (h : ∀ n, Cell T (W n) (A n)) : Envelope T W (A o) := by
  refine ⟨A,T,rfl,fun n => ⟨(h n).1,?_,?_⟩⟩
  · have hh := (h n).2
    rw [successor,right_distrib,one_mul] at hh
    exact TreeR.le_of_lt hh
  · apply TreeN.succ_le_of_lt
    apply (TreeN.le_or_lt _ _).resolve_left
    intro he
    have hh := TreeR.le_trans (price_le hp he) (h (s n)).1
    rw [qmul,hw] at hh
    exact TreeR.not_lt_of_le hh (qlt (h n).2)

theorem amplitude (p : N) (q : C) (i e : Bool) (k n : TreeN) :
    sweep p q i e k (s n) = quadR (sweep p q i e k n) :=
  cash_gain _ _ _ _ _

theorem multiplied (p : N) (q : C) (i e : Bool) (k n : TreeN) :
    sweep p q i e k n = (G+G)*(num (power n)*crossing q i e k) := by
  induction n with
  | nil =>
    change cash p q i e k = (G+G)*(num u*crossing q i e k)
    rw [cash_eq,TreeR.natR_one,one_mul]
  | cons d n ih =>
    cases d
    change sweep p q i e k (s n) = (G+G)*(num (quadN (power n))*crossing q i e k)
    rw [amplitude,ih,qmul,quadR,quadR,left_distrib (G+G),left_distrib (G+G)]

private theorem gain_pos : 𝟘<G+G := CNNA.Elastic.sum_pos site_gain.2 site_gain.2

private theorem scale_cell_up {m : TreeN} {x : F} (h : Cell 𝟙 x m) :
    Cell (G+G) ((G+G)*x) m := by
  have ha := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt gain_pos) h.1
  have hb := TreeR.mul_lt_mul_of_pos_left gain_pos h.2
  rw [mul_one,mul_comm (G+G) (num m)] at ha
  rw [mul_one,mul_comm (G+G) (num (s m))] at hb
  exact ⟨ha,hb⟩

theorem sweep_output (p : N) (i e : Bool) (k m : TreeN) :
    Envelope (G+G) (sweep p ideal i e k) m ↔ m=(book i e k).1 := by
  obtain ⟨hl,hu⟩ := ideal_interior i e k
  let j := (book i e k).1
  have hf : Cell (G+G) (sweep p ideal i e k o) j := by
    change Cell (G+G) (cash p ideal i e k) j
    rw [cash_eq]
    exact scale_cell_up hl
  constructor
  · intro hm
    obtain ⟨ha,hb⟩ := envelope_bound gain_pos (amplitude p ideal i e k) hm
    have hh := TreeR.mul_lt_mul_of_pos_left gain_pos hu
    rw [mul_one,mul_comm (G+G),← cash_eq p] at hh
    apply TreeN.le_antisymm
    · apply TreeN.le_of_not_lt
      intro hx
      exact TreeR.not_lt_of_le (TreeR.le_trans (price_le gain_pos (TreeN.succ_le_of_lt hx)) ha) hf.2
    · apply TreeN.le_of_not_lt
      intro hx
      exact TreeR.not_lt_of_le (TreeR.le_trans hb (price_le gain_pos (TreeN.succ_le_of_lt hx))) hh
  · intro hm
    let A := fun n => repeats (input i e k) j (power n)
    have hc (n : TreeN) : Cell (G+G) (sweep p ideal i e k n) (A n) := by
      rw [multiplied,crossing_input]
      rw [crossing_input] at hl
      exact scale_cell_up (quad_cells _ _ hl _)
    have hz : A o=j := (LocalGate.unique gain_pos ((cell_iff _ _ _).mp (hc o))
      ((cell_iff _ _ _).mp hf)).1
    rw [hm,← show A o=(book i e k).1 from hz]
    exact envelope_exists gain_pos (amplitude p ideal i e k) hc

theorem sweep_forbids_delay (p : N) :
    ¬Envelope (G+G) (sweep p ideal false true (s TreeN.two)) (pick false (s TreeN.two)) :=
  fun h => delay_fails p ((contact_output _ _ _ _ _).mpr ((sweep_output _ _ _ _ _).mp h))

end CNNA.PaperECalibration
