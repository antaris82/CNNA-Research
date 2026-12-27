import Phase3_0270.Drift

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


def Priced (i : Bool) (T : F) (A : TreeN → TreeN) : Prop :=
  ∀ n, Cell T (acc i ideal n) (A n)

theorem to_meter {i : Bool} {A : TreeN → TreeN} {X : F}
    (hx : 𝟘 < X) (h : Priced i X A) : ∃ a : F, 𝟘 < a ∧ X*a = 𝟙 ∧ Meter i a A := by
  obtain ⟨a,ha⟩ := TreeR.exists_inv_of_apart (Or.inr hx : RApart X 𝟘)
  have hp : 𝟘 < a := c109_pos_of_mul_pos hx (by rw [mul_comm,ha]; exact TreeR.zero_lt_one)
  refine ⟨a,hp,ha,?_⟩
  intro n
  have he (k : TreeN) : a*(num k*X) = num k := by
    rw [mul_left_comm,mul_comm a X,ha,mul_one]
  have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) (h n).1
  have hu := TreeR.mul_lt_mul_of_pos_left hp (h n).2
  rw [he] at hl
  rw [he,successor] at hu
  exact ⟨hl,hu⟩

theorem unit_pick {i : Bool} {A : TreeN → TreeN}
    (h : Priced i 𝟙 A) (n : TreeN) : A n = pick i n := by
  have hh := (cell_iff _ _ _).mp (h n)
  have hg : LocalGate.Spec 𝟙 (acc i ideal n) (pick i n) (eval (carry i n)) := by
    rw [LocalGate.Spec,ideal_history,mul_one]
    exact CNNA.IntrinsicCounter.calibrated i n
  exact (LocalGate.unique TreeR.zero_lt_one hh hg).1

theorem unit_tail {A B : TreeN → TreeN}
    (h : Priced false 𝟙 A) (g : Priced true 𝟙 B) : Tail A B u := by
  have hs (k : TreeN) : A (s k)+B (s k)=k := by
    rw [unit_pick h,unit_pick g,pick_run,pick_run]
    exact total_after_zero apparatus.out k
  intro n hn
  cases n with
  | nil => exact False.elim (TreeN.not_lt_of_le hn (TreeN.lt_succ_self o))
  | cons d n =>
    cases d
    change A (s (s n)) + B (s (s n)) = s (A (s n) + B (s n))
    rw [hs,hs]

theorem prices {A B : TreeN → TreeN} {X Y : F} (hx : 𝟘<X) (hy : 𝟘<Y)
    (h : Priced false X A) (g : Priced true Y B)
    (rigid : ∀ a b : F, 𝟘<a → 𝟘<b → Meter false a A → Meter true b B →
      (∃ n, Tail A B n) → a=𝟙 ∧ b=𝟙) :
    (∃ n, Tail A B n) ↔ X=𝟙 ∧ Y=𝟙 := by
  constructor
  · intro ht
    obtain ⟨a,ha,he,hm⟩ := to_meter hx h
    obtain ⟨b,hb,hf,hn⟩ := to_meter hy g
    obtain ⟨hl,hr⟩ := rigid a b ha hb hm hn ht
    rw [hl,mul_one] at he
    rw [hr,mul_one] at hf
    exact ⟨he,hf⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨u,unit_tail h g⟩

end CNNA.PaperECalibration
