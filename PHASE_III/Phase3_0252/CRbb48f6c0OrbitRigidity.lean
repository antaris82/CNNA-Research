import Phase3_0252.CRbb48f6c0EmissionBalance
import Phase3_0252.CRbb48f6c0IntrinsicOrder

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance

namespace CNNA.OrbitRigidity

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "U" => cl104U p c.g.first c.k
local notation "T" => run p c b
local notation "R" => run p (swap c) b
local notation "a" => cl104A b
local notation "q" => cl104Beta b

def contrast := q + -(a*q)

theorem contrast_ne : contrast b ≠ 𝟘 := by
    intro he
    have hu : q = a*q := by
        exact add_right_cancel (show q + -(a*q) = a*q + -(a*q) from he.trans (add_neg_cancel _).symm)
    have ha : a = 𝟙 := TreeR.mul_left_cancel_of_ne (cl104_beta_ne_zero b)
        (by rw [mul_comm q a,← hu,mul_one])
    have hn := cl104_beta_sq b
    rw [ha,mul_one] at hn
    exact TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)
        (add_right_cancel (hn.trans (zero_add _).symm))

theorem defect (z : V p) (hz : emptySlots p c z) :
    B p (T U) (R z) + (contrast b * contrast b) * B p U z = B p U z := by
    have hx (w : V p) : B p (T U) w =
        a * (a * B p U w + q * (atOut p c w o).2) + q * (atOut p c w o).1 := by
        rw [IntrinsicOrder.initial_state]
        simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,atOut]
    calc
        _ = B p (T U) (T z) := by
            rw [hx,hx,(backward p c b z hz).1,(forward p c b z hz).1,
                (backward p c b z hz).2,(forward p c b z hz).2]
            let i := PE.var o
            let j := PE.var (s o)
            let k := PE.var (s (s o))
            let m := i*(i*(i*(i*k)) + j*(j*k)) + j*(i*(j*k))
            let d := j + -(i*j)
            exact polyCheck_sound (lookup [a,q,B p U z]) (show polyCheck
                (m+(d*d)*k) (i*(i*(i*(i*k)) + j*(i*(j*k))) + j*(j*k)) = true from by decide +kernel)
        _ = _ := preserved_pair p c b _ _

theorem order_unique (d e : Bool) (z : V p) (hz : emptySlots p c z)
    (hu : B p U z ≠ 𝟘)
    (h : B p (applyOrder p c b d U) (applyOrder p c b e z) = B p U z) : d = e := by
    have hn := TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (contrast_ne b) (contrast_ne b)) hu
    cases d <;> cases e
    · rfl
    · have h₀ := defect p c b z hz
      rw [← show B p U z = B p (T U) (R z) from h.symm] at h₀
      exact False.elim (hn (add_left_cancel (h₀.trans (add_zero _).symm)))
    · have h₀ : B p (R U) (T z) + (contrast b * contrast b) * B p U z = B p U z :=
          defect p (swap c) b z (swap_empty p c z hz)
      change B p (R U) (T z) = B p U z at h
      rw [h] at h₀
      exact False.elim (hn (add_left_cancel (h₀.trans (add_zero _).symm)))
    · rfl

def CommonStep (d : TreeN → Bool) : Prop :=
    ∃ f : V p → V p, (∀ x y, B p (f x) (f y) = B p x y) ∧
        ∀ n, f (orbit p c b d U n) = orbit p c b d U (s n)

theorem common_iff (d : TreeN → Bool) :
    CommonStep p c b d ↔ ∀ n, d n = d o := by
    constructor
    · rintro ⟨f,hf,hs⟩ n
      let z := orbit p c b d U n
      have hh := history p c b d U (bank_clean p c) (bank_empty p c) n
      have hu : B p U z ≠ 𝟘 := by
          intro h
          have hp := power_pos b n
          rw [hh.2.2,cl104_gUU,mul_one] at h
          rw [h] at hp
          exact TreeR.lt_irrefl _ hp
      have hp := hf (orbit p c b d U o) z
      unfold z at hp
      rw [hs,hs] at hp
      exact (order_unique p c b (d o) (d n) z hh.2.1 hu hp).symm
    · intro hd
      refine ⟨applyOrder p c b (d o),?_,?_⟩
      · intro x y
        cases d o <;> simp only [applyOrder,preserved_pair]
      · intro n
        change _ = applyOrder p c b (d n) (orbit p c b d U n)
        rw [hd n]

end CNNA.OrbitRigidity
