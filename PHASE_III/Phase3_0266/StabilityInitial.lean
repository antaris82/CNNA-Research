import Phase3_0266.StabilityControls
import Phase3_0265.Res17Sensitivity
import Phase3_0265.MovingRecordLimits

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.LoadedContact (pilot feed)

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "U" => r85D_energyNorm
local notation "abs" => SComplex.absR
local notation "two" => (𝟙+𝟙 : F)
local notation "I" => (natR (K := QStar))
local notation "sum" => SComplex.sumRL
local notation "D" => omegaHaarCompletion_difference

set_option maxHeartbeats 550000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "O" => Radiative.orbit p c b
local notation "Y" => CNNA.InfiniteBlocks.trim p c
local notation "W" => ffLateralIn p c.g.second
local notation "J" => ffLateralOut p c.g.second o

def feedProbe : TreeN → V p
    | [] => J
    | _::n => W n

theorem feed_probe (x : V p) (n : TreeN) : feed p c x n = B p (feedProbe p c n) x := by
    cases n <;> rfl

theorem feed_unit (n : TreeN) : B p (feedProbe p c n) (feedProbe p c n) = 𝟙 := by
    cases n with
    | nil => exact cl104_gVV p c.g.second o
    | cons h n => exact cl104_gWW p c.g.second n

theorem initial_mismatch (x y : V p) (n : TreeN) :
    mismatch p c x y n ≤ (U p x+U p y)*dist p x y := by
    let a := pilot p c x
    let d := pilot p c y
    let u := feed p c x n
    let v := feed p c y n
    have ha : abs a ≤ U p x := abs_probe p (L (s (s o))) x (LoadedContact.same p c _)
    have hv : abs v ≤ U p y := by
        unfold v
        rw [feed_probe]
        exact abs_probe p _ _ (feed_unit p c n)
    have h₁ : abs (u+ -v) ≤ dist p x y := by
        unfold u v
        rw [feed_probe,feed_probe]
        exact read_bound p _ _ _ (feed_unit p c n)
    have h₂ : abs (a+ -d) ≤ dist p x y := read_bound p _ _ _ (LoadedContact.same p c _)
    have he : a*u+ -(d*v) = a*(u+ -v)+(a+ -d)*v := by
        let A := PE.var o
        let DD := PE.var (s o)
        let UU := PE.var (s (s o))
        let V₀ := PE.var (s (s (s o)))
        exact fast_sound (lookup [a,d,u,v]) (show fastCheck
            (A*UU+ -(DD*V₀)) (A*(UU+ -V₀)+(A+ -DD)*V₀) = true from by decide +kernel)
    change abs (a*u+ -(d*v)) ≤ _
    rw [he]
    have ht := SComplex.absR_add_le (a*(u+ -v)) ((a+ -d)*v)
    rw [abs_mul,abs_mul] at ht
    have h3 := TreeR.mul_le_mul_of_nonneg_left (SComplex.absR_nonneg (u+ -v)) ha
    rw [mul_comm (abs (u+ -v)),mul_comm (abs (u+ -v))] at h3
    have h4 := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p x) h₁
    have h5 := TreeR.mul_le_mul_of_nonneg_left (SComplex.absR_nonneg (a+ -d)) hv
    have h6 := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p y) h₂
    rw [mul_comm (U p y),mul_comm (U p y)] at h6
    have hh := TreeR.add_le_add (TreeR.le_trans h3 h4) (TreeR.le_trans h5 h6)
    rw [mul_comm (dist p x y),← right_distrib] at hh
    exact TreeR.le_trans ht hh

theorem initial_budget (x y : V p) (n : TreeN) :
    budget p c x y n ≤ I n*((U p x+U p y)*dist p x y) := by
    induction n with
    | nil =>
        change 𝟘 ≤ ofQ 𝟘 * _
        rw [ofQ_zero,zero_mul]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        change budget p c x y n + mismatch p c x y n ≤ I (s n)*_
        rw [next_index,right_distrib,one_mul,add_comm ((U p x+U p y)*dist p x y)]
        exact TreeR.add_le_add ih (initial_mismatch p c x y n)

theorem finite_initial (x y : V p) (n : TreeN) :
    dist p (O x n) (O y n) ≤ dist p x y +
        (two*U p y)*(I n*((U p x+U p y)*dist p x y)) := by
    have h2 : 𝟘 ≤ two := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    exact TreeR.le_trans (finite p c b x y n) (TreeR.add_le_add_left _
        (TreeR.mul_le_mul_of_nonneg_left (r84C_mul_nonneg h2 (r85D_energyNorm_nonneg p y)) (initial_budget p c x y n)))

def inletMoment (x : V p) (n : TreeN) : F :=
    sum (ages n) (fun j => (I (s j)*feed p c x j)*(I (s j)*feed p c x j))

theorem cut_inlet_weighted (x : V p) (d n : TreeN) :
    weighted p c x (Y x d) n ≤ (pilot p c x*pilot p c x)*inletMoment p c x n := by
    induction n with
    | nil =>
        change 𝟘 ≤ _*𝟘
        rw [mul_zero]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        change (I (s n)*mismatch p c x (Y x d) n)*(I (s n)*mismatch p c x (Y x d) n) + weighted p c x (Y x d) n ≤
            (pilot p c x*pilot p c x)*((I (s n)*feed p c x n)*(I (s n)*feed p c x n)+inletMoment p c x n)
        rw [left_distrib]
        apply TreeR.add_le_add _ ih
        rcases TreeN.le_or_lt (s d) n with hn|hn
        · rw [mismatch_after p c x d n hn,mul_mul_mul_comm (I (s n)) _ (I (s n)) _,r85D_absR_square]
          have he : (I (s n)*I (s n))*((pilot p c x*feed p c x n)*(pilot p c x*feed p c x n)) =
              (pilot p c x*pilot p c x)*((I (s n)*feed p c x n)*(I (s n)*feed p c x n)) := by
              simp only [mul_assoc,mul_comm,mul_left_comm]
          rw [he]
          exact TreeR.le_refl _
        · rw [mismatch_before p c x d n hn,mul_zero,zero_mul]
          exact r84C_mul_nonneg (omegaReal_square_nonneg _) (omegaReal_square_nonneg _)

theorem cut_moment_bound (x : V p) (d : TreeN) (m t : F) (hm : 𝟘 ≤ m)
    (h : ∀ n, inletMoment p c x n ≤ t)
    (ht : (two*rate (s d))*((pilot p c x*pilot p c x)*t) ≤ m*m) (n : TreeN) :
    dist p (O x n) (O (Y x d) n) ≤ dist p x (Y x d) +(two*U p (Y x d))*m := by
    apply cut_uniform p c b x d m hm
    intro j
    have hh := TreeR.le_trans (cut_inlet_weighted p c x d j)
        (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _) (h j))
    have h2 : 𝟘 ≤ two := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    exact TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (r84C_mul_nonneg h2 (TreeR.le_of_lt (rate_pos _))) hh) ht

end CNNA.RadiativeStability
