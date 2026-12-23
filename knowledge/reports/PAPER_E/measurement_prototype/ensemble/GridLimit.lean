import GridHarmonic

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag
namespace CNNA.PaperEGrid

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
set_option maxHeartbeats 600000

open CNNA.PaperEPrototype.ReturnStep
local notation "H" => c109Half

theorem self_band {x : F} (h : 𝟘 < x) : Tiny x x := by
  have g := negative (TreeR.le_of_lt h)
  rw [neg_zero] at g
  exact ⟨TreeR.le_trans g (TreeR.le_of_lt h),TreeR.le_refl _⟩

theorem half_band : Tiny H 𝟙 := by
  apply (self_band c109_half_pos).widen
  have h := TreeR.add_le_add_right H (TreeR.le_of_lt c109_half_pos)
  rwa [zero_add,c109_half_double] at h

theorem primitive_band (k : TreeN) : Tiny (primitive k) (H+scale) :=
  ((self_band c109_half_pos).times (z_tiny (stride k)).1).minus
    (((self_band scale_law.1).times (z_tiny _).2).times (z_tiny _).2)

def edge := (H+scale)+(H+scale)

theorem power_sum (k : TreeN) :
    total powerProduct k = num k*eighth + eighth*(primitive o + -primitive k) := by
  induction k with
  | nil =>
    change 𝟘 = (𝟘 : F)*eighth + eighth*(primitive o + -primitive o)
    rw [add_neg_cancel,mul_zero,zero_mul,add_zero]
  | cons d k ih =>
    cases d
    change total powerProduct (s k) = num (s k)*eighth + eighth*(primitive o + -primitive (s k))
    rw [total_next,ih,product_law,harmonic_drop,next_num,right_distrib,one_mul,
      add_add_add_comm,← left_distrib,← add_assoc (primitive o + -primitive k),add_assoc (primitive o),
      neg_add_cancel,add_zero]

theorem power_error (k : TreeN) : Tiny (total powerProduct k + -(num k*eighth)) edge := by
  rw [power_sum,add_right_comm,add_neg_cancel,zero_add,mul_comm]
  exact ((primitive_band o).minus (primitive_band k)).times (half_band.times
    (half_band.times half_band))

theorem power_mean : Mean powerProduct eighth :=
  Mean.replace (Mean.const eighth) (K := edge) (fun k => by rw [total_const]; exact power_error k)

theorem power_limit : TreeR.ConvergesTo (CNNA.PaperELag.average powerProduct) eighth :=
  power_mean.converges

theorem tiny_of_gap {x y e : F} (h : x ≤ y+e ∧ y ≤ x+e) : Tiny (x + -y) e := by
  have a := h.1
  have b := h.2
  rw [add_comm y] at a
  rw [add_comm x] at b
  have c := negative (suble.mpr b)
  rw [neg_add,neg_neg,add_comm (-y)] at c
  exact ⟨c,suble.mpr a⟩

theorem sum_gap {f g : TreeN → F} {e : F} (h : ∀ i, Tiny (f i + -g i) e)
    (k : TreeN) : Tiny (total f k + -total g k) (num k*e) := by
  induction k with
  | nil =>
    change Tiny (𝟘+ -𝟘) ((𝟘 : F)*e)
    rw [zero_mul,neg_zero,add_zero]
    exact ⟨by rw [neg_zero]; exact TreeR.le_refl _,TreeR.le_refl _⟩
  | cons d k ih =>
    cases d
    change Tiny (total f (s k) + -total g (s k)) (num (s k)*e)
    rw [total_next,total_next,neg_add,add_add_add_comm,next_num,right_distrib,one_mul]
    exact ih.plus (h k)

def pairWord (n : TreeN) := joint (feed false) (feed true) n

theorem joint_sum {n : TreeN} (hn : Lt o n) (k : TreeN) :
    Tiny (total (pairWord n) k + -(num k*eighth)) (num k*(mesh n+mesh n)+edge) := by
  have a := sum_gap (f := pairWord n) (g := powerProduct)
    (fun j => tiny_of_gap (port_joint hn j)) k
  have b := a.plus (power_error k)
  rwa [← add_assoc,add_assoc (total (pairWord n) k),neg_add_cancel,add_zero] at b

theorem normalize {x y e : F} {k : TreeN} (hk : Lt o k) (h : Tiny (x + -(num k*y)) e) :
    Tiny (mesh k*x + -y) (mesh k*e) := by
  obtain ⟨p,q⟩ := mesh_law hk
  rw [mul_comm] at q
  have a := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt p) h.1
  have b := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt p) h.2
  rw [left_distrib,mul_neg _ (num k*y),← mul_assoc,q,one_mul] at a b
  rw [mul_neg] at a
  exact ⟨a,b⟩

/-- Uniform in the relative speed at which grid and observation window grow. -/
theorem joint_window {n k : TreeN} (hn : Lt o n) (hk : Lt o k) :
    Tiny (average k (pairWord n) + -eighth) ((mesh n+mesh n) + mesh k*edge) := by
  have g := normalize hk (joint_sum hn k)
  have he := (mesh_law hk).2
  rw [mul_comm] at he
  rw [left_distrib,← mul_assoc,he,one_mul] at g
  exact g

theorem small_mesh (x : F) {e : F} (he : 𝟘 < e) :
    ∃ m : TreeN, ∀ n : TreeN, L m n → Lt o n ∧ mesh n*x ≤ e := by
  obtain ⟨m,hm⟩ := CNNA.PaperELag.absorb he x
  refine ⟨s m,fun n hn => ?_⟩
  have np := TreeN.lt_of_le_of_lt (TreeN.zero_le m) (TreeN.lt_of_succ_le hn)
  obtain ⟨p,q⟩ := mesh_law np
  rw [mul_comm] at q
  have g := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt p)
    (hm n (TreeN.le_trans (TreeN.le_succ m) hn))
  rw [← mul_assoc,q,one_mul] at g
  exact ⟨np,g⟩

theorem joint_limit {e : F} (he : 𝟘 < e) :
    ∃ m t : TreeN, ∀ n k : TreeN, L m n → L t k →
      Tiny (average k (pairWord n) + -eighth) e := by
  obtain ⟨m,hm⟩ := small_mesh (𝟙+𝟙) (TreeR.mul_pos c109_half_pos he)
  obtain ⟨t,ht⟩ := small_mesh edge (TreeR.mul_pos c109_half_pos he)
  refine ⟨m,t,fun n k hn hk => ?_⟩
  obtain ⟨a,c⟩ := hm n hn
  obtain ⟨b,d⟩ := ht k hk
  have g := TreeR.add_le_add c d
  rw [left_distrib,mul_one,half_split] at g
  exact (joint_window a b).widen g

end CNNA.PaperEGrid
