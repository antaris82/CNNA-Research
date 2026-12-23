import GridPairMean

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

theorem deposit_total (i : Bool) (k : TreeN) :
    total (fun j => deposit i (turn ideal j)) k = acc i ideal k := by
  induction k with
  | nil => rfl
  | cons d k ih =>
    cases d
    change total _ k + deposit i (turn ideal k) = acc i ideal k + deposit i (turn ideal k)
    rw [ih]

theorem pooled_marginal (i : Bool) {n k : TreeN} (hn : Lt o n) (hk : Lt o k) :
    Tiny (average k (marginal i n) + -H) (mesh n + mesh k) := by
  have g := sum_gap (f := marginal i n) (g := fun j => deposit i (turn ideal j))
    (fun j => tiny_of_gap ⟨TreeR.le_of_lt (paired_marginal i hn j).1,
      TreeR.le_of_lt (paired_marginal i hn j).2⟩) k
  rw [deposit_total] at g
  have h := g.plus (phase_error i k)
  rw [← add_assoc,add_assoc (total (marginal i n) k),neg_add_cancel,add_zero] at h
  have e := normalize hk h
  have he := (mesh_law hk).2
  rw [mul_comm] at he
  rw [left_distrib,← mul_assoc,he,one_mul,mul_one] at e
  exact e

theorem shuffled_gap {n : TreeN} (hn : Lt o n) (k : TreeN) :
    Tiny (shuffled n k + -powerProduct k) (mesh n+mesh n) := by
  obtain ⟨a,b⟩ := paired_marginal false hn k
  obtain ⟨c,d⟩ := paired_marginal true hn k
  have r := CNNA.PaperEPrototype.bounds false ideal k
  have t := CNNA.PaperEPrototype.bounds true ideal k
  rw [ideal_unit] at r t
  rw [(pair_statistics hn k).2.2,powerProduct]
  exact tiny_of_gap ⟨product_gap (mesh_law hn).1 (marginal_range true hn k) r a c,
    product_gap (mesh_law hn).1 t (marginal_range false hn k) b d⟩

theorem pooled_shuffled {n k : TreeN} (hn : Lt o n) (hk : Lt o k) :
    Tiny (average k (shuffled n) + -eighth) ((mesh n+mesh n) + mesh k*edge) := by
  have a := sum_gap (f := shuffled n) (g := powerProduct) (shuffled_gap hn) k
  have b := a.plus (power_error k)
  rw [← add_assoc,add_assoc (total (shuffled n) k),neg_add_cancel,add_zero] at b
  have g := normalize hk b
  have he := (mesh_law hk).2
  rw [mul_comm] at he
  rw [left_distrib,← mul_assoc,he,one_mul] at g
  exact g

theorem pooled_locked {n : TreeN} (hn : Lt o n) (k : TreeN) :
    average k (locked n) = 𝟘 := by
  have h : locked n = fun _ => 𝟘 := funext (fun j => (pair_statistics hn j).2.1)
  rw [average,h,total_const,mul_zero,mul_zero]

/-- Joint two-parameter limit. The two couplings have the same marginal
responses at every grid size and time. Only the matching of preloads varies. -/
theorem comparison {e : F} (he : 𝟘 < e) :
    ∃ m t : TreeN, ∀ n k : TreeN, L m n → L t k →
      (∀ i, Tiny (average k (marginal i n) + -H) e) ∧
      average k (locked n) = 𝟘 ∧ Tiny (average k (shuffled n) + -eighth) e := by
  have ep := TreeR.mul_pos c109_half_pos he
  obtain ⟨r,hr⟩ := small_mesh 𝟙 ep
  obtain ⟨m,hm⟩ := small_mesh (𝟙+𝟙) ep
  obtain ⟨t,ht⟩ := small_mesh edge ep
  refine ⟨r+m,r+t,fun n k hn hk => ?_⟩
  obtain ⟨a,c⟩ := hm n (TreeN.le_trans (TreeN.le_add_left _ _) hn)
  obtain ⟨b,d⟩ := ht k (TreeN.le_trans (TreeN.le_add_left _ _) hk)
  have f := TreeR.add_le_add (hr n (TreeN.le_trans (TreeN.le_add_right _ _) hn)).2
    (hr k (TreeN.le_trans (TreeN.le_add_right _ _) hk)).2
  have g := TreeR.add_le_add c d
  rw [left_distrib,mul_one,half_split] at g
  rw [mul_one,mul_one,half_split] at f
  exact ⟨fun i => (pooled_marginal i a b).widen f,pooled_locked a k,
    (pooled_shuffled a b).widen g⟩

end CNNA.PaperEGrid
