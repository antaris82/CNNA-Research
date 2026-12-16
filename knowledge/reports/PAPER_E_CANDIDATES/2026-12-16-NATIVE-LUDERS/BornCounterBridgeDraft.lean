import Phase3_0212.ComplementaryCounter
import Phase3_0209.CalibratedPairLLPO

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "cn" => (natCast : TreeN → Q)

theorem ff_vn_rational_grid_record_weights (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (n q m : TreeN) (a b : Q) (k : F)
    (hk : ffDRPRecordGain g TreeN.one*k = 𝟙)
    (ha : a*a = cn m*TField.inv (cn q))
    (hb : b*b = 𝟙 + -(cn m*TField.inv (cn q))) :
    k*ffDRPRecordE p g TreeN.one (TreeR.ofQ a) (TreeR.ofQ b) n false =
      TreeR.ofQ (cn m*TField.inv (cn q)) ∧
    k*ffDRPRecordE p g TreeN.one (TreeR.ofQ a) (TreeR.ofQ b) n true =
      TreeR.ofQ (𝟙 + -(cn m*TField.inv (cn q))) := by
    obtain ⟨hl,hr⟩ := cl43_record_calibrated_pair p g h n (TreeR.ofQ a) (TreeR.ofQ b)
    rw [hl,hr,ff_logic_record_formula p g h n (TreeR.ofQ a),
      ff_logic_record_formula p g h n (TreeR.ofQ b)]
    constructor
    · rw [← mul_assoc,mul_comm k,hk,one_mul,← TreeR.ofQ_mul,ha]
    · rw [← mul_assoc,mul_comm k,hk,one_mul,← TreeR.ofQ_mul,hb]

theorem ff_vn_odd_grid_period (q m m' j : TreeN)
    (hq : TreeN.PathLT TreeN.zero q) (hs : q = m+m')
    (hj : TreeN.PathLT j q) :
    let e := TField.inv (cn q)
    let r := ((cn j+ffDRPResidueHalf)*e,𝟙 + -((cn j+ffDRPResidueHalf)*e))
    ffEWParallelRun (cn m*e,𝟙 + -(cn m*e)) q r = ((m,m'),r) := by
    dsimp only
    let e : Q := TField.inv (cn q)
    let u : Q := (cn j+ffDRPResidueHalf)*e
    obtain ⟨he,he0⟩ := ff_ew_inverse_mesh q hq
    obtain ⟨_,hh0,hh1⟩ := ff_ew_half_facts
    obtain ⟨hu0,hu1⟩ := ff_ew_grid_seed_interior q j ffDRPResidueHalf e he he0 hh0 hh1 hj
    change 𝟘 < u at hu0
    change u < 𝟙 at hu1
    have hc : u+(𝟙 + -u) = 𝟙 := by
      rw [← add_assoc,add_comm u 𝟙,add_assoc,add_neg_cancel,add_zero]
    have hv0 := TOField.add_lt_add_right (-u) hu1
    rw [add_neg_cancel] at hv0
    have hv1 := TOField.add_lt_add_right (𝟙 + -u) hu0
    rw [zero_add,hc] at hv1
    exact ff_ew_grid_run_period q m m' e he he0 hs (u,𝟙 + -u)
      (TOField.le_of_lt hu0) hu1 (TOField.le_of_lt hv0) hv1

theorem ff_vn_native_born_counter (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (n q m j T : TreeN)
    (hq : TreeN.PathLT TreeN.zero q) (hm : TreeN.PathLE m q)
    (hj : TreeN.PathLT j q) (a b : Q) (k : F)
    (hk : ffDRPRecordGain g TreeN.one*k = 𝟙)
    (ha : a*a = cn m*TField.inv (cn q))
    (hb : b*b = 𝟙 + -(cn m*TField.inv (cn q))) :
    let e := TField.inv (cn q)
    let w := cn m*e
    let r := ((cn j+ffDRPResidueHalf)*e,𝟙 + -((cn j+ffDRPResidueHalf)*e))
    let out := ffEWParallelRun (w,𝟙 + -w) T r
    k*ffDRPRecordE p g TreeN.one (TreeR.ofQ a) (TreeR.ofQ b) n false = TreeR.ofQ w ∧
    k*ffDRPRecordE p g TreeN.one (TreeR.ofQ a) (TreeR.ofQ b) n true = TreeR.ofQ (𝟙 + -w) ∧
    out.1.1+out.1.2 = T := by
    dsimp only
    obtain ⟨hl,hr⟩ := ff_vn_rational_grid_record_weights p g h n q m a b k hk ha hb
    exact ⟨hl,hr,(ff_ew_odd_grid_run q m j T hq hm hj).1⟩

private def n3 : TreeN := TreeN.succ TreeN.two
private def n4 : TreeN := TreeN.succ n3
private def n5 : TreeN := TreeN.succ n4
private def n9 : TreeN := n3+n3+n3
private def n16 : TreeN := n4+n4+n4+n4
private def n25 : TreeN := n9+n16
private def a35 : Q := cn n3*TField.inv (cn n5)
private def b45 : Q := cn n4*TField.inv (cn n5)

private theorem c9 : cn n9 = cn n3*cn n3 :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
private theorem c25 : cn n25 = cn n5*cn n5 :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
private theorem c16 : cn n16 = cn n4*cn n4 :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
private theorem c5 : cn n5 ≠ 𝟘 := fun h =>
    absurd h (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel))
private theorem c25sum : cn n25 = cn n9+cn n16 := TOField.natCast_add n9 n16

theorem ff_vn_pythagorean_mesh :
    a35*a35 = cn n9*TField.inv (cn n25) ∧
    b45*b45 = 𝟙 + -(cn n9*TField.inv (cn n25)) := by
    have hi : TField.inv (cn n25) = TField.inv (cn n5)*TField.inv (cn n5) := by
      rw [c25]; exact TOField.inv_mul_distrib c5 c5
    have sq : ∀ x : Q, (x*TField.inv (cn n5))*(x*TField.inv (cn n5)) =
        (x*x)*(TField.inv (cn n5)*TField.inv (cn n5)) := by
      intro x; rw [mul_assoc,mul_assoc,← mul_assoc (TField.inv (cn n5)) x,
        mul_comm (TField.inv (cn n5)) x,mul_assoc x (TField.inv (cn n5))]
    have h25 : cn n25*TField.inv (cn n25) = 𝟙 := by
      rw [c25]; exact TField.mul_inv_cancel' (mul_ne_zero' c5 c5)
    constructor
    · unfold a35; rw [sq,c9,hi]
    · unfold b45; rw [sq,← c16,← hi]
      have h : cn n9*TField.inv (cn n25)+cn n16*TField.inv (cn n25) = 𝟙 := by
        rw [← right_distrib,← c25sum]; exact h25
      rw [← h,add_comm (cn n9*TField.inv (cn n25)),add_assoc,add_neg_cancel,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_vn_rational_grid_record_weights
#print axioms LocalStar.Rootless.ff_vn_odd_grid_period
#print axioms LocalStar.Rootless.ff_vn_native_born_counter
#print axioms LocalStar.Rootless.ff_vn_pythagorean_mesh
