import Phase3_0212.CR1aefTrace
import Phase3_0212.C109Trace

open CSR CRing TField TreeR
namespace LocalStar.Rootless.SingleDark

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "N" => r173RotationNorm
local notation "P" => r240Powers
local notation "q" => ffFoilAdjacentCoord
local notation "s" => TreeN.succ

def orbit (b n : TreeN) (z : C) : C := M (P (q b) n) z

private theorem sq_zero {x : F} (h : x*x = 𝟘) : x = 𝟘 :=
    TreeR.eq_of_not_not_eq fun hx => TreeR.mul_ne_zero' hx hx h

private theorem norm_ne (z : C) (hz : z ≠ (𝟘,𝟘)) : N z ≠ 𝟘 := by
    intro he
    change z.1*z.1 + z.2*z.2 = 𝟘 at he
    have hu := TreeR.add_le_add_left (z.1*z.1) (omegaReal_square_nonneg z.2)
    rw [add_zero, he] at hu
    have hv := TreeR.add_le_add_right (z.2*z.2) (omegaReal_square_nonneg z.1)
    rw [zero_add, he] at hv
    exact hz (Prod.ext (sq_zero (TreeR.le_antisymm hu (omegaReal_square_nonneg z.1)))
        (sq_zero (TreeR.le_antisymm hv (omegaReal_square_nonneg z.2))))

private theorem unit_power (b n : TreeN) : r173RotationUnit (P (q b) n) := by
    induction n with
    | nil => exact r173Rotation_one_unit
    | cons d n ih =>
        cases d
        exact r173Rotation_mul_unit _ _ (cr1aef_unit b) ih

theorem power_add (w : C) (n k : TreeN) :
        P w (n+k) = M (P w n) (P w k) := by
    induction n with
    | nil =>
        change P w k = M r173RotationOne (P w k)
        rw [r173Rotation_mul_comm, r173Rotation_mul_one]
    | cons d n ih =>
        cases d
        change M w (P w (n+k)) = M (M w (P w n)) (P w k)
        rw [ih, r173Rotation_mul_assoc]

theorem square_product (w z : C) :
        M (M w z) (M w z) = M (M w w) (M z z) := by
    rw [r173Rotation_mul_assoc, ← r173Rotation_mul_assoc z w z,
        r173Rotation_mul_comm z w, r173Rotation_mul_assoc w z z,
        r173Rotation_mul_assoc w w (M z z)]

private theorem second_ne (v : C) (hn : N v ≠ 𝟘) (h : v.1 = 𝟘) : v.2 ≠ 𝟘 := by
    intro e
    apply hn
    unfold r173RotationNorm
    rw [h, e, zero_mul, zero_add]

private theorem return_four (w z : C) (hw : r173RotationUnit w) (hz : N z ≠ 𝟘)
        (h : (M z z).1 = 𝟘) (h' : (M (M w z) (M w z)).1 = 𝟘) :
        (M (M w w) (M w w)).1 = 𝟙 := by
    have hn : N (M z z) ≠ 𝟘 := by
        rw [r173Rotation_norm_mul]
        exact TreeR.mul_ne_zero' hz hz
    have hi := second_ne _ hn h
    rw [square_product] at h'
    change (M w w).1 * (M z z).1 + -((M w w).2 * (M z z).2) = 𝟘 at h'
    rw [h, mul_zero, zero_add, mul_comm] at h'
    have hm : (M z z).2 * (M w w).2 = 𝟘 := by
        have he := congrArg (fun t : F => -t) h'
        change -(-((M z z).2 * (M w w).2)) = -(𝟘 : F) at he
        rw [neg_neg, neg_zero] at he
        exact he
    have he := TreeR.eq_zero_of_mul_eq_zero_of_ne hi hm
    have hu := r173Rotation_mul_unit w w hw hw
    change (M w w).1 * (M w w).1 + (M w w).2 * (M w w).2 = 𝟙 at hu
    rw [he, zero_mul, add_zero] at hu
    change (M w w).1 * (M w w).1 + -((M w w).2 * (M w w).2) = 𝟙
    rw [he, zero_mul, neg_zero, add_zero, hu]

private theorem no_later (b : TreeN) (z : C) (hz : z ≠ (𝟘,𝟘)) (n m : TreeN)
        (hn : (M (orbit b n z) (orbit b n z)).1 = 𝟘)
        (hm : (M (orbit b m z) (orbit b m z)).1 = 𝟘) (hlt : TreeN.PathLT n m) : False := by
    obtain ⟨k, hk⟩ := TreeN.exists_of_lt hlt
    have horb : orbit b m z = M (P (q b) (s k)) (orbit b n z) := by
        unfold orbit
        rw [hk, power_add, r173Rotation_mul_comm (P (q b) n), r173Rotation_mul_assoc]
    have hne : N (orbit b n z) ≠ 𝟘 := by
        unfold orbit
        have hu : N (P (q b) n) = 𝟙 := unit_power b n
        rw [r173Rotation_norm_mul, hu, one_mul]
        exact norm_ne z hz
    rw [horb] at hm
    have ht := return_four _ _ (unit_power b (s k)) hne hn hm
    apply cr1aef_no_positive_return b ((k + s k) + (s k + s k))
    change (P (q b) ((s k + s k) + (s k + s k))).1 = 𝟙
    rw [power_add, power_add]
    exact ht

theorem diagonal_unique (b : TreeN) (z : C) (hz : z ≠ (𝟘,𝟘)) (n m : TreeN)
        (hn : (M (orbit b n z) (orbit b n z)).1 = 𝟘)
        (hm : (M (orbit b m z) (orbit b m z)).1 = 𝟘) : n = m := by
    rcases TreeN.lt_or_eq_or_gt n m with h | h | h
    · exact False.elim (no_later b z hz n m hn hm h)
    · exact h
    · exact False.elim (no_later b z hz m n hm hn h)

def reading (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
        (f a n : TreeN) (z : C) (lane : Bool) : F :=
    let p := ffFoilFeederAnchor g
    let x := ffFoilAdjacentChart p b c z.1 z.2
    let y := omegaHaarCompletion_responseIterate p (r249Base p b)
        (r249Deep p b (s b) [c]) n x
    let u := ffDRPProtectedRounds p g f (ffFoilProtectedFeeder g b c y) (s a)
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g lane) u)

theorem product_identity (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (f a n : TreeN) (z : C) :
        reading g b c f a n z false * reading g b c f a n z true =
        let d := (M (orbit b n z) (orbit b n z)).1
        (c109Half*c109Half) * (d*d) := by
    let p := ffFoilFeederAnchor g
    let v := orbit b n z
    have hstep := ff_foil_adjacent_actual_iterate p b c n z.1 z.2
    dsimp only at hstep
    unfold reading
    dsimp only
    rw [hstep]
    change omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false)
        (c109State g b f a c v.1 v.2)) *
        omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g true)
        (c109State g b f a c v.1 v.2)) =
        (c109Half*c109Half) * ((v.1*v.1 + -(v.2*v.2))*(v.1*v.1 + -(v.2*v.2)))
    obtain ⟨hl,hr⟩ := c109_feeder_register_energies g hg b f a c v.1 v.2
    rw [hl,hr]
    let x := PolyId.PE.var TreeN.zero
    let y := PolyId.PE.var TreeN.one
    let r := PolyId.PE.var TreeN.two
    have h : PolyId.polyCheck ((((x+y)*(x+y))*r)*(((x+ -y)*(x+ -y))*r))
        ((r*r)*((x*x + -(y*y))*(x*x + -(y*y)))) = true := by decide +kernel
    exact PolyId.polyCheck_sound (ρ := PolyId.lookup [v.1,v.2,c109Half]) h

theorem product_zero_iff (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (f a n : TreeN) (z : C) :
        reading g b c f a n z false * reading g b c f a n z true = 𝟘 ↔
        (M (orbit b n z) (orbit b n z)).1 = 𝟘 := by
    rw [product_identity g hg]
    dsimp only
    constructor
    · intro h
      have hh : c109Half ≠ 𝟘 := TreeR.ne_of_apart (Or.inr c109_half_pos)
      exact sq_zero (TreeR.eq_zero_of_mul_eq_zero_of_ne (TreeR.mul_ne_zero' hh hh) h)
    · intro h
      rw [h,zero_mul,mul_zero]

theorem single_dark (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : z ≠ (𝟘,𝟘))
        (f a n f' a' m : TreeN)
        (hn : reading g b c f a n z false * reading g b c f a n z true = 𝟘)
        (hm : reading g b c f' a' m z false * reading g b c f' a' m z true = 𝟘) :
        n = m :=
    diagonal_unique b z hz n m ((product_zero_iff g hg b c f a n z).mp hn)
        ((product_zero_iff g hg b c f' a' m z).mp hm)

theorem single_dark_lane (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : z ≠ (𝟘,𝟘))
        (f a n f' a' m : TreeN) (l r : Bool)
        (hn : reading g b c f a n z l = 𝟘) (hm : reading g b c f' a' m z r = 𝟘) : n = m := by
    apply single_dark g hg b c z hz f a n f' a' m
    · cases l
      · rw [hn,zero_mul]
      · rw [hn,mul_zero]
    · cases r
      · rw [hm,zero_mul]
      · rw [hm,mul_zero]

end LocalStar.Rootless.SingleDark

#print axioms LocalStar.Rootless.SingleDark.product_identity
#print axioms LocalStar.Rootless.SingleDark.single_dark
#print axioms LocalStar.Rootless.SingleDark.single_dark_lane
#print axioms LocalStar.Rootless.SingleDark.power_add
#print axioms LocalStar.Rootless.SingleDark.square_product
#print axioms LocalStar.Rootless.SingleDark.diagonal_unique
#print axioms LocalStar.Rootless.SingleDark.product_zero_iff
