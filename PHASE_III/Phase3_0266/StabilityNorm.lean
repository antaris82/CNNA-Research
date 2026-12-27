import Phase3_0264.RadiativeContact
import ConsolidatedR85.HaarEnergyNorm
import Phase3_0196.GenesisDRPWordDistance
import Phase3_0249.CR89f8fc4fChargeTurn
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ContactTreeN

namespace CNNA.RadiativeStability

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "U" => r85D_energyNorm
local notation "R" => r174AmbientRotation
local notation "two" => (𝟙+𝟙 : F)
local notation "abs" => SComplex.absR
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def dist (p : N) (x y : V p) := U p (D p x y)

theorem dist_nn (p : N) (x y : V p) : 𝟘 ≤ dist p x y :=
    r85D_energyNorm_nonneg p _

theorem dist_sq (p : N) (x y : V p) : dist p x y * dist p x y = E p (D p x y) :=
    r85D_energyNorm_square p _

theorem dist_triangle (p : N) (x y z : V p) :
    dist p x z ≤ dist p x y + dist p y z := by
    have h : D p x z = A p (D p x y) (D p y z) := by
        apply omegaHaarCompletion_pair_ext p
        intro v
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
            add_assoc,← add_assoc (-(B p v y)),neg_add_cancel,zero_add]
    unfold dist
    rw [h]
    exact r85D_energyNorm_triangle p _ _

theorem dist_iso (p : N) (f : V p → V p) (h : ∀ x y, B p (f x) (f y) = B p x y)
    (x y : V p) : dist p (f x) (f y) = dist p x y := by
    unfold dist r85D_energyNorm
    rw [ff_wd_difference_energy,ff_wd_difference_energy,← omegaHaarCompletion_pair_self p (f x),
        ← omegaHaarCompletion_pair_self p (f y),h,h,h,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self]

theorem read_bound (p : N) (v x y : V p) (hv : B p v v = 𝟙) :
    abs (B p v x + -(B p v y)) ≤ dist p x y := by
    apply r67C_le_of_sq_le _ _ (dist_nn p x y)
    rw [r85D_absR_square,dist_sq,← omegaHaarCompletion_pair_difference_right,
        ← omegaHaarCompletion_pair_self]
    exact ff_amp_unit_pair_square p _ _ hv

theorem turn_law (k : F) : ChargeTurn.Law k (turn k).1 (turn k).2 := by
    unfold ChargeTurn.Law turn
    dsimp only
    have h (v : F) : denominator k * (v * recip k) = v := by
        rw [mul_left_comm,recip_spec,mul_one]
    exact ⟨h _,h _⟩

theorem chord_energy (p : N) (a b x : V p) (h : r170OrthonormalFrame p a b) (k l : F) :
    E p (D p (R p a b (turn k) x) (R p a b (turn l) x)) =
        ChargeTurn.chord (turn k).1 (turn k).2 (turn l).1 (turn l).2 *
            (B p x a*B p x a + B p x b*B p x b) := by
    let u := B p x a
    let v := B p x b
    let c := (turn k).1 + -(turn l).1
    let d := (turn k).2 + -(turn l).2
    have he : D p (R p a b (turn k) x) (R p a b (turn l) x) =
        r169Frame p a b (c*u + -(d*v)) (d*u+c*v) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        simp only [omegaHaarCompletion_pair_difference_right,r174AmbientRotation,
            omegaHaarCompletion_pair_add_right,r173RotationAction,r169Frame_pair_right]
        unfold c d u v
        let X := PE.var o
        let Y := PE.var (s o)
        let K := PE.var (s (s o))
        let H := PE.var (s (s (s o)))
        let L := PE.var (s (s (s (s o))))
        let J := PE.var (s (s (s (s (s o)))))
        let UU := PE.var (s (s (s (s (s (s o))))))
        let VV := PE.var (s (s (s (s (s (s (s o)))))))
        let Q := PE.var (s (s (s (s (s (s (s (s o))))))))
        exact fast_sound (lookup [B p z (r174PlaneComplement p a b x), (turn k).1,(turn k).2,
            (turn l).1,(turn l).2, B p x a, B p x b,B p z a,B p z b])
            (show fastCheck
              ((X+((Y*J+ -(K*UU))*VV+(K*J+Y*UU)*Q))+
                -(X+((H*J+ -(L*UU))*VV+(L*J+H*UU)*Q)))
              ((((Y+ -H)*J+ -((K+ -L)*UU))*VV)+(((K+ -L)*J+(Y+ -H)*UU)*Q))
               = true from by decide +kernel)
    rw [he,← omegaHaarCompletion_pair_self,r169Frame_pair p a b 𝟙 𝟙 h.1 h.2.1 h.2.2,
        one_mul,one_mul,r173Rotation_dot_identity]
    rfl


theorem plane_le (p : N) (a b x : V p) (h : r170OrthonormalFrame p a b) :
    B p x a*B p x a+B p x b*B p x b ≤ E p x := by
    let y := r174PlaneProjection p a b x
    let t := B p x a*B p x a+B p x b*B p x b
    have hxy : B p x y = t := by
        change B p x (r174PlaneProjection p a b x) = t
        rw [r174PlaneProjection,r169Frame_pair_right]
    have hyy : E p y = t := by
        change E p (r174PlaneProjection p a b x) = t
        rw [← omegaHaarCompletion_pair_self,r174PlaneProjection,
            r169Frame_pair p a b 𝟙 𝟙 h.1 h.2.1 h.2.2,one_mul,one_mul]
    have hz := omegaHaarCompletion_energy_nonneg p (D p x y)
    rw [ff_wd_difference_energy,hyy,hxy,neg_add,← add_assoc,add_assoc (E p x),add_neg_cancel,
        add_zero] at hz
    rw [TreeR.le_def,neg_zero,add_zero] at hz
    rw [TreeR.le_def]
    exact hz

theorem chord_norm (p : N) (a b x : V p) (h : r170OrthonormalFrame p a b) (k l : F) :
    dist p (R p a b (turn k) x) (R p a b (turn l) x) ≤
        (two*abs (k+ -l))*U p x := by
    let t := B p x a*B p x a+B p x b*B p x b
    have htn : 𝟘 ≤ t := c109_add_nonneg (omegaReal_square_nonneg _) (omegaReal_square_nonneg _)
    have hq := ChargeTurn.chord_bound (turn_law k) (turn_law l)
    have hp := TreeR.mul_le_mul_of_nonneg_left htn hq
    rw [mul_comm t,mul_comm t] at hp
    have hnn : 𝟘 ≤ (two*two)*((k+ -l)*(k+ -l)) :=
        r84C_mul_nonneg (omegaReal_square_nonneg _) (omegaReal_square_nonneg _)
    have ht := TreeR.mul_le_mul_of_nonneg_left hnn (plane_le p a b x h)
    have h2 : 𝟘 ≤ two := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    apply r67C_le_of_sq_le _ _ (r84C_mul_nonneg (r84C_mul_nonneg h2 (SComplex.absR_nonneg _))
        (r85D_energyNorm_nonneg p x))
    rw [dist_sq,chord_energy p a b x h,mul_mul_mul_comm,mul_mul_mul_comm two _ two _,
        r85D_absR_square,r85D_energyNorm_square]
    exact TreeR.le_trans hp ht

end CNNA.RadiativeStability
