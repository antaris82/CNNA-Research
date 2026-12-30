import PolarEnergy

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Shift

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Y" => OmegaHaarNamedEnergyCauchy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "F" => omegaHaarCompletion_neg
local notation "D" => omegaHaarCompletion_scale
local notation "q" => omegaHaarNamedEnergy_class
local notation "ε" => (fun n => (ofQ (eps n) : R))
variable {p : OmegaNode o}

open SComplex ListOps

theorem upper_orthogonal (L : Shift p) (m N : TreeN) (y z : H p) (hm : TreeN.PathLT m N) :
        B p (repeatMap L.S N z) (L.wave m y) = 𝟘 := by
    unfold wave
    induction hm with
    | zero_lt i n =>
        rw [repeatMap,repeatMap,← L.adj,L.W_kernel,omegaHaarCompletion_pair_zero_right]
    | succ_lt i j h ih => rw [repeatMap,repeatMap,L.isom,ih]

theorem cut_orthogonal (L : Shift p) (N : TreeN) (z x : H p) :
        L.cut (repeatMap L.S N z) x N N = 𝟘 := by
    unfold cut
    apply sum_zero
    intro n
    rw [as_list]
    apply sumRL_eq_zero
    intro i hi
    rw [show B p (repeatMap L.S N z) (L.layer i n x) = 𝟘 from
        L.upper_orthogonal i N _ z (range_term N i hi),mul_zero]

theorem zero_down (L : Shift p) : L.T (omegaHaarCompletion_zero p) = omegaHaarCompletion_zero p := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [L.adj,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]

namespace Realization
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

theorem finite_tail (P : Realization L) (c : CSeq QStar) (a : Y p) (N : TreeN) :
        repeatMap L.T N (P.V c a N) = omegaHaarCompletion_zero p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_comm,← L.pair_power,omegaHaarCompletion_pair_comm,
        V,P.square_pair,L.cut_orthogonal,mul_zero,omegaHaarCompletion_pair_zero_right]

theorem resolve_finite (x : H p) (N : TreeN) (h : repeatMap L.T N x = omegaHaarCompletion_zero p)
        (y : H p) : B p y x = sumRL (indices N) (fun i => B p y (L.wave i (repeatMap L.T i x))) := by
    rw [← as_list]
    change B p y x = sumBelow (fun i => B p y (L.layer i i x)) N
    rw [L.finite_resolution,h,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

namespace Gram

theorem positive_finite (g : Gram P c) (hc : 𝟘 ≤ mkR c) (x : H p) (N : TreeN)
        (h : repeatMap L.T N x = omegaHaarCompletion_zero p) : 𝟘 ≤ B p x (g.magnitude x) := by
    let u := fun i => repeatMap L.T i x
    let f := fun i => L.W (u i)
    have hv := mul_nn hc (finite_positive f N)
    rw [← sumRL_mul_left] at hv
    have hex : B p x (g.magnitude x) = sumRL (indices N) (fun i =>
            mkR c * sumRL (indices N) (fun j => coeff i j * B p (f i) (f j))) := by
        rw [omegaHaarCompletion_pair_comm, resolve_finite x N h]
        apply sumRL_congr
        intro i _
        rw [omegaHaarCompletion_pair_comm,g.symmetric g.boundary_vanishes,omegaHaarCompletion_pair_comm,
            resolve_finite x N h,← sumRL_mul_left]
        apply sumRL_congr
        intro j _
        rw [omegaHaarCompletion_pair_comm,g.symmetric g.boundary_vanishes,g.modulus_entry]
        rfl
    rw [hex]
    exact hv

theorem positive_stage (g : Gram P c) (hc : 𝟘 ≤ mkR c) (a : Y p) (N : TreeN) :
        𝟘 ≤ B p (P.V c a N) (g.magnitude (P.V c a N)) :=
    g.positive_finite hc _ N (P.finite_tail c a N)

end Gram
end Realization
end CNNA.WordPolar.Shift
