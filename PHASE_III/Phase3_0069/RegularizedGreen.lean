import Phase3_0068.GreenRelativeMoments

open CSR CRing TField TOField FinSum LocalStar.FullLie
namespace LocalStar.Rootless

variable {b : TreeN}

def p3bsShiftedGram (z : QStar) (M : COp b) : COp b := addC idC (smulC z M)

theorem p3bs_shifted_cross (z : QStar) (M N D : COp b) (h : M = addC N D) :
    mulC M (p3bsShiftedGram z N) = addC (mulC (p3bsShiftedGram z M) N) D := by
  unfold p3bsShiftedGram
  rw [mulC_add_right,mulC_idC,mulC_smul_right,mulC_add_left,idC_mulC,mulC_smul_left]
  funext i j
  change M i j + z * mulC M N i j = (N i j + z * mulC M N i j) + D i j
  have he : M i j = N i j + D i j := congrArg (fun A : COp b => A i j) h
  calc
    _ = (N i j + D i j) + z * mulC M N i j := congrArg (fun x : QStar => x + z * mulC M N i j) he
    _ = N i j + (D i j + z * mulC M N i j) := add_assoc _ _ _
    _ = N i j + (z * mulC M N i j + D i j) := congrArg (fun x : QStar => N i j + x) (add_comm _ _)
    _ = _ := (add_assoc _ _ _).symm

theorem p3bs_regularized_difference (z : QStar) (M N D L R : COp b) (h : M = addC N D)
    (hL : mulC L (p3bsShiftedGram z M) = idC) (hR : mulC (p3bsShiftedGram z N) R = idC) :
    mulC L M = addC (mulC N R) (mulC (mulC L D) R) := by
  calc
    mulC L M = mulC (mulC L M) (mulC (p3bsShiftedGram z N) R) := by rw [hR,mulC_idC]
    _ = mulC (mulC L (mulC M (p3bsShiftedGram z N))) R := by
      rw [← mulC_assoc (mulC L M) (p3bsShiftedGram z N) R,mulC_assoc L M (p3bsShiftedGram z N)]
    _ = mulC (mulC L (addC (mulC (p3bsShiftedGram z M) N) D)) R := by rw [p3bs_shifted_cross z M N D h]
    _ = addC (mulC N R) (mulC (mulC L D) R) := by
      rw [mulC_add_right,← mulC_assoc L (p3bsShiftedGram z M) N,hL,idC_mulC,mulC_add_left]

theorem p3bs_rank_one_sandwich (A B : COp b) (u : Child b → QStar) (d : QStar) (i j : Child b) :
    mulC (mulC A (fun k l => d * (u k * u l))) B i j =
      d * (sumC b (fun k => A i k * u k) * sumC b (fun k => u k * B k j)) := by
  have h : ∀ l, mulC A (fun k l => d * (u k * u l)) i l =
      (d * sumC b (fun k => A i k * u k)) * u l := by
    intro l
    change sumC b (fun k => A i k * (d * (u k * u l))) = _
    calc
      _ = sumC b (fun k => (d * (A i k * u k)) * u l) := by
        apply sumC_congr
        intro k
        calc
          A i k * (d * (u k * u l)) = d * (A i k * (u k * u l)) := mul_left_comm _ _ _
          _ = (d * (A i k * u k)) * u l := by rw [mul_assoc d (A i k * u k) (u l),mul_assoc (A i k) (u k) (u l)]
      _ = _ := by rw [sumC_mul_right,sumC_mul_left]
  change sumC b (fun l => mulC A (fun k l => d * (u k * u l)) i l * B l j) = _
  have he : ∀ l, mulC A (fun k l => d * (u k * u l)) i l * B l j =
      (d * sumC b (fun k => A i k * u k)) * (u l * B l j) := by
    intro l
    rw [h l,mul_assoc]
  rw [sumC_congr he,sumC_mul_left,mul_assoc]

theorem p3bs_green_regularized_difference (a r : OmegaNode TreeN.zero) (xs : Child b → OmegaNode TreeN.zero)
    (z : QStar) (L R : COp b)
    (hL : mulC L (p3bsShiftedGram z (p3brGreenMatrix a xs)) = idC)
    (hR : mulC (p3bsShiftedGram z (p3brPinnedGreenMatrix a r xs)) R = idC) :
    mulC L (p3brGreenMatrix a xs) = addC (mulC (p3brPinnedGreenMatrix a r xs) R)
      (fun i j => inv (omegaGreenUnitColumn a r r) *
        (sumC b (fun l => L i l * omegaGreenUnitColumn a (xs l) r) *
         sumC b (fun l => omegaGreenUnitColumn a (xs l) r * R l j))) := by
  have h := p3bs_regularized_difference z _ _ _ L R (p3br_green_rank_one a r xs) hL hR
  rw [h]
  funext i j
  unfold addC
  rw [p3bs_rank_one_sandwich]

theorem p3bs_green_regularized_moments (a r : OmegaNode TreeN.zero) (xs : Child b → OmegaNode TreeN.zero)
    (z : QStar) (L R : COp b)
    (hL : mulC L (p3bsShiftedGram z (p3brGreenMatrix a xs)) = idC)
    (hR : mulC (p3bsShiftedGram z (p3brPinnedGreenMatrix a r xs)) R = idC) (k : TreeN) :
    let M := mulC L (p3brGreenMatrix a xs)
    let N := mulC (p3brPinnedGreenMatrix a r xs) R
    let D : COp b := fun i j => inv (omegaGreenUnitColumn a r r) *
      (sumC b (fun l => L i l * omegaGreenUnitColumn a (xs l) r) *
       sumC b (fun l => omegaGreenUnitColumn a (xs l) r * R l j))
    sumC b (fun i => p3bpPower M k i i) = sumC b (fun i => p3bpPower N k i i) +
      sumC b (fun i => p3bpPowerDelta M N D k i i) := by
  dsimp only
  exact p3bp_trace_power_delta _ _ _ (p3bs_green_regularized_difference a r xs z L R hL hR) k

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bsShiftedGram
#print axioms LocalStar.Rootless.p3bs_shifted_cross
#print axioms LocalStar.Rootless.p3bs_regularized_difference
#print axioms LocalStar.Rootless.p3bs_rank_one_sandwich
#print axioms LocalStar.Rootless.p3bs_green_regularized_difference
#print axioms LocalStar.Rootless.p3bs_green_regularized_moments
