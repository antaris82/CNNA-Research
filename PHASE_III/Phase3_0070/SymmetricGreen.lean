import Phase3_0069.RegularizedGreen

open CSR CRing TField TOField FinSum LocalStar.FullLie
namespace LocalStar.Rootless

variable {b : TreeN}

def p3btMatrixAction (M : COp b) (u : Child b → QStar) (i : Child b) : QStar :=
  sumC b (fun j => M i j * u j)

theorem p3bt_matrix_action_id (u : Child b → QStar) : p3btMatrixAction idC u = u := by
  funext i
  exact sumC_delta_mul' i u

theorem p3bt_matrix_action_mul (A B : COp b) (u : Child b → QStar) :
    p3btMatrixAction (mulC A B) u = p3btMatrixAction A (p3btMatrixAction B u) := by
  funext i
  change sumC b (fun l => sumC b (fun m => A i m * B m l) * u l) =
    sumC b (fun m => A i m * sumC b (fun l => B m l * u l))
  rw [sumC_congr (fun l => (sumC_mul_right b (u l) (fun m => A i m * B m l)).symm),sumC_swap]
  apply sumC_congr
  intro m
  rw [← sumC_mul_left]
  exact sumC_congr (fun l => mul_assoc _ _ _)

theorem p3bt_matrix_action_add (A B : COp b) (u : Child b → QStar) :
    p3btMatrixAction (addC A B) u = fun i => p3btMatrixAction A u i + p3btMatrixAction B u i := by
  funext i
  change sumC b (fun j => (A i j + B i j)*u j) =
    sumC b (fun j => A i j*u j) + sumC b (fun j => B i j*u j)
  rw [← sumC_add]
  exact sumC_congr (fun j => right_distrib _ _ _)

theorem p3bt_matrix_action_smul (A : COp b) (u : Child b → QStar) (z : QStar) :
    p3btMatrixAction (smulC z A) u = fun i => z * p3btMatrixAction A u i := by
  funext i
  change sumC b (fun j => (z*A i j)*u j) = z * sumC b (fun j => A i j*u j)
  rw [← sumC_mul_left]
  exact sumC_congr (fun j => mul_assoc _ _ _)

theorem p3bt_matrix_action_scale (A : COp b) (u : Child b → QStar) (z : QStar) :
    p3btMatrixAction A (fun j => z*u j) = fun i => z*p3btMatrixAction A u i := by
  funext i
  change sumC b (fun j => A i j*(z*u j)) = z*sumC b (fun j => A i j*u j)
  rw [← sumC_mul_left]
  exact sumC_congr (fun j => mul_left_comm _ _ _)

theorem p3bt_matrix_action_rank (u v : Child b → QStar) (d : QStar) :
    p3btMatrixAction (fun i j => d*(u i*u j)) v = fun i => (d*ChildModule.dot u v)*u i := by
  funext i
  change sumC b (fun j => (d*(u i*u j))*v j) = (d*sumC b (fun j => u j*v j))*u i
  calc
    _ = sumC b (fun j => (d*u i)*(u j*v j)) := by
      apply sumC_congr
      intro j
      rw [← mul_assoc d (u i) (u j),mul_assoc (d*u i) (u j) (v j)]
    _ = (d*u i)*sumC b (fun j => u j*v j) := sumC_mul_left b _ _
    _ = _ := mul_right_comm _ _ _

theorem p3bt_shifted_rank_update (z : QStar) (M N D : COp b) (h : M = addC N D) :
    p3bsShiftedGram z M = addC (p3bsShiftedGram z N) (smulC z D) := by
  rw [h]
  funext i j
  change idC i j + z*(N i j + D i j) = (idC i j + z*N i j) + z*D i j
  rw [left_distrib,add_assoc]

def p3btRegularizedFactor (z d : QStar) (R : COp b) (u : Child b → QStar) : QStar :=
  𝟙 + z*(d*ChildModule.dot u (p3btMatrixAction R u))

theorem p3bt_regularized_factor_pos (z d : QStar) (R : COp b) (u : Child b → QStar)
    (hz : 𝟘 ≤ z) (hd : 𝟘 ≤ d) (hu : 𝟘 ≤ ChildModule.dot u (p3btMatrixAction R u)) :
    𝟘 < p3btRegularizedFactor z d R u := by
  unfold p3btRegularizedFactor
  exact TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right (TOField.mul_nonneg hz (TOField.mul_nonneg hd hu)))

theorem p3bt_regularized_coefficient_pos (z d : QStar) (R : COp b) (u : Child b → QStar)
    (hz : 𝟘 ≤ z) (hd : 𝟘 < d) (hu : 𝟘 ≤ ChildModule.dot u (p3btMatrixAction R u)) :
    𝟘 < d * inv (p3btRegularizedFactor z d R u) :=
  TOField.mul_pos hd (TOField.inv_pos (p3bt_regularized_factor_pos z d R u hz (TOField.le_of_lt hd) hu))

theorem p3bt_regularized_vector (z d : QStar) (M N L R : COp b) (u : Child b → QStar)
    (h : M = addC N (fun i j => d*(u i*u j)))
    (hL : mulC L (p3bsShiftedGram z M) = idC)
    (hR : mulC (p3bsShiftedGram z N) R = idC) :
    p3btMatrixAction R u = fun i => p3btRegularizedFactor z d R u * p3btMatrixAction L u i := by
  have hn : p3btMatrixAction (p3bsShiftedGram z N) (p3btMatrixAction R u) = u := by
    rw [← p3bt_matrix_action_mul,hR,p3bt_matrix_action_id]
  have hm : p3btMatrixAction (p3bsShiftedGram z M) (p3btMatrixAction R u) =
      fun i => p3btRegularizedFactor z d R u*u i := by
    rw [p3bt_shifted_rank_update z M N _ h,p3bt_matrix_action_add,hn,p3bt_matrix_action_smul,p3bt_matrix_action_rank]
    funext i
    dsimp only [p3btRegularizedFactor]
    rw [right_distrib,one_mul,mul_assoc z (d*ChildModule.dot u (p3btMatrixAction R u)) (u i)]
  have hl : p3btMatrixAction L (p3btMatrixAction (p3bsShiftedGram z M) (p3btMatrixAction R u)) = p3btMatrixAction R u := by
    rw [← p3bt_matrix_action_mul,hL,p3bt_matrix_action_id]
  rw [hm,p3bt_matrix_action_scale] at hl
  exact hl.symm

theorem p3bt_regularized_vector_scaled (z d : QStar) (M N L R : COp b) (u : Child b → QStar)
    (h : M = addC N (fun i j => d*(u i*u j)))
    (hL : mulC L (p3bsShiftedGram z M) = idC)
    (hR : mulC (p3bsShiftedGram z N) R = idC)
    (hn : p3btRegularizedFactor z d R u ≠ 𝟘) (i : Child b) :
    p3btMatrixAction L u i = inv (p3btRegularizedFactor z d R u)*p3btMatrixAction R u i := by
  have hv := congrArg (fun f : Child b → QStar => f i) (p3bt_regularized_vector z d M N L R u h hL hR)
  change p3btMatrixAction R u i = p3btRegularizedFactor z d R u*p3btMatrixAction L u i at hv
  rw [hv,← mul_assoc,inv_mul_cancel' hn,one_mul]

theorem p3bt_regularized_symmetric_rank (z d : QStar) (M N L R : COp b) (u : Child b → QStar)
    (h : M = addC N (fun i j => d*(u i*u j)))
    (hL : mulC L (p3bsShiftedGram z M) = idC)
    (hR : mulC (p3bsShiftedGram z N) R = idC)
    (hs : ∀ i j, R i j = R j i) (hn : p3btRegularizedFactor z d R u ≠ 𝟘) :
    mulC L M = addC (mulC N R) (fun i j => (d*inv (p3btRegularizedFactor z d R u))*
      (p3btMatrixAction R u i * p3btMatrixAction R u j)) := by
  have he := p3bs_regularized_difference z M N _ L R h hL hR
  rw [he]
  funext i j
  unfold addC
  rw [p3bs_rank_one_sandwich]
  have hr : sumC b (fun l => u l*R l j) = p3btMatrixAction R u j := by
    unfold p3btMatrixAction
    apply sumC_congr
    intro l
    rw [hs l j,mul_comm]
  rw [hr]
  change mulC N R i j + d*(p3btMatrixAction L u i*p3btMatrixAction R u j) = _
  rw [p3bt_regularized_vector_scaled z d M N L R u h hL hR hn i, mul_assoc (inv (p3btRegularizedFactor z d R u)), ← mul_assoc d]

theorem p3bt_green_symmetric_moments (a r : OmegaNode TreeN.zero) (xs : Child b → OmegaNode TreeN.zero)
    (z : QStar) (L R : COp b)
    (hL : mulC L (p3bsShiftedGram z (p3brGreenMatrix a xs)) = idC)
    (hR : mulC (p3bsShiftedGram z (p3brPinnedGreenMatrix a r xs)) R = idC)
    (hs : ∀ i j, R i j = R j i)
    (hn : p3btRegularizedFactor z (inv (omegaGreenUnitColumn a r r)) R (fun i => omegaGreenUnitColumn a (xs i) r) ≠ 𝟘) (k : TreeN) :
    let M := mulC L (p3brGreenMatrix a xs)
    let N := mulC (p3brPinnedGreenMatrix a r xs) R
    let u := fun i => omegaGreenUnitColumn a (xs i) r
    let d := inv (omegaGreenUnitColumn a r r)
    sumC b (fun i => p3bpPower M k i i) = sumC b (fun i => p3bpPower N k i i) +
      p3bpRankOneMoment M N (p3btMatrixAction R u) (d*inv (p3btRegularizedFactor z d R u)) idC k := by
  dsimp only
  exact p3bp_rank_one_relative_moments _ _ _ _ (p3bt_regularized_symmetric_rank z _ _ _ _ _ _ (p3br_green_rank_one a r xs) hL hR hs hn) k

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3btMatrixAction
#print axioms LocalStar.Rootless.p3bt_matrix_action_id
#print axioms LocalStar.Rootless.p3bt_matrix_action_mul
#print axioms LocalStar.Rootless.p3bt_matrix_action_add
#print axioms LocalStar.Rootless.p3bt_matrix_action_smul
#print axioms LocalStar.Rootless.p3bt_matrix_action_scale
#print axioms LocalStar.Rootless.p3bt_matrix_action_rank
#print axioms LocalStar.Rootless.p3bt_shifted_rank_update
#print axioms LocalStar.Rootless.p3btRegularizedFactor
#print axioms LocalStar.Rootless.p3bt_regularized_vector
#print axioms LocalStar.Rootless.p3bt_regularized_vector_scaled
#print axioms LocalStar.Rootless.p3bt_regularized_symmetric_rank
#print axioms LocalStar.Rootless.p3bt_green_symmetric_moments

#print axioms LocalStar.Rootless.p3bt_regularized_factor_pos
#print axioms LocalStar.Rootless.p3bt_regularized_coefficient_pos
