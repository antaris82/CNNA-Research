import LocalStar.ResponseFullLieTransport

open CSR CRing TField TOField FinSum LocalStar.FullLie
namespace LocalStar.Rootless

variable {b : TreeN}

def p3bpPower (A : COp b) : TreeN → COp b
  | [] => idC
  | _ :: k => mulC A (p3bpPower A k)

def p3bpPowerDelta (M N D : COp b) : TreeN → COp b
  | [] => zeroCO
  | _ :: k => addC (mulC M (p3bpPowerDelta M N D k)) (mulC D (p3bpPower N k))

theorem p3bp_power_delta (M N D : COp b) (h : M = addC N D) (k : TreeN) :
    p3bpPower M k = addC (p3bpPower N k) (p3bpPowerDelta M N D k) := by
  induction k with
  | nil =>
    funext i j
    change idC i j = idC i j + 𝟘
    exact (add_zero _).symm
  | cons c k ih =>
    change mulC M (p3bpPower M k) = addC (mulC N (p3bpPower N k))
      (addC (mulC M (p3bpPowerDelta M N D k)) (mulC D (p3bpPower N k)))
    rw [ih,mulC_add_right]
    have he : mulC M (p3bpPower N k) = addC (mulC N (p3bpPower N k)) (mulC D (p3bpPower N k)) := by
      rw [h,mulC_add_left]
    rw [he]
    funext i j
    change (_ + _) + _ = _ + (_ + _)
    rw [add_assoc,add_comm (mulC D (p3bpPower N k) i j) (mulC M (p3bpPowerDelta M N D k) i j)]

theorem p3bp_trace_power_delta (M N D : COp b) (h : M = addC N D) (k : TreeN) :
    sumC b (fun i => p3bpPower M k i i) =
      sumC b (fun i => p3bpPower N k i i) + sumC b (fun i => p3bpPowerDelta M N D k i i) := by
  rw [p3bp_power_delta M N D h k]
  exact sumC_add b _ _

theorem p3bp_rank_one_trace (A B : COp b) (u : Child b → QStar) (d : QStar) :
    sumC b (fun i => mulC (mulC A (fun j l => d * (u j * u l))) B i i) =
      sumC b (fun i => d * (sumC b (fun j => A i j * u j) * sumC b (fun j => u j * B j i))) := by
  apply sumC_congr
  intro i
  have h : ∀ l, mulC A (fun j l => d * (u j * u l)) i l =
      (d * sumC b (fun j => A i j * u j)) * u l := by
    intro l
    change sumC b (fun j => A i j * (d * (u j * u l))) = _
    calc
      _ = sumC b (fun j => (d * (A i j * u j)) * u l) := by
        apply sumC_congr
        intro j
        calc
          A i j * (d * (u j * u l)) = d * (A i j * (u j * u l)) := mul_left_comm _ _ _
          _ = (d * (A i j * u j)) * u l := by
            rw [mul_assoc d (A i j * u j) (u l),mul_assoc (A i j) (u j) (u l)]
      _ = _ := by rw [sumC_mul_right,sumC_mul_left]
  change sumC b (fun l => mulC A (fun j l => d * (u j * u l)) i l * B l i) = _
  have hh : ∀ l, mulC A (fun j l => d * (u j * u l)) i l * B l i =
      (d * sumC b (fun j => A i j * u j)) * (u l * B l i) := by
    intro l
    rw [h l,mul_assoc]
  rw [sumC_congr hh,sumC_mul_left,mul_assoc]

def p3bpRankOneMoment (M N : COp b) (u : Child b → QStar) (d : QStar) : COp b → TreeN → QStar
  | _, [] => 𝟘
  | A, _ :: k => p3bpRankOneMoment M N u d (mulC A M) k +
      sumC b (fun i => d * (sumC b (fun j => A i j * u j) *
        sumC b (fun j => u j * p3bpPower N k j i)))

theorem p3bp_rank_one_moment_aux (M N : COp b) (u : Child b → QStar) (d : QStar)
    (A : COp b) (k : TreeN) :
    sumC b (fun i => mulC A (p3bpPowerDelta M N (fun j l => d * (u j * u l)) k) i i) =
      p3bpRankOneMoment M N u d A k := by
  induction k generalizing A with
  | nil =>
    change sumC b (fun i => mulC A zeroCO i i) = 𝟘
    have hz : mulC A zeroCO = zeroCO := by
      funext i j
      change sumC b (fun l => A i l * 𝟘) = 𝟘
      exact sumC_eq_zero (fun l => mul_zero (A i l))
    rw [hz]
    exact sumC_zero b
  | cons c k ih =>
    let D : COp b := fun j l => d * (u j * u l)
    change sumC b (fun i => mulC A (addC (mulC M (p3bpPowerDelta M N D k))
      (mulC D (p3bpPower N k))) i i) = _
    rw [mulC_add_right]
    change sumC b (fun i => mulC A (mulC M (p3bpPowerDelta M N D k)) i i +
      mulC A (mulC D (p3bpPower N k)) i i) = _
    rw [sumC_add,← mulC_assoc A M (p3bpPowerDelta M N D k),← mulC_assoc A D (p3bpPower N k)]
    rw [ih (mulC A M)]
    unfold D
    rw [p3bp_rank_one_trace] <;> rfl

theorem p3bp_rank_one_relative_moments (M N : COp b) (u : Child b → QStar) (d : QStar)
    (h : M = addC N (fun j l => d * (u j * u l))) (k : TreeN) :
    sumC b (fun i => p3bpPower M k i i) = sumC b (fun i => p3bpPower N k i i) +
      p3bpRankOneMoment M N u d idC k := by
  rw [p3bp_trace_power_delta M N _ h k]
  have he := p3bp_rank_one_moment_aux M N u d idC k
  rw [idC_mulC] at he
  rw [he]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bpPower
#print axioms LocalStar.Rootless.p3bpPowerDelta
#print axioms LocalStar.Rootless.p3bp_power_delta
#print axioms LocalStar.Rootless.p3bp_trace_power_delta
#print axioms LocalStar.Rootless.p3bp_rank_one_trace
#print axioms LocalStar.Rootless.p3bpRankOneMoment
#print axioms LocalStar.Rootless.p3bp_rank_one_moment_aux
#print axioms LocalStar.Rootless.p3bp_rank_one_relative_moments
