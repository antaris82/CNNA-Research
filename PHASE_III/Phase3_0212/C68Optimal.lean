import Phase3_0212.C68Matcher
-- CL-68 (claim 22f59348047648a5a1f1d8d9f9acc767): accepted candidate C68Optimal.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField ListOps
open TreeN (PathLE PathLT)

namespace LocalStar.SComplex
open FTree Ground
variable {b : TreeN}
local notation "W" => Word (Child b)
local notation "ℓ" => LocalStar.countL

def c68MassList (f : W → QStar) : List W → List (C68Mass b)
  | [] => []
  | v::vs => if h : 𝟘 < f v then ⟨v,f v,h⟩ :: c68MassList f vs else c68MassList f vs

theorem c68_mass_list_load (f : W → QStar) (hf : ∀ v, 𝟘 ≤ f v) (L : List W) (g : W → QStar) :
    c68Load (c68MassList f L) g = sumL L (fun v => f v * g v) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [c68MassList]
    by_cases h : 𝟘 < f v
    · rw [dite_eq_left h]
      change f v * g v + c68Load (c68MassList f L) g = f v * g v + _
      rw [ih]
    · rw [dite_eq_right h,ih]
      change _ = f v * g v + _
      rw [le_antisymm (le_of_not_lt h) (hf v),zero_mul,zero_add]

theorem c68_mass_list_location (f : W → QStar) (L : List W) {x : C68Mass b}
    (h : InL x (c68MassList f L)) : InL x.vertex L := by
  induction L with
  | nil => exact h.elim
  | cons v L ih =>
    rw [c68MassList] at h
    split at h
    · exact h.elim (fun e => e.symm ▸ Or.inl rfl) (fun ht => Or.inr (ih ht))
    · exact Or.inr (ih h)

def c68Atoms (p : BaryPt b) : List (C68Mass b) :=
  c68MassList p.coef.fn (dedupL p.coef.supp)

theorem c68_atoms_total (p : BaryPt b) : c68Load (c68Atoms p) (fun _ => 𝟙) = 𝟙 := by
  unfold c68Atoms
  rw [c68_mass_list_load _ p.nonneg]
  exact (sumL_congr (fun _ _ => mul_one _)).trans p.total_one

theorem c68_atoms_marginal (p : BaryPt b) (v : W) :
    c68Load (c68Atoms p) (fun u => pt u v) = p.coef.fn v := by
  unfold c68Atoms
  rw [c68_mass_list_load _ p.nonneg]
  rw [sumL_congr (g := fun u => p.coef.fn u * pt v u) (fun u _ => by rw [pt_comm u v])]
  letI : Decidable (InL v (dedupL p.coef.supp)) :=
    decidable_of_iff (memB v (dedupL p.coef.supp) = true) (memB_iff v (dedupL p.coef.supp))
  by_cases h : InL v (dedupL p.coef.supp)
  · exact sumL_mul_pt (nodup_dedupL _) h _
  · rw [sumL_congr (g := fun u => pt v u * p.coef.fn u) (fun _ _ => mul_comm _ _),
      sumL_pt_not_mem (nodup_dedupL _) h]
    exact (p.coef.vanish v (fun hv => h ((mem_dedupL _ _).mpr hv))).symm

def c68OptimalPackets (p q : BaryPt b) : List (C68Packet b) :=
  c68Solve (ℓ (c68Atoms p) + ℓ (c68Atoms q)) (c68Atoms p) (c68Atoms q)

theorem c68_optimal_matching (p q : BaryPt b) :
    C68Matching (c68Atoms p) (c68Atoms q) (c68OptimalPackets p q) :=
  c68_match_with_fuel _ _ _ (TreeN.le_refl _) ((c68_atoms_total p).trans (c68_atoms_total q).symm)

def c68OptimalPlan (p q : BaryPt b) : C68Plan p q where
  packets := c68OptimalPackets p q
  nonneg := (c68_optimal_matching p q).nonneg
  source := fun v => (c68_atoms_marginal p v).symm.trans ((c68_optimal_matching p q).source v).symm
  target := fun v => (c68_atoms_marginal q v).symm.trans ((c68_optimal_matching p q).target v).symm

theorem c68_optimal_endpoint_support (p q : BaryPt b) {t : C68Packet b}
    (h : InL t (c68OptimalPackets p q)) :
    InL t.src p.coef.supp ∧ InL t.dst q.coef.supp := by
  obtain ⟨a,ha,hs⟩ := (c68_optimal_matching p q).src_old t h
  obtain ⟨d,hd,ht⟩ := (c68_optimal_matching p q).dst_old t h
  exact ⟨hs ▸ (mem_dedupL _ _).mp (c68_mass_list_location _ _ ha),
    ht ▸ (mem_dedupL _ _).mp (c68_mass_list_location _ _ hd)⟩


theorem c68_optimal_cut_exact (p q : BaryPt b) (e : W) :
    abs (realize p e + -realize q e) =
      sumL (c68OptimalPlan p q).packets (fun t => abs (c68Signed t e)) :=
  c68_cut_exact (c68OptimalPlan p q) (c68_optimal_matching p q).noCounterflow e

theorem c68_optimal_exact (p q : BaryPt b) :
    c68Cost (c68OptimalPlan p q).packets = bdist p q :=
  (c68_exact_of_no_counterflow (c68OptimalPlan p q) (c68_optimal_matching p q).noCounterflow).symm

theorem c68_optimal_least (p q : BaryPt b) (r : C68Plan p q) :
    c68Cost (c68OptimalPlan p q).packets ≤ c68Cost r.packets := by
  rw [c68_optimal_exact]
  exact c68_cost_lower r

theorem c68_solve_count (fuel : TreeN) (L R : List (C68Mass b)) :
    PathLE (ℓ (c68Solve fuel L R)) fuel := by
  induction fuel generalizing L R with
  | nil => exact TreeN.le_refl _
  | cons c fuel ih =>
    rw [c68Solve]
    cases c68Choose L R with
    | none => exact TreeN.zero_le _
    | some s => exact TreeN.PathLE.succ_le _ _ (ih _ _)

theorem c68_optimal_packet_count (p q : BaryPt b) :
    PathLE (ℓ (c68OptimalPackets p q)) (ℓ (c68Atoms p) + ℓ (c68Atoms q)) :=
  c68_solve_count _ _ _

end LocalStar.SComplex

