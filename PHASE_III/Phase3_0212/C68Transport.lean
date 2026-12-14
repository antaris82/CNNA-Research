import LocalStar.BarycentricMetric
-- CL-68 (claim 22f59348047648a5a1f1d8d9f9acc767): accepted candidate C68Transport.lean, body verbatim.

open CSR CRing TField TOField ListOps

namespace LocalStar.SComplex
open FTree Ground Energy EdgeL1

variable {b : TreeN}
local notation "W" => Word (Child b)

structure C68Packet (b : TreeN) where
  src : Word (Child b)
  dst : Word (Child b)
  mass : QStar

def c68Marginal (atVertex : C68Packet b → W) (ls : List (C68Packet b)) (v : W) : QStar :=
  sumL ls (fun t => t.mass * pt (atVertex t) v)

structure C68Plan (p q : BaryPt b) where
  packets : List (C68Packet b)
  nonneg : ∀ t, InL t packets → 𝟘 ≤ t.mass
  source : ∀ v, p.coef.fn v = c68Marginal C68Packet.src packets v
  target : ∀ v, q.coef.fn v = c68Marginal C68Packet.dst packets v

def c68Cost (ls : List (C68Packet b)) : QStar :=
  sumL ls (fun t => t.mass * globalR t.src t.dst)

def c68Signed (t : C68Packet b) (e : W) : QStar :=
  t.mass * (ecoord t.src e + -ecoord t.dst e)

def c68Vertices (p q : BaryPt b) (ls : List (C68Packet b)) : List W :=
  appL (appL p.coef.supp q.coef.supp) (appL (mapL C68Packet.src ls) (mapL C68Packet.dst ls))

def c68Hull (p q : BaryPt b) (ls : List (C68Packet b)) : List W :=
  edgeCarrier (c68Vertices p q ls)

theorem c68_sum_marginal (atVertex : C68Packet b → W) (ls : List (C68Packet b))
    (p : BaryPt b) (hm : ∀ v, p.coef.fn v = c68Marginal atVertex ls v) (g : W → QStar) :
    sumL (dedupL (mapL atVertex ls)) (fun v => p.coef.fn v * g v) =
      sumL ls (fun t => t.mass * g (atVertex t)) := by
  let L := dedupL (mapL atVertex ls)
  calc
    _ = sumL L (fun v => sumL ls (fun t => t.mass * (pt (atVertex t) v * g v))) := by
      apply sumL_congr
      intro v _
      rw [hm v,c68Marginal,← sumL_mul_right]
      exact sumL_congr (fun t _ => mul_assoc _ _ _)
    _ = sumL ls (fun t => t.mass * g (atVertex t)) := by
      rw [sumL_swap]
      apply sumL_congr
      intro t ht
      rw [sumL_mul_left,sumL_pt_mem (nodup_dedupL _)]
      exact (mem_dedupL _ _).mpr (inL_mapL _ ht)

theorem c68_realize_marginal (atVertex : C68Packet b → W) (ls : List (C68Packet b))
    (p : BaryPt b) (hm : ∀ v, p.coef.fn v = c68Marginal atVertex ls v) (e : W) :
    realize p e = sumL ls (fun t => t.mass * ecoord (atVertex t) e) := by
  have hz : ∀ v, ¬ InL v (dedupL (mapL atVertex ls)) → p.coef.fn v = 𝟘 := by
    intro v hv
    rw [hm v,c68Marginal]
    apply sumL_eq_zero
    intro t ht
    rw [pt_ne,mul_zero]
    intro he
    exact hv ((mem_dedupL _ _).mpr (he ▸ inL_mapL atVertex ht))
  rw [realize_witness p (nodup_dedupL _) hz e]
  exact c68_sum_marginal atVertex ls p hm _

theorem c68_signed_sum {p q : BaryPt b} (r : C68Plan p q) (e : W) :
    realize p e + -realize q e = sumL r.packets (fun t => c68Signed t e) := by
  rw [c68_realize_marginal _ _ p r.source,c68_realize_marginal _ _ q r.target,← sumL_sub]
  apply sumL_congr
  intro t _
  rw [c68Signed,left_distrib,mul_neg]

theorem c68_hull_bdist (p q : BaryPt b) (ls : List (C68Packet b)) :
    bdist p q = sumL (c68Hull p q ls) (fun e => abs (realize p e + -realize q e)) := by
  apply bdist_witness p q (Green.nodup_nubL _)
  · intro e he
    apply (realizePot p).vanish
    intro hm
    obtain ⟨v,hv,he'⟩ := (inL_bindL_iff sufs _ e).mp hm
    exact he (mem_edgeCarrier (inL_appL_left _ (inL_appL_left _ hv)) he')
  · intro e he
    apply (realizePot q).vanish
    intro hm
    obtain ⟨v,hv,he'⟩ := (inL_bindL_iff sufs _ e).mp hm
    exact he (mem_edgeCarrier (inL_appL_left _ (inL_appL_right _ hv)) he')

theorem c68_hull_cost {p q : BaryPt b} (r : C68Plan p q) :
    c68Cost r.packets = sumL (c68Hull p q r.packets) (fun e => sumL r.packets (fun t => abs (c68Signed t e))) := by
  unfold c68Cost
  rw [sumL_swap]
  apply sumL_congr
  intro t ht
  have hs : InL t.src (c68Vertices p q r.packets) :=
    inL_appL_right _ (inL_appL_left _ (inL_mapL C68Packet.src ht))
  have hd : InL t.dst (c68Vertices p q r.packets) :=
    inL_appL_right _ (inL_appL_right _ (inL_mapL C68Packet.dst ht))
  rw [globalR_coord_sum hs hd,← sumL_mul_left]
  apply sumL_congr
  intro e _
  rw [c68Signed,abs_mul,abs_of_zero_le (r.nonneg t ht)]
  change t.mass * (dcoord t.dst t.src e * dcoord t.dst t.src e) =
    t.mass * abs (ind (memB e (sufs t.src)) + -ind (memB e (sufs t.dst)))
  rw [abs_ind_sub]
  rfl

theorem c68_abs_sum_le {ι : Type} (ls : List ι) (f : ι → QStar) :
    abs (sumL ls f) ≤ sumL ls (fun j => abs (f j)) := by
  induction ls with
  | nil => exact le_of_eq abs_zero
  | cons j ls ih =>
    exact le_trans (abs_add _ _) (add_le_add_left _ ih)

theorem c68_cost_lower {p q : BaryPt b} (r : C68Plan p q) :
    bdist p q ≤ c68Cost r.packets := by
  rw [c68_hull_bdist p q r.packets,c68_hull_cost r]
  apply sumL_le
  intro e _
  rw [c68_signed_sum r]
  exact c68_abs_sum_le _ _

def c68NoCounterflow (ls : List (C68Packet b)) : Prop :=
  ∀ e : W, (∀ t, InL t ls → 𝟘 ≤ c68Signed t e) ∨ (∀ t, InL t ls → c68Signed t e ≤ 𝟘)

theorem c68_cut_exact {p q : BaryPt b} (r : C68Plan p q)
    (h : c68NoCounterflow r.packets) (e : W) :
    abs (realize p e + -realize q e) = sumL r.packets (fun t => abs (c68Signed t e)) := by
  rw [c68_signed_sum r]
  rcases h e with hp | hn
  · rw [abs_of_zero_le (sumL_nonneg hp)]
    exact sumL_congr (fun t ht => (abs_of_zero_le (hp t ht)).symm)
  · have hh : ∀ t, InL t r.packets → Nonneg (-(c68Signed t e)) := by
      intro t ht
      have he := hn t ht
      change Nonneg (𝟘 + -c68Signed t e) at he
      rwa [zero_add] at he
    have hs : Nonneg (-(sumL r.packets (fun t => c68Signed t e))) := by
      rw [← sumL_neg]
      exact nonneg_of_zero_le (sumL_nonneg (fun t ht => zero_le_of_nonneg (hh t ht)))
    rw [abs_of_nonpos hs,← sumL_neg]
    exact sumL_congr (fun t ht => (abs_of_nonpos (hh t ht)).symm)

theorem c68_exact_of_no_counterflow {p q : BaryPt b} (r : C68Plan p q)
    (h : c68NoCounterflow r.packets) : bdist p q = c68Cost r.packets := by
  rw [c68_hull_bdist p q r.packets,c68_hull_cost r]
  exact sumL_congr (fun e _ => c68_cut_exact r h e)

end LocalStar.SComplex

