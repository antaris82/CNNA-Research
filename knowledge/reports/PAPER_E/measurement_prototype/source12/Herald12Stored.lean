import Contact12Event
import Herald12Pairs

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEHerald CNNA.PaperEClock CNNA.PaperEPadding
open CNNA.PaperEWindow CNNA.PaperETemporal.GateLedger
open CNNA.PaperELag.Long CNNA.NullScreen CNNA.PaperESpace
namespace CNNA.PaperETrigger
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "L" => TreeN.PathLE
local notation "M" => CNNA.PaperESource.Machine
local notation "A" => CNNA.PaperEActivation.Bench
local notation "V" => R175Coordinates
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} {X : Type}

theorem exhausted (g : FFLateralSite) (U : X → X) (y : X → F) (K : F)
    (x : X) (h b : TreeN) : (watch p g U y K x h (h+b)).free = [] := by
  induction b with
  | nil =>
    have e := remains g U y K p x h o
    rw [TreeN.add_zero] at e
    change (watch p g U y K x h (h+o)).free = []
    rw [TreeN.add_zero]
    exact e
  | cons a b ih =>
    cases a
    change (watch p g U y K x h (h+s b)).free = []
    rw [TreeN.add_succ]
    change (fire g U y K (watch p g U y K x h (h+b))).free = []
    rw [fire,ih]

theorem free_iff (g : FFLateralSite) (U : X → X) (y : X → F) (K : F)
    (x : X) (h t : TreeN) : (watch p g U y K x h t).free ≠ [] ↔ L (s t) h := by
  constructor
  · intro hn
    rcases TreeN.le_or_lt h t with hb|hb
    · obtain ⟨b,rfl⟩ := TreeN.exists_of_le hb
      exact False.elim (hn (exhausted g U y K x h b))
    exact TreeN.succ_le_of_lt hb
  · intro ht
    obtain ⟨b,hb⟩ := TreeN.exists_of_le ht
    rw [hb,TreeN.succ_add,← TreeN.add_succ,remains]
    exact List.cons_ne_nil _ _

def freshLamp (j : FFLateralSite) (v w : Monitor p X) :=
  v.free ≠ [] ∧ lamp p j (atAge p j w.past o) = 𝟙

variable {c : CNNA.SixArm.Site} (m : M p c) (g : FFLateralSite) (n : TreeN)
    (r : Setup p) (d : TreeN → TreeN) (j : FFLateralSite) (K : F) (y : A p → F)

def marked (t : TreeN) :=
  let v := joint m g n r d j K y (variableBudget r.a r.b n d)
  freshLamp j (v t) (v (s t))

theorem mark_iff (t : TreeN) : marked m g n r d j K y t ↔
    record m g n r d j K y (variableBudget r.a r.b n d) t := by
  dsimp only [marked,freshLamp,record,savedCell,joint]
  rw [TreeN.add_zero,free_iff]

variable {e : F}

theorem align_lamps (he : margin e) (hk : 𝟘 ≤ K) (hf : 𝟙 ≤ K*lower e)
    (hy : errorBound m g n r d y e) :
    aligned n d (marked m g n r d j K y) :=
  fun t => (mark_iff m g n r d j K y t).trans (alignment m g n r d j K y he hk hf hy t)

theorem lamp_counts (he : margin e) (hk : 𝟘 ≤ K) (hf : 𝟙 ≤ K*lower e)
    (hy : errorBound m g (coverage n reach) r d y e) {k : TreeN}
    (ht : Test r n d k) :
    Counts r n d (marked m g (coverage n reach) r d j K y) k :=
  from_test r n d _ ht (align_lamps m g _ r d j K y he hk hf hy)

theorem lamp_time (he : margin e) (hk : 𝟘 ≤ K) (hf : 𝟙 ≤ K*lower e)
    (hy : errorBound m g n r d y e) {k l t v : TreeN}
    (ha : ordinal (marked m g n r d j K y) k t)
    (hb : ordinal (marked m g n r d j K y) (k+l) v)
    (Λ : Lorentz) (z : V) (x : F) (i : Bool)
    (f : TreeN → F) (h : ∀ a b, f (a+b) = f a+f b) :
    let a := joint m g n r d j K y (variableBudget r.a r.b n d)
    let Y := fun t => samplePoint Λ z x i (a (s t)).data
    interval (Y t) (Y v) = num (distance d k l)*num (distance d k l) ∧
    f u * (metric (delta z (Y v)) (Λ.run unitTime) + -metric (delta z (Y t)) (Λ.run unitTime)) =
      f (distance d k l) := by
  dsimp only
  rw [untouched,untouched]
  exact time_from_tags r n d (align_lamps m g n r d j K y he hk hf hy) ha hb Λ z x i f h

theorem one_gain (he : margin e) (hg : gain r) (hκ : 𝟙 < r.κ) :
    ∃ w : F, 𝟘 ≤ w ∧ 𝟙 < w*lower e ∧
      ∀ k, ∃ B, ∀ b, L B b → ∃ D, ∀ goal,
        let a := paced (gaps D) goal
        let z := coverage b reach
        Scheduled r z a ∧
        ∀ v, errorBound m g z r a v e →
          aligned z a (marked m g z r a j w v) ∧ Counts r b a (marked m g z r a j w v) k := by
  obtain ⟨w,hw,hf⟩ := margin_gain he
  refine ⟨w,hw,hf,fun k => ?_⟩
  obtain ⟨B,hB⟩ := paced_checkpoints r hg hκ k
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨D,hD⟩ := hB b hb
  refine ⟨D,fun goal => ?_⟩
  have ht := (hD goal).1
  exact ⟨ht.1,fun v hv => ⟨align_lamps m g _ r _ j w v he hw (TreeR.le_of_lt hf) hv,
    lamp_counts m g b r _ j w v he hw (TreeR.le_of_lt hf) hv ht⟩⟩

end CNNA.PaperETrigger
