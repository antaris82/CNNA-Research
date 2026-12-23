import Sync12Ordinal
import LagSigns
import Sync12Returns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
open CNNA.PaperELagCoding CNNA.PaperELag
open CNNA.PaperELag.Long hiding prior five
open CNNA.PaperFOutletLimit CNNA.PaperESync
namespace CNNA.PaperEPilot

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "L" => TreeN.PathLE
local notation "Word" => TreeN → Bool

theorem hit (t : TreeN) : ∃ v, L (s t) v ∧ L v (PaperEPrototype.five + t) ∧ cut v = true := by
  have a := TreeN.le_succ (s t)
  have b := TreeN.le_succ (s (s t))
  have c := TreeN.le_succ (s (s (s t)))
  have d := TreeN.le_succ (s (s (s (s t))))
  cases h₀ : cut (s t)
  case true => exact ⟨_,TreeN.le_refl _,TreeN.le_trans a (TreeN.le_trans b (TreeN.le_trans c d)),h₀⟩
  cases h₁ : cut (s (s t))
  case true => exact ⟨_,a,TreeN.le_trans b (TreeN.le_trans c d),h₁⟩
  cases h₂ : cut (s (s (s t)))
  case true => exact ⟨_,TreeN.le_trans a b,TreeN.le_trans c d,h₂⟩
  cases h₃ : cut (s (s (s (s t))))
  case true => exact ⟨_,TreeN.le_trans (TreeN.le_trans a b) c,d,h₃⟩
  exact ⟨_,TreeN.le_trans (TreeN.le_trans a b) (TreeN.le_trans c d),TreeN.le_refl _,
    cut_return apparatus.out t h₀ h₁ h₂ h₃⟩

theorem progress (t : TreeN) : L (s (prior cut (s t))) (prior cut (s (PaperEPrototype.five + t))) := by
  obtain ⟨v,hv,he,hc⟩ := hit t
  have hu := prior_mono cut (t:=s v) (v:=s (PaperEPrototype.five+t)) (TreeN.PathLE.succ_le _ _ he)
  rw [prior_succ cut v,hc] at hu
  exact TreeN.le_trans (TreeN.PathLE.succ_le _ _ (prior_mono cut hv)) hu

theorem sufficient (k : TreeN) : L k (prior cut (s (PaperEPrototype.five*k))) := by
  induction k with
  | nil => exact TreeN.zero_le _
  | cons c k ih =>
    cases c
    change L (s k) (prior cut (s (PaperEPrototype.five*s k)))
    rw [TreeN.mul_succ]
    exact TreeN.le_trans (TreeN.PathLE.succ_le _ _ ih) (progress (PaperEPrototype.five*k))

theorem unbounded : Unbounded cut :=
  fun k => ⟨_,TreeN.lt_of_succ_le (sufficient (s k))⟩

theorem bounded (k : TreeN) : ∃ t, L t (s (PaperEPrototype.five*k)) ∧ prior cut t = k := by
  cases k with
  | nil => exact ⟨o,TreeN.zero_le _,rfl⟩
  | cons c k =>
    cases c
    obtain ⟨v,hv,hc,hp⟩ := accepted_before cut (TreeN.lt_of_succ_le (sufficient (s k)))
    exact ⟨s v,TreeN.succ_le_of_lt hv,by rw [prior_succ,hc,hp]; rfl⟩

theorem attained (k : TreeN) : ∃ t, prior cut t = k := by
  obtain ⟨t,_,ht⟩ := bounded k
  exact ⟨t,ht⟩

theorem spacing {k t v : TreeN} (ht : Accepted cut k t) (hv : Accepted cut (s k) v) :
    v = s (s (s (s t))) ∨ v = s (s (s (s (s t)))) := by
  obtain ⟨a,b,c⟩ := cut_spacing t ht.1
  have e : prior cut (s (s (s (s t)))) = s k := by
    rw [prior_succ,c,prior_succ cut (s (s t)),b,prior_succ cut (s t),a,prior_succ cut t,ht.1,ht.2]
    rfl
  cases d : cut (s (s (s (s t))))
  · refine Or.inr (PaperESync.unique cut hv ⟨cut_return apparatus.out t a b c d,?_⟩)
    rw [prior_succ,d,e]
    rfl
  · exact Or.inl (PaperESync.unique cut hv ⟨d,e⟩)

theorem ratios (p : N) {a b e : Word} (hz : Mean (flag e) 𝟘)
    (ha : Captured p cut false a e) (hb : Captured p cut true b e) :
    Ratio a b lag100 (ratio C100) ∧ Ratio a b lag752 (ratio C752) :=
  PaperESync.returns p cut unbounded hz ha hb

end CNNA.PaperEPilot
