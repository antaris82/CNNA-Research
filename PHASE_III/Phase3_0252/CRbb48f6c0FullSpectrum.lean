import Phase3_0252.CRbb48f6c0PairSpectrum
import Phase3_0252.CRbb48f6c0ContactCharacters

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.LoopCharacters
open CNNA.FeedbackLaw CNNA.WeightedPair CNNA.PairedRadiation

namespace CNNA.PairSpectrum

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "P" => r240Powers
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem halves (n : TreeN) : ∃ k, n = k+k ∨ n = s (k+k) := by
    induction n with
    | nil => exact ⟨o,Or.inl rfl⟩
    | cons h n ih =>
      cases h
      obtain ⟨k,hk⟩ := ih
      change ∃ j, s n = j+j ∨ s n = s (j+j)
      rcases hk with he|he
      · exact ⟨k,Or.inr (congrArg s he)⟩
      · refine ⟨s k,Or.inl ?_⟩
        rw [TreeN.succ_add,TreeN.add_succ,he]

theorem join (f : TreeN → F) (L : F) (he : ConvergesTo (fun k => f (k+k)) L)
    (ho : ConvergesTo (fun k => f (s (k+k))) L) : ConvergesTo f L := by
    intro k
    obtain ⟨i,hi⟩ := he k
    obtain ⟨j,hj⟩ := ho k
    let m := i+j
    refine ⟨m+m,?_⟩
    intro n hn
    obtain ⟨u,hu⟩ := halves n
    have hm : TreeN.PathLE m u := by
        apply TreeN.le_of_not_lt
        intro hl
        have h₁ := TreeN.add_le_add_right (s u) (TreeN.succ_le_of_lt hl)
        have h₂ := TreeN.add_le_add_left m (TreeN.succ_le_of_lt hl)
        have hs := TreeN.le_trans (TreeN.le_trans h₁ h₂) hn
        rw [TreeN.succ_add,TreeN.add_succ] at hs
        apply TreeN.not_lt_of_le hs
        rcases hu with hu|hu
        · rw [hu]
          exact TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)
        · rw [hu]
          exact TreeN.lt_succ_self _
    rcases hu with hu|hu
    · rw [hu]
      exact hi u (TreeN.le_trans (TreeN.le_add_right i j) hm)
    · rw [hu]
      exact hj u (TreeN.le_trans (TreeN.le_add_left j i) hm)

theorem join_complex (f : TreeN → C) (L : C) (he : CConverges (fun k => f (k+k)) L)
    (ho : CConverges (fun k => f (s (k+k))) L) : CConverges f L :=
    ⟨join _ _ he.1 ho.1,join _ _ he.2 ho.2⟩

variable (p : N) (c : Ports) (b : TreeN)
local notation "U" => cl104U p c.g.first c.k
local notation "r" => nativeOutletSurvival b

theorem all_prefixes (z : C) (hz : r173RotationUnit z) (hand weak first : Bool) :
    ∃ L, CConverges (fun n => csum (omegaChildPrefix n)
        (term p c b z hand (orders weak first))) L ∧ L ≠ czero ∧
        M (momentDenominator (r*r) z) L = numer b z hand first (follow weak first) := by
    obtain ⟨L,hL,hne,he⟩ := every_frequency b p c z hz hand weak first
    refine ⟨L,join_complex _ _ hL ?_,hne,he⟩
    let t := mode hand (shape b first)
    have h := cconverges_const_mul t _ _ (tail b z hz)
    rw [cmul_zero] at h
    have hc := cconverges_add _ _ _ _ h hL
    have hzero : cadd czero L = L := by
        simp only [cadd,c106Add,czero,zero_add]
    rw [hzero] at hc
    have eq : (fun n => csum (omegaChildPrefix (s (n+n)))
        (term p c b z hand (orders weak first))) =
        (fun n => cadd (M t (P (csq (ratio b z)) n)) (finite p c b z hand weak first n)) := by
        funext n
        rw [odd_window,r173Rotation_mul_comm]
    rw [eq]
    exact hc

def spectrum (z : C) (d : TreeN → Bool) (v : Plane) : Prop :=
    CConverges (fun n => (channels (transform p c b z d n)).1) v.1 ∧
    CConverges (fun n => (channels (transform p c b z d n)).2) v.2

theorem unique_limit (f : TreeN → C) {x y : C} (hx : CConverges f x)
    (hy : CConverges f y) : x = y :=
    Prod.ext (TreeR.limit_unique hx.1 hy.1) (TreeR.limit_unique hx.2 hy.2)

theorem no_pure_spectrum (z : C) (hz : r173RotationUnit z)
    (weak : Bool) (d : TreeN → Bool) (hd : follows p c b weak U d) :
    ∃ v, spectrum p c b z d v ∧ v.1 ≠ czero ∧ v.2 ≠ czero ∧
        ∀ w, spectrum p c b z d w → w = v := by
    have e : d = orders weak (d o) := funext
        (FeedbackLaw.unique p c b weak (d o) d U (bank_clean p c) (bank_empty p c)
          (bank_positive p c) rfl hd)
    obtain ⟨x,hx,nx,_⟩ := all_prefixes p c b z hz false weak (d o)
    obtain ⟨y,hy,ny,_⟩ := all_prefixes p c b z hz true weak (d o)
    have h : spectrum p c b z d (x,y) := by
        unfold spectrum
        simp only [channels_transform]
        rw [e]
        exact ⟨hx,hy⟩
    exact ⟨(x,y),h,nx,ny,fun w hw => Prod.ext
        (unique_limit _ hw.1 h.1) (unique_limit _ hw.2 h.2)⟩

end CNNA.PairSpectrum
