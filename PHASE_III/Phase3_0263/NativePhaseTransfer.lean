import Phase3_0263.NativePhaseLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric CNNA.NativePhaseLinear CNNA.NativePhaseCayley CNNA.NativePhaseCompare CNNA.NativePhaseLimit
namespace CNNA.NativePhaseTransfer
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "P" => r240Powers
local notation "t" => omegaRealTwo
local notation "s" => TreeN.succ
local notation "E" => (fun j => ofQ (eps (K := QStar) j))
local notation "L" => TreeN.PathLE

def err (z : C) (n : TreeN) (a x : F) : F :=
  count n*dist z (tangent a)+t*(count n*(a*a))+absR (count n*a+ -x)

theorem close_reference (z : C) (hz : r173RotationUnit z) (n : TreeN) (a x l : F)
    (ha : 𝟘 ≤ a) (hx : 𝟘 ≤ x) (hl : PhaseLimit x l) :
    (P z n).1 ≤ l+err z n a x ∧ l ≤ (P z n).1+err z n a x := by
  let b := x*x+t*((count n*a)*(count n*a))
  have late (k : TreeN) : ∃ j, referenceReal x j ≤ l+E (s k) ∧
      l ≤ referenceReal x j+E (s k) ∧ b*E j ≤ E (s k) := by
    obtain ⟨i,hi⟩ := hl (s k)
    obtain ⟨m,hm⟩ := scaled_eps_limit b (s k)
    let j := TreeN.maxN i m
    have h1 := hi j (TreeN.le_maxN_left i m)
    have h2 := (hm j (TreeN.le_maxN_right i m)).1
    rw [zero_add] at h2
    exact ⟨j,h1.1,h1.2,h2⟩
  have reorder (v e r : F) : (v+e)+(r+e) = v+r+(e+e) := by rw [add_add_add_comm]
  constructor
  · apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj,hj',hb⟩ := late k
    have hd := compare_reference z hz n a x ha hx j
    change dist (P z n) (reference x j) ≤ err z n a x+b*E j at hd
    have h := TreeR.le_trans (re_le (P z n) (reference x j))
      (TreeR.add_le_add hj (TreeR.le_trans hd (TreeR.add_le_add_left _ hb)))
    rw [reorder,eps_half] at h
    exact h
  · apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj,hj',hb⟩ := late k
    have hd := compare_reference z hz n a x ha hx j
    change dist (P z n) (reference x j) ≤ err z n a x+b*E j at hd
    have h := TreeR.le_trans hj' (TreeR.add_le_add_right _
      (TreeR.le_trans (re_ge (P z n) (reference x j))
        (TreeR.add_le_add_left _ (TreeR.le_trans hd (TreeR.add_le_add_left _ hb)))))
    rw [add_assoc,add_assoc,eps_half,← add_assoc] at h
    exact h

theorem abs_close (v x e : F) (he : 𝟘 ≤ e) (h : v ≤ x+e) (h' : x ≤ v+e) :
    absR (v+ -x) ≤ e := by
  apply r67C_le_of_sq_le _ _ he
  rw [r85D_absR_square]
  apply r67C_sq_le_of_abs_le
  · rw [add_comm] at h
    exact real_sub_le_of_le_add h
  · rw [r87C_idNegSub]
    rw [add_comm] at h'
    exact real_sub_le_of_le_add h'

theorem power_limit (z : TreeN → C) (n : TreeN → TreeN) (a : TreeN → F) (x l : F)
    (hz : ∀ i, r173RotationUnit (z i)) (ha : ∀ i, 𝟘 ≤ a i)
    (hd : ∀ i, dist (z i) (tangent (a i)) ≤ a i*a i)
    (hzero : ConvergesTo a 𝟘) (hscale : ConvergesTo (fun i => count (n i)*a i) x)
    (hx : 𝟘 ≤ x) (hl : PhaseLimit x l) :
    ConvergesTo (fun i => (P (z i) (n i)).1) l := by
  have hp := TreeR.converges_mul hscale hzero
  rw [mul_zero] at hp
  have hq := TreeR.converges_mul (omegaRealConverges_constant (𝟙+t)) hp
  rw [mul_zero] at hq
  intro k
  obtain ⟨j,hj⟩ := hq (s k)
  obtain ⟨m,hm⟩ := hscale (s k)
  refine ⟨TreeN.maxN j m,fun i hi => ?_⟩
  have h1 := (hj i (TreeN.le_trans (TreeN.le_maxN_left j m) hi)).1
  rw [zero_add] at h1
  have h2 := hm i (TreeN.le_trans (TreeN.le_maxN_right j m) hi)
  have he := abs_close (count (n i)*a i) x (E (s k)) (eps_nonnegR _) h2.1 h2.2
  have hh := TreeR.mul_le_mul_of_nonneg_left (count_nonneg (n i)) (hd i)
  have hb : err (z i) (n i) (a i) x ≤ E k := by
    unfold err
    apply TreeR.le_trans (TreeR.add_le_add_right _ (TreeR.add_le_add_right _ hh))
    have hr : count (n i)*(a i*a i)+t*(count (n i)*(a i*a i)) =
        (𝟙+t)*((count (n i)*a i)*a i) := by
      rw [right_distrib,one_mul,mul_assoc]
    rw [hr]
    rw [← eps_half k]
    exact TreeR.add_le_add h1 he
  have hc := close_reference (z i) (hz i) (n i) (a i) x l (ha i) hx hl
  exact ⟨TreeR.le_trans hc.1 (TreeR.add_le_add_left _ hb),
    TreeR.le_trans hc.2 (TreeR.add_le_add_left _ hb)⟩
end CNNA.NativePhaseTransfer
