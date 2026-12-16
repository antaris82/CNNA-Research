import Phase3_0032.BitBisection
import Phase3_0028.CircleParameter
import Phase3_0189.GenesisDRPExclusiveRecord

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.EventBoundaryDraft

section
variable {K : Type} [TOField K]

def LocalRationalLabel (f : K → Bool) (z : TreeR K) (k : TreeN) (b : Bool) : Prop :=
  ∀ q : K, 𝟘 ≤ q → q ≤ 𝟙 → RClose z (ofQ q) (eps k) → f q = b

theorem boundary_no_local_label (f : K → Bool) (h : f 𝟘 ≠ f 𝟙)
    (k : TreeN) (b : Bool) : ¬ LocalRationalLabel f (p3afBisectLimit f) k b := by
  intro hc
  let n := TreeN.succ k
  have hu := p3af_bisect_unit f n
  have hl := hc (p3afBisectLeft f n) hu.1.1 hu.1.2
    (TreeR.rclose_symm (p3af_bisect_left_close f (TreeN.le_succ k)))
  have hr := hc (p3afBisectRight f n) hu.2.1 hu.2.2
    (TreeR.rclose_symm (p3af_bisect_right_close f k))
  exact p3af_bisect_bits f h n (hl.trans hr.symm)

theorem boundary_no_finite_certificate (f : K → Bool) (h : f 𝟘 ≠ f 𝟙)
    (cert : TreeN → TreeR K → Bool → Prop)
    (sound : ∀ n q b, 𝟘 ≤ q → q ≤ 𝟙 → cert n (ofQ q) b → f q = b)
    (robust : ∀ n z b, cert n z b → ∃ k : TreeN,
      ∀ q : K, 𝟘 ≤ q → q ≤ 𝟙 → RClose z (ofQ q) (eps k) → cert n (ofQ q) b) :
    ∃ z : TreeR K, 𝟘 ≤ z ∧ z ≤ 𝟙 ∧ ∀ n b, ¬ cert n z b := by
  let z := p3afBisectLimit f
  have hz := p3af_bisect_limit_unit f
  refine ⟨z, hz.1, hz.2, ?_⟩
  intro n b hc
  obtain ⟨k, hk⟩ := robust n z b hc
  exact boundary_no_local_label f h k b (fun q hq hq' hd =>
    sound n q b hq hq' (hk q hq hq' hd))

theorem certificates_cross_time_unique {X : Type} (cert : TreeN → X → Bool → Prop)
    (persist : ∀ {n m} {x b}, TreeN.PathLE n m → cert n x b → cert m x b)
    (unique : ∀ n x b c, cert n x b → cert n x c → b = c)
    {n m : TreeN} {x : X} {b c : Bool} (hb : cert n x b) (hc : cert m x c) : b = c := by
  exact unique (TreeN.maxN n m) x b c
    (persist (TreeN.le_maxN_left n m) hb) (persist (TreeN.le_maxN_right n m) hc)

end

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero

def pathLeft (t : F) : F := p3abCircleD t

def pathRight (t : F) : F := -p3abCircleA t

theorem path_unit (t : F) : pathLeft t * pathLeft t + pathRight t * pathRight t = 𝟙 := by
  unfold pathLeft pathRight
  rw [neg_mul_neg, add_comm]
  exact p3ab_circle_unit t

theorem path_start : pathLeft (𝟘 : F) = 𝟙 ∧ pathRight (𝟘 : F) = 𝟘 := by
  unfold pathLeft pathRight
  rw [p3ab_circle_mid.1, p3ab_circle_mid.2, neg_zero]
  exact ⟨rfl, rfl⟩

theorem path_end : pathLeft (𝟙 : F) = 𝟘 ∧ pathRight (𝟙 : F) = 𝟙 := by
  unfold pathLeft pathRight
  rw [p3ab_circle_end.1, p3ab_circle_end.2, neg_neg]
  exact ⟨rfl, rfl⟩

theorem path_constant_source_energy (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (t : F) :
    omegaHaarCompletion_energy p (ffDRPSourceOnly p g f (pathLeft t) (pathRight t)) =
      ffDRPRecordGain g f := by
  rw [ff_drp_calibrated_source_energy p g h f hf, ← left_distrib, path_unit, mul_one]

theorem path_both_registers (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (hg : ffDRPRecordGain g f ≠ 𝟘)
    (t : F) (ha : pathLeft t ≠ 𝟘) (hb : pathRight t ≠ 𝟘) (n : TreeN) :
    ffDRPRecordE p g f (pathLeft t) (pathRight t) n false ≠ 𝟘 ∧
      ffDRPRecordE p g f (pathLeft t) (pathRight t) n true ≠ 𝟘 := by
  have he := ff_drp_calibrated_both_permanent p g h f hf hg (pathLeft t) (pathRight t) ha hb n
  exact ⟨he.1, he.2.1⟩

def initialLedger (p : N) (g : FFLateralSite) (f : TreeN) (t : F) :=
  (omegaHaarCompletion_energy p (ffDRPSourceOnly p g f (pathLeft t) (pathRight t)),
    fun lane : Bool => omegaHaarCompletion_reminimize p (ffDRPRegisterCut g lane)
      (ffDRPSourceOnly p g f (pathLeft t) (pathRight t)))

theorem initial_ledger_constant (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (s t : F) :
    initialLedger p g f s = initialLedger p g f t := by
  apply Prod.ext
  · change omegaHaarCompletion_energy p (ffDRPSourceOnly p g f (pathLeft s) (pathRight s)) =
      omegaHaarCompletion_energy p (ffDRPSourceOnly p g f (pathLeft t) (pathRight t))
    rw [path_constant_source_energy p g h f hf s, path_constant_source_energy p g h f hf t]
  · funext lane
    change omegaHaarCompletion_reminimize p (ffDRPRegisterCut g lane)
      (ffDRPSourceOnly p g f (pathLeft s) (pathRight s)) =
      omegaHaarCompletion_reminimize p (ffDRPRegisterCut g lane)
        (ffDRPSourceOnly p g f (pathLeft t) (pathRight t))
    rw [ff_drp_source_initial_register_dark p g h f (pathLeft s) (pathRight s) lane,
      ff_drp_source_initial_register_dark p g h f (pathLeft t) (pathRight t) lane]

theorem path_registers (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (t : F) (n : TreeN) :
    ffDRPRecordE p g f (pathLeft t) (pathRight t) n false =
      ffDRPRecordGain g f * (pathLeft t * pathLeft t) ∧
    ffDRPRecordE p g f (pathLeft t) (pathRight t) n true =
      ffDRPRecordGain g f * (pathRight t * pathRight t) :=
  ff_drp_source_calibrated_register_energy p g h f hf (pathLeft t) (pathRight t) n

theorem path_time_invariant (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (t : F) (n m : TreeN) (lane : Bool) :
    ffDRPRecordE p g f (pathLeft t) (pathRight t) n lane =
      ffDRPRecordE p g f (pathLeft t) (pathRight t) m lane := by
  cases lane with
  | false => exact (path_registers p g h f hf t n).1.trans (path_registers p g h f hf t m).1.symm
  | true => exact (path_registers p g h f hf t n).2.trans (path_registers p g h f hf t m).2.symm

end LocalStar.Rootless.EventBoundaryDraft
