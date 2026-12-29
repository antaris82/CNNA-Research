import NativeSuccessorWindow
import MovingCountGenerator
import MovingChordObstruction

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MovingChordGenerator
open Energy ChordGenerator PolyId MovingR249Generator

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffFoilAdjacentChart
local notation "d" => r86C_haarDist
local notation "SD" => r73HaarSqDist
local notation "R" => doubleResponse
local notation "Cut" => OmegaHaarAnchorIndex
local notation "run" => PrimitiveConjugateMark.run
local notation "twoF" => ((𝟙 : F)+𝟙)
local notation "v₀" => PE.var o
local notation "v₁" => PE.var (s o)
local notation "v₂" => PE.var (s (s o))
local notation "v₃" => PE.var (s (s (s o)))

theorem actual_successor_generator (p : N) (b : TreeN) (port : Child (r248Arity b))
    (r : F) (δ : Q) (hδ : 𝟘 < δ) :
    ∃ w : List Cut, ∀ x y : F, x*x+y*y ≤ 𝟙 →
      SD p (quotient p (s b) (SuccessorSpareFrame.liftChild b port) r
        (run p w (X p b port x y)))
        (tangent p (s b) (SuccessorSpareFrame.liftChild b port) r x y) ≤
      omegaRealTwo*perturbCap r (ofQ δ)+omegaRealTwo*idealCap (s b) r x y := by
  obtain ⟨n,hn⟩ := exists_eps_lt hδ
  obtain ⟨w,hw⟩ := NativeSuccessorCompiler.step p b port n
  refine ⟨w,fun x y hx => ?_⟩
  apply transported_generator
  exact TreeR.le_trans (hw x y hx) (TreeR.le_of_lt (ofQ_lt_ofQ hn))

theorem actual_successor_raw_lower (p : N) (b : TreeN) (port : Child (r248Arity b))
    (δ : Q) (hδ : 𝟘 < δ) (μ r : F) (hμ : 𝟘 ≤ μ)
    (hbudget : μ+(ofQ δ+tick (s b)) ≤ 𝟙) :
    ∃ w : List Cut,
      (∀ x y : F, x*x+y*y ≤ 𝟙 →
        d p (run p w (X p b port x y)) (X p (s b) (SuccessorSpareFrame.liftChild b port) x y) ≤ ofQ δ) ∧
      (r*r)*(μ*μ) ≤ E p (S p r (D p
        (R p (s b) (SuccessorSpareFrame.liftChild b port) (run p w (X p b port 𝟘 𝟙)))
        (X p b port 𝟘 𝟙))) := by
  obtain ⟨k,hk⟩ := exists_eps_lt hδ
  obtain ⟨w,hw⟩ := NativeSuccessorCompiler.step p b port k
  have hu (x y : F) (hx : x*x+y*y ≤ 𝟙) :
      d p (run p w (X p b port x y)) (X p (s b) (SuccessorSpareFrame.liftChild b port) x y) ≤ ofQ δ :=
    TreeR.le_trans (hw x y hx) (TreeR.le_of_lt (ofQ_lt_ofQ hk))
  refine ⟨w,hu,?_⟩
  apply MovingChordObstruction.raw_quotient_energy_lower p b port w (ofQ δ) μ r
  · apply hu
    rw [zero_mul,one_mul,zero_add]
    exact TreeR.le_refl _
  · exact hμ
  · exact hbudget

def endpoint (b : TreeN) (port : Child (r248Arity b)) :
    TreeN → Sigma (fun k : TreeN => Child (r248Arity k))
    | [] => ⟨b,port⟩
    | _::n => endpoint (s b) (SuccessorSpareFrame.liftChild b port) n

theorem endpoint_chart (p : N) (b : TreeN) (port : Child (r248Arity b)) (x y : F) (n : TreeN) :
    NativeSuccessorWindow.afterChart p b port x y n =
      X p (endpoint b port n).1 (endpoint b port n).2 x y := by
  induction n generalizing b with
  | nil => rfl
  | cons i n ih =>
    cases i
    exact ih (s b) (SuccessorSpareFrame.liftChild b port)

theorem actual_window_target (p : N) (b : TreeN) (port : Child (r248Arity b))
    (n : TreeN) (r : F) (δ : Q) (hδ : 𝟘 < δ) :
    ∃ ws : List (List Cut), ∀ x y : F, x*x+y*y ≤ 𝟙 →
      ∀ (target : H p) (ε : F),
      SD p (quotient p (endpoint b port n).1 (endpoint b port n).2 r
        (X p (endpoint b port n).1 (endpoint b port n).2 x y)) target ≤ ε →
      SD p (quotient p (endpoint b port n).1 (endpoint b port n).2 r
        (run p (NativeSuccessorWindow.joinWords ws) (X p b port x y))) target ≤
      omegaRealTwo*perturbCap r (ofQ δ)+omegaRealTwo*ε := by
  obtain ⟨k,hk⟩ := exists_eps_lt hδ
  obtain ⟨ws,_,_,hw⟩ := NativeSuccessorWindow.uniform_window p b port n k
  refine ⟨ws,fun x y hx target ε htarget => ?_⟩
  have ht := hw x y hx
  rw [endpoint_chart] at ht
  have hb : MarkerModulus.precision (b+k) ≤ ofQ δ := by
    unfold MarkerModulus.precision
    have hle : TreeN.PathLE k (b+k) := by
      rw [TreeN.add_comm b k]
      exact TreeN.le_add k b
    exact TreeR.le_trans (ofQ_le_ofQ (eps_le_eps (K := QStar) hle))
      (TreeR.le_of_lt (ofQ_lt_ofQ hk))
  exact transported_target p _ _ r (ofQ δ) ε _ _ target (TreeR.le_trans ht hb) htarget

theorem actual_window_matched_count (p : N) (b : TreeN) (port : Child (r248Arity b))
    (len ref : TreeN) (rp : Child (r248Arity ref)) (n δ : Q) (j : TreeN)
    (hn : 𝟘 < n) (hδ : 𝟘 < δ) (hr : r249P ref = n*n)
    (hk : n*n*n ≤ r249P (endpoint b port len).1*r249P (endpoint b port len).1)
    (h₁ : ChordRateMatching.rate ref (endpoint b port len).1 + -CountGeneratorBank.countRate n j ≤ CountGeneratorBank.countCap n)
    (h₂ : CountGeneratorBank.countRate n j + -ChordRateMatching.rate ref (endpoint b port len).1 ≤ CountGeneratorBank.countCap n) :
    ∃ ws : List (List Cut), ∀ x y : F, x*x+y*y ≤ 𝟙 →
      SD p (quotient p (endpoint b port len).1 (endpoint b port len).2 (reciprocalTick ref)
        (run p (NativeSuccessorWindow.joinWords ws) (X p b port x y)))
        (X p (endpoint b port len).1 (endpoint b port len).2
          (CountGeneratorBank.countRate n j*y) (-(CountGeneratorBank.countRate n j*x))) ≤
        omegaRealTwo*perturbCap (reciprocalTick ref) (ofQ δ)+
        omegaRealTwo*(CountGeneratorBank.totalCap n*(x*x+y*y)) := by
  obtain ⟨k,hk'⟩ := exists_eps_lt hδ
  obtain ⟨ws,_,_,hw⟩ := NativeSuccessorWindow.uniform_window p b port len k
  refine ⟨ws,fun x y hx => ?_⟩
  have ht := hw x y hx
  rw [endpoint_chart] at ht
  have hb : MarkerModulus.precision (b+k) ≤ ofQ δ := by
    unfold MarkerModulus.precision
    have hle : TreeN.PathLE k (b+k) := by
      rw [TreeN.add_comm b k]
      exact TreeN.le_add k b
    exact TreeR.le_trans (ofQ_le_ofQ (eps_le_eps (K := QStar) hle))
      (TreeR.le_of_lt (ofQ_lt_ofQ hk'))
  exact MovingCountGenerator.matched_count_transport p ref _ rp _ x y (ofQ δ) n j
    hn hr hk h₁ h₂ _ (TreeR.le_trans ht hb)

def interleaved (p : N) (b : TreeN) (port : Child (r248Arity b)) :
    List (List Cut) → H p → H p
    | [],z => z
    | w::ws,z => interleaved p (s b) (SuccessorSpareFrame.liftChild b port) ws
        (R p (s b) (SuccessorSpareFrame.liftChild b port) (run p w z))

def evolvedChart (p : N) (b : TreeN) (port : Child (r248Arity b)) (x y : F) :
    TreeN → H p
    | [] => X p b port x y
    | _::n =>
        let q := r173RotationMul (ChordGenerator.step (s b)) (x,y)
        evolvedChart p (s b) (SuccessorSpareFrame.liftChild b port) q.1 q.2 n

theorem interleaved_dist (p : N) (b : TreeN) (port : Child (r248Arity b))
    (ws : List (List Cut)) (u v : H p) :
    d p (interleaved p b port ws u) (interleaved p b port ws v) = d p u v := by
  induction ws generalizing b u v with
  | nil => rfl
  | cons w ws ih =>
    change d p
      (interleaved p (s b) (SuccessorSpareFrame.liftChild b port) ws
        (R p (s b) (SuccessorSpareFrame.liftChild b port) (run p w u)))
      (interleaved p (s b) (SuccessorSpareFrame.liftChild b port) ws
        (R p (s b) (SuccessorSpareFrame.liftChild b port) (run p w v))) = _
    rw [ih,response_dist,PrimitiveConjugateMark.run_dist]

private theorem rotated_disk (k : TreeN) (port : Child (r248Arity k)) (x y : F)
    (hx : x*x+y*y ≤ 𝟙) :
    let q := r173RotationMul (ChordGenerator.step k) (x,y)
    q.1*q.1+q.2*q.2 ≤ 𝟙 := by
  have hq : r173RotationUnit (ffFoilAdjacentCoord k) :=
    r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes k port)
  have hs : r173RotationUnit (ChordGenerator.step k) := r173Rotation_mul_unit _ _ hq hq
  have h := r173Rotation_norm_mul (ChordGenerator.step k) (x,y)
  change r173RotationNorm (ChordGenerator.step k) = 𝟙 at hs
  rw [hs,one_mul] at h
  change (r173RotationMul (ChordGenerator.step k) (x,y)).1*(r173RotationMul (ChordGenerator.step k) (x,y)).1+
    (r173RotationMul (ChordGenerator.step k) (x,y)).2*(r173RotationMul (ChordGenerator.step k) (x,y)).2 = x*x+y*y at h
  dsimp only
  rwa [h]

theorem interleaved_error (p : N) (b : TreeN) (port : Child (r248Arity b))
    (n k : TreeN) (ws : List (List Cut))
    (hw : NativeSuccessorWindow.ValidWindow p k b port n ws) :
    ∀ x y : F, x*x+y*y ≤ 𝟙 →
      d p (interleaved p b port ws (X p b port x y)) (evolvedChart p b port x y n) ≤
        NativeSuccessorWindow.budget b k n := by
  induction hw with
  | nil b port =>
    intro x y _
    change d p (X p b port x y) (X p b port x y) ≤ 𝟘
    rw [(r86C_haarDist_zero_iff p _ _).mpr rfl]
    exact TreeR.le_refl _
  | cons b port n w ws hstep hwin ih =>
    intro x y hxy
    let c := SuccessorSpareFrame.liftChild b port
    let q := r173RotationMul (ChordGenerator.step (s b)) (x,y)
    let z := R p (s b) c (run p w (X p b port x y))
    let v := X p (s b) c q.1 q.2
    change d p (interleaved p (s b) c ws z) (evolvedChart p (s b) c q.1 q.2 n) ≤
      MarkerModulus.precision (s (b+k))+NativeSuccessorWindow.budget (s b) k n
    have hv : R p (s b) c (X p (s b) c x y) = v := actual_step p (s b) c x y
    have hfirst : d p z v ≤ MarkerModulus.precision (s (b+k)) := by
      rw [← hv]
      unfold z
      rw [response_dist]
      exact hstep x y hxy
    apply TreeR.le_trans (r87C_haarDist_triangle p _
      (interleaved p (s b) c ws v) _)
    rw [interleaved_dist]
    exact TreeR.add_le_add hfirst (ih q.1 q.2 (rotated_disk (s b) c x y hxy))

theorem uniform_interleaved (p : N) (b : TreeN) (port : Child (r248Arity b)) (n k : TreeN) :
    ∃ ws : List (List Cut), NativeSuccessorWindow.ValidWindow p k b port n ws ∧
    ∀ x y : F, x*x+y*y ≤ 𝟙 →
      d p (interleaved p b port ws (X p b port x y)) (evolvedChart p b port x y n) ≤
        MarkerModulus.precision (b+k) := by
  obtain ⟨ws,hw⟩ := NativeSuccessorWindow.exists_window p b port n k
  exact ⟨ws,hw,fun x y hxy => TreeR.le_trans (interleaved_error p b port n k ws hw x y hxy)
    (NativeSuccessorWindow.budget_bound b k n)⟩

def evolvedCoords (b : TreeN) (x y : F) : TreeN → F × F
    | [] => (x,y)
    | _::n =>
        let q := r173RotationMul (ChordGenerator.step (s b)) (x,y)
        evolvedCoords (s b) q.1 q.2 n

theorem evolvedChart_endpoint (p : N) (b : TreeN) (port : Child (r248Arity b)) (x y : F) (n : TreeN) :
    evolvedChart p b port x y n =
      X p (endpoint b port n).1 (endpoint b port n).2
        (evolvedCoords b x y n).1 (evolvedCoords b x y n).2 := by
  induction n generalizing b x y with
  | nil => rfl
  | cons i n ih =>
    cases i
    exact ih (s b) (SuccessorSpareFrame.liftChild b port)
      (r173RotationMul (ChordGenerator.step (s b)) (x,y)).1
      (r173RotationMul (ChordGenerator.step (s b)) (x,y)).2

theorem evolvedCoords_disk (b : TreeN) (port : Child (r248Arity b)) (x y : F) (n : TreeN)
    (hx : x*x+y*y ≤ 𝟙) :
    let q := evolvedCoords b x y n
    q.1*q.1+q.2*q.2 ≤ 𝟙 := by
  induction n generalizing b x y with
  | nil => exact hx
  | cons i n ih =>
    cases i
    exact ih (s b) (SuccessorSpareFrame.liftChild b port)
      (r173RotationMul (ChordGenerator.step (s b)) (x,y)).1
      (r173RotationMul (ChordGenerator.step (s b)) (x,y)).2
      (rotated_disk (s b) (SuccessorSpareFrame.liftChild b port) x y hx)

theorem actual_interleaved_matched_count (p : N) (b : TreeN) (port : Child (r248Arity b))
    (len ref : TreeN) (rp : Child (r248Arity ref)) (n δ : Q) (j : TreeN)
    (hn : 𝟘 < n) (hδ : 𝟘 < δ) (hr : r249P ref = n*n)
    (hk : n*n*n ≤ r249P (endpoint b port len).1*r249P (endpoint b port len).1)
    (h₁ : ChordRateMatching.rate ref (endpoint b port len).1 + -CountGeneratorBank.countRate n j ≤ CountGeneratorBank.countCap n)
    (h₂ : CountGeneratorBank.countRate n j + -ChordRateMatching.rate ref (endpoint b port len).1 ≤ CountGeneratorBank.countCap n) :
    ∃ ws : List (List Cut), ∀ x y : F, x*x+y*y ≤ 𝟙 →
      let q := evolvedCoords b x y len
      SD p (quotient p (endpoint b port len).1 (endpoint b port len).2 (reciprocalTick ref)
        (interleaved p b port ws (X p b port x y)))
        (X p (endpoint b port len).1 (endpoint b port len).2
          (CountGeneratorBank.countRate n j*q.2) (-(CountGeneratorBank.countRate n j*q.1))) ≤
        omegaRealTwo*perturbCap (reciprocalTick ref) (ofQ δ)+
        omegaRealTwo*(CountGeneratorBank.totalCap n*(q.1*q.1+q.2*q.2)) := by
  obtain ⟨k,hk'⟩ := exists_eps_lt hδ
  obtain ⟨ws,_,hw⟩ := uniform_interleaved p b port len k
  refine ⟨ws,fun x y hx => ?_⟩
  have ht := hw x y hx
  rw [evolvedChart_endpoint] at ht
  have hb : MarkerModulus.precision (b+k) ≤ ofQ δ := by
    unfold MarkerModulus.precision
    have hle : TreeN.PathLE k (b+k) := by
      rw [TreeN.add_comm b k]
      exact TreeN.le_add k b
    exact TreeR.le_trans (ofQ_le_ofQ (eps_le_eps (K := QStar) hle))
      (TreeR.le_of_lt (ofQ_lt_ofQ hk'))
  exact MovingCountGenerator.matched_count_transport p ref _ rp _ _ _ (ofQ δ) n j
    hn hr hk h₁ h₂ _ (TreeR.le_trans ht hb)

end LocalStar.Rootless.MovingChordGenerator
