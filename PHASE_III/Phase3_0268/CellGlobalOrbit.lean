import Phase3_0268.CellAutonomousStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse CNNA.CellAutonomousStep
namespace CNNA.CellGlobalOrbit

local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Name" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
local notation "N" => OmegaNode TreeN.zero
local notation "D" => r73HaarSqDist
local notation "conv" => OmegaHaarCompletionConverges
local notation "s" => TreeN.succ
local notation "rad" => TreeZ.absN
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable (p : N) (c : Site) (a b u v : CSeq QStar) (hz : G (coord a b)) (hv : G (coord u v))
local notation "Step" => step p c a b u v hz hv
local notation "Back" => back p c a b u v hz hv

def firstName (x : Name p) : Name p :=
    limitName p c false (negSeq b) a (first_ok a b hz) x

def inputModulus (x : Name p) (k : TreeN) : TreeN :=
    TreeN.maxN (modulus p x (s (s k))) (modulus p (firstName p c a b hz x) (s (s k)))

theorem input_error (x : Name p) (k w : TreeN) (hw : inputModulus p c a b hz x k ≤ₚ w) :
    D p (Step (J p x)) (word p c w (coord a b) (coord u v) (J p x)) ≤ ofQ (eps (K := QStar) k) := by
    have he := tail_bound p c x (s (s k)) w (TreeN.le_trans (TreeN.le_maxN_left _ _) hw)
    have hf := tail_bound p c (firstName p c a b hz x) (s (s k)) w (TreeN.le_trans (TreeN.le_maxN_right _ _) hw)
    change omegaRealTwo * omegaHaarCompletion_energy p (tail p c w (first p c a b hz (J p x))) +
        omegaRealTwo * omegaHaarCompletion_energy p (tail p c w (first p c a b hz (J p x))) ≤ _ at hf
    apply TreeR.le_trans (word_error p c a b u v hz hv w (J p x))
    rw [← omegaRealFourEps_shift k]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hf)
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg he)

def run (x : H p) : TreeN → H p
    | [] => x
    | _::n => Step (run x n)

theorem run_distance (x y : H p) (n : TreeN) :
    D p (run p c a b u v hz hv x n) (run p c a b u v hz hv y n) = D p x y := by
    induction n with
    | nil => rfl
    | cons hd n ih => rw [run,run,isometry,ih]

theorem run_read (x : H p) (n : TreeN) :
    cell p c (run p c a b u v hz hv x n) = lattice (coord a b) (coord u v) (cell p c x) n := by
    induction n with
    | nil => rfl
    | cons hd n ih =>
      funext j
      rw [run,lattice,step_read,ih]

theorem run_window (x : H p) (w n : TreeN) (j : TreeZ) (h : rad j+n ≤ₚ w) :
    cell p c (run p c a b u v hz hv x n) j =
        cell p c (orbit p c w (coord a b) (coord u v) x n) j := by
    rw [run_read,cone p c w _ _ hz hv x n j h]

theorem run_path (x : H p) (n : TreeN) :
    pathCell p c (run p c a b u v hz hv x n) =
        pathLattice (coord a b) (coord u v) (pathCell p c x) n := by
    funext i
    have h := congrFun (signed_path_lattice (coord a b) (coord u v) (pathCell p c x) n) (decode i)
    unfold signedProfile at h
    rw [address_decode] at h
    have he : signedProfile (pathCell p c x) = cell p c x := by
        funext j
        unfold signedProfile pathCell
        rw [decode_address]
    change _ = lattice (coord a b) (coord u v) (signedProfile (pathCell p c x)) n (decode i) at h
    rw [he] at h
    unfold pathCell
    rw [run_read]
    exact h.symm

theorem path_propagation (x : H p) (w : TreeN) (hs : pathSupported w (pathCell p c x)) :
    ∀ n, pathSupported (w+n) (pathCell p c (run p c a b u v hz hv x n)) := by
    intro n
    induction n with
    | nil =>
      change pathSupported (w+TreeN.zero) (pathCell p c x)
      rw [TreeN.add_zero]
      exact hs
    | cons hd n ih =>
      cases hd
      change pathSupported (w+s n) (pathCell p c (Step (run p c a b u v hz hv x n)))
      rw [show w+s n = s (w+n) from TreeN.add_succ w n]
      have hr := run_path p c a b u v hz hv x (s n)
      change pathCell p c (Step (run p c a b u v hz hv x n)) =
        pathEvolve (coord a b) (coord u v) (pathLattice (coord a b) (coord u v) (pathCell p c x) n) at hr
      rw [hr,← run_path p c a b u v hz hv x n]
      exact path_finite_speed _ _ _ _ ih

theorem autonomous_exists (z q : C) (hz' : G z) (hq : G q) :
    ∃ T R : H p → H p,
      (∀ x, R (T x) = x ∧ T (R x) = x) ∧
      (∀ x y, D p (T x) (T y) = D p x y) ∧
      (∀ x, conv p (fun w => word p c w z q x) (T x)) ∧
      (∀ x j, cell p c (T x) j = evolve z q (cell p c x) j) ∧
      (∀ S : H p → H p, (∀ x, conv p (fun w => word p c w z q x) (S x)) → S = T) := by
    obtain ⟨a,ha⟩ := TreeR.exists_rep z.1
    obtain ⟨b,hb⟩ := TreeR.exists_rep z.2
    obtain ⟨u,hu⟩ := TreeR.exists_rep q.1
    obtain ⟨v,hv⟩ := TreeR.exists_rep q.2
    have ez : coord a b = z := Prod.ext ha hb
    have eq : coord u v = q := Prod.ext hu hv
    have hza : G (coord a b) := ez ▸ hz'
    have hqa : G (coord u v) := eq ▸ hq
    let T := step p c a b u v hza hqa
    refine ⟨T,back p c a b u v hza hqa,inverse p c a b u v hza hqa,isometry p c a b u v hza hqa,?_,?_,?_⟩
    · intro x
      rw [← ez,← eq]
      exact word_limit p c a b u v hza hqa x
    · intro x j
      rw [← ez,← eq]
      exact step_read p c a b u v hza hqa x j
    · intro S hS
      funext x
      apply omegaHaarCompletion_limit_unique p _ _ _ (hS x)
      rw [← ez,← eq]
      exact word_limit p c a b u v hza hqa x

end CNNA.CellGlobalOrbit
