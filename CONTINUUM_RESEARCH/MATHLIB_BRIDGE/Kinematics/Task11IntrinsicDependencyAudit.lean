import Lean
import Kinematics.CompatibilityImports
import Kinematics.Task11CausalIntrinsic
import Kinematics.Task11ShellIntrinsic
import Kinematics.Task11BivectorLie
import Kinematics.Task11HyperbolicMetric
import Kinematics.Task11HodgeEquivariance
import Kinematics.Task11HodgeSplit
import Kinematics.Task11OrientationBridge
import Kinematics.Task11HodgeDim
import Kinematics.Task11CliffordIso
import Kinematics.Task11Paravector
import Kinematics.Task11SpinDet
import Kinematics.Task11SpinSurj
import Kinematics.Task11SL2
import Kinematics.Task11Compare

/-!
# Task 11, Phase I, obligation B3 : the strengthened dependency audit

Task 10 audited **definitions** only.  A definition can be intrinsic while the *proof* of
the theorem about it silently travels through the comparison layer — which is exactly what
happened to the Task-10 shell branch.  Task 11 therefore adds two strictly stronger checks.

## 1. Theorem-proof-closure audit (constant level)

For each central *theorem* we compute the dependency closure of its **statement together
with its proof term**, expanding every project constant recursively and recording
Lean/Mathlib constants shallowly, and check that no comparison constant occurs:
`Herm2.Herm`, `Herm2.hMat`, `Herm2.hermCoordEquiv`, `Task9.toHerm`, `Task9.spinToVec`,
`Task8.reflY`, `Task8.reflY_det`, `Task8.Nintr`, `Task8.ConeJ`, `Task8.JordanConeAut`,
`Task10.spinHermConj`, `Task10.det_sq_of_GLorWide`, `Task10.spatialRefl_det`,
`Mink4.SO13Plus`, `Mink4.J4`, `Mink4.IsLorentz`, `Complex`, `Matrix.PosSemidef`.

Note on scope: real `Matrix` operations over `ℝ` *are* allowed in Task-11 intrinsic proofs.
`Task11.coordEquiv` is a frame of the real carrier `𝒮 = ℝ ⊕ ℝ³` (`FRAME_CHOICE`) and
`Matrix.det` there is ordinary real linear algebra, not the Hermitian determinant of the
Task-8 comparison layer; the audit forbids the comparison *objects*, not real matrices.

## 2. Import-boundary audit (module level)

For each intrinsic Task-11 module we compute the transitive **import closure** and check
that it contains none of the downstream comparison modules `Kinematics.Task10Compare`,
`Kinematics.Task10LieCompare`, `Kinematics.Task10Shell`,
`Kinematics.Task10Affine`, `Kinematics.Task11Compare`.

Honest limitation, recorded rather than hidden: the frozen Task-9 interface
(`Kinematics.Task9SpinFactor`) physically contains, in the *same file*, both the
intrinsic spin-factor definitions and the Task-9 Hermitian comparison theorems.  Hence
`Kinematics.Herm2` is unavoidably present in the *file-level* import closure of every
module downstream of Task 9, including the intrinsic ones, unless Task 9 itself is split —
which the Task-11 freeze forbids.  The same holds for the other legacy modules of the
Task-1..9 chain (`Kinematics.Herm2`, `Kinematics.LorentzMatrix`,
`Kinematics.Minkowski4`, `Kinematics.SpinLorentz`, ...): they are ancestors of the
frozen Task-9 interface file and therefore appear in every file-level closure.  This
residue is excluded at the stronger **constant** level by audit 1: no comparison constant
occurs in any intrinsic Task-11 proof closure.  The module-level audit below is therefore
run against the comparison modules that Task 10 and Task 11 themselves introduced.

Positive controls are mandatory and are run first: they show that both audits are
sensitive, by exhibiting comparison declarations and comparison modules that *do* hit the
forbidden lists.  In particular the Task-10 proof of `spatialRefl_det` is shown to depend
on `Herm2.Herm` while its Task-11 replacement `Task11.spatialReflI_det` is shown not to.

If any check fails, this file fails to compile.
-/

open Lean Elab Command

namespace Task11Audit

/-- Constants belonging to this project (expanded recursively by the audit). -/
def isProjectConst (c : Name) : Bool :=
  [`Task11, `Task10, `Task9, `Task8, `Task7, `Carrier, `Herm2, `Mink4, `SpinLorentz,
    `MatrixUnits, `Action, `Lorentz].any (fun p => p.isPrefixOf c)

/-- Project-transitive, Mathlib-shallow dependency closure of the **statement and proof**. -/
partial def collectDeps (env : Environment) (n : Name) (acc : NameSet) : NameSet :=
  if acc.contains n then acc
  else
    let acc := acc.insert n
    match env.find? n with
    | some ci =>
        let cs := ci.type.getUsedConstants ++ ((ci.value? true).map Expr.getUsedConstants).getD #[]
        cs.foldl (fun a c => if isProjectConst c then collectDeps env c a else a.insert c) acc
    | none => acc

/-- The comparison constants that must not occur in an intrinsic Task-11 proof closure. -/
def forbiddenConsts : List Name :=
  [`Herm2.Herm, `Herm2.hMat, `Herm2.hermCoordEquiv, `Task9.toHerm, `Task9.spinToVec,
   `Task8.reflY, `Task8.reflY_det, `Task8.Nintr, `Task8.ConeJ, `Task8.JordanConeAut,
   `Task10.spinHermConj, `Task10.det_sq_of_GLorWide, `Task10.spatialRefl_det,
   `Task10.isGLor_iff, `Task10.glorMulEquivSO13Plus, `Task10.gBEquivSo13,
   `Mink4.SO13Plus, `Mink4.J4, `Mink4.IsLorentz, `Complex, `Matrix.PosSemidef]

/-- The same list with `Complex` removed.  It is used for the Phase-III complexification
module only: there `ℂ` is the *scalar extension field* — the one already reconstructed in
Task 9 as `ℝ ⊕ ℝω` (`Task11.omegaComplex`) — and not a comparison object.  Every other
comparison constant is still forbidden there. -/
def forbiddenConstsScalarExtension : List Name :=
  forbiddenConsts.filter (· != `Complex)

/-- Audit one *theorem* (statement + proof) against the comparison constants. -/
def auditProof (env : Environment) (target : Name) : CommandElabM Unit := do
  let deps := collectDeps env target {}
  for b in forbiddenConsts do
    if deps.contains b then
      throwError "PROOF-CLOSURE LEAKAGE: {target} depends on {b}"
  logInfo m!"proof-closure OK: {target} (closure size {deps.size}) avoids \
    {forbiddenConsts.length} comparison constants"

/-- Audit for the scalar-extension (complexified) layer. -/
def auditProofScalarExtension (env : Environment) (target : Name) : CommandElabM Unit := do
  let deps := collectDeps env target {}
  for b in forbiddenConstsScalarExtension do
    if deps.contains b then
      throwError "PROOF-CLOSURE LEAKAGE: {target} depends on {b}"
  logInfo m!"proof-closure OK (scalar-extension layer): {target} (closure size \
    {deps.size}) avoids {forbiddenConstsScalarExtension.length} comparison constants"

/-- Positive control at the constant level. -/
def auditProofPositive (env : Environment) (target : Name) (needed : Name) :
    CommandElabM Unit := do
  let deps := collectDeps env target {}
  if deps.contains needed then
    logInfo m!"control OK: comparison declaration {target} does depend on {needed}"
  else
    throwError "audit is not sensitive: {target} does not depend on {needed}"

/-! ## Module-level import closure -/

/-- Transitive import closure of a module. -/
partial def importClosureAux (env : Environment) (m : Name) (acc : NameSet) : NameSet :=
  if acc.contains m then acc
  else
    let acc := acc.insert m
    match env.header.moduleNames.findIdx? (· == m) with
    | some i =>
        (env.header.moduleData[i]!).imports.foldl
          (fun a imp => importClosureAux env imp.module a) acc
    | none => acc

def importClosure (env : Environment) (m : Name) : NameSet := importClosureAux env m {}

/-- The comparison modules that an intrinsic Task-11 module must not import. -/
def forbiddenModules : List Name :=
  [`Kinematics.Task10Compare, `Kinematics.Task10LieCompare,
   `Kinematics.Task10Shell, `Kinematics.Task10Affine,
   `Kinematics.Task11Compare]

def auditModule (env : Environment) (m : Name) : CommandElabM Unit := do
  let cl := importClosure env m
  for b in forbiddenModules do
    if cl.contains b then
      throwError "IMPORT-BOUNDARY VIOLATION: {m} transitively imports {b}"
  logInfo m!"import-boundary OK: {m} (import closure size {cl.size}) imports none of \
    {forbiddenModules.length} comparison modules"

def auditModulePositive (env : Environment) (m : Name) (needed : Name) :
    CommandElabM Unit := do
  let cl := importClosure env m
  if cl.contains needed then
    logInfo m!"control OK: comparison module {m} does import {needed}"
  else
    throwError "import audit is not sensitive: {m} does not import {needed}"

run_cmd do
  let env ← getEnv
  -- ==================== positive controls (constant level) ====================
  auditProofPositive env `Task10.spatialRefl_det `Herm2.Herm
  auditProofPositive env `Task10.spatialRefl_det `Task8.reflY_det
  auditProofPositive env `Task10.shell_transitive `Task10.det_sq_of_GLorWide
  auditProofPositive env `Task11.spatialRefl_det_crosscheck `Task10.spatialRefl
  auditProofPositive env `Task11.det_sq_crosscheck `Task10.det_sq_of_GLorWide
  -- ==================== positive controls (module level) ====================
  auditModulePositive env `Kinematics.Task11Compare `Kinematics.Task10Compare
  auditModulePositive env `Kinematics.Task11Compare `Kinematics.Task10Shell
  auditModulePositive env `Kinematics.Task10Shell `Kinematics.Task10Compare
  -- ==================== B1 : the repaired causal branch ====================
  auditProof env `Task11.CStrict
  auditProof env `Task11.Chron
  auditProof env `Task11.NullSep
  auditProof env `Task11.cstrict_of_chron
  auditProof env `Task11.cstrict_not_imp_chron
  auditProof env `Task11.cstrict_iff_chron_or_null
  auditProof env `Task11.chron_nullSep_disjoint
  auditProof env `Task11.chron_of_chron_of_cle
  auditProof env `Task11.cstrict_GLor
  -- ==================== B2 : the repaired shell branch ====================
  auditProof env `Task11.coordEquiv
  auditProof env `Task11.matOf
  auditProof env `Task11.det_matOf
  auditProof env `Task11.gramB
  auditProof env `Task11.BS_coord
  auditProof env `Task11.gram_relation
  auditProof env `Task11.det_sq_of_BS_preserving
  auditProof env `Task11.det_sq_of_NS_preserving
  auditProof env `Task11.volS_eq_det
  auditProof env `Task11.volS_comp_linear
  auditProof env `Task11.spatialReflI
  auditProof env `Task11.spatialReflI_det
  auditProof env `Task11.exists_GLor_map_oneI
  auditProof env `Task11.shell_transitiveI
  auditProof env `Task11.shell_eq_orbitI
  -- ==================== B4 : the intrinsic bivector Lie algebra ====================
  auditProof env `Task11.Kend_commutator
  auditProof env `Task11.bracketL
  auditProof env `Task11.bracketL_leibniz
  auditProof env `Task11.bracketL_wedge
  auditProof env `Task11.bivectorLieEquiv
  auditProof env `Task11.bivector_lie_branch
  -- ==================== Phase II : topology, smoothness, shell geometry ==============
  auditProof env `Task11.coordHomeomorph
  auditProof env `Task11.carrier_isManifold
  auditProof env `Task11.hasFDerivAt_NS
  auditProof env `Task11.dN_ne_zero_of_mem_shell
  auditProof env `Task11.shellHomeomorph
  auditProof env `Task11.shell_isManifold
  auditProof env `Task11.TangentAt
  auditProof env `Task11.tangent_pos_definite
  auditProof env `Task11.finrank_tangentAt
  auditProof env `Task11.shellEquivQuotient
  -- the Task-10 stabilizer theorem is comparison-free at the constant level
  auditProof env `Task10.stabOne_iff
  -- ==================== Phase III : Hodge orientation and equivariance ==============
  auditProof env `Task11.wedgeMap
  auditProof env `Task11.volPair_wedgeMap
  auditProof env `Task11.volS_unit_slice
  auditProof env `Task11.hodgeStar_neg_of_neg_vol
  auditProof env `Task11.timeRefl_det
  auditProof env `Task11.timeRefl_not_cone_preserving
  auditProof env `Task11.hodge_equivariant
  auditProof env `Task11.hodge_anti_equivariant
  auditProof env `Task11.hodge_equivariance_needs_orientation
  -- ============ Phase III : the complexified split (scalar-extension layer) =========
  auditProofScalarExtension env `Task11.hodgeC
  auditProofScalarExtension env `Task11.isCompl_eigenspaces_of_sq_neg_one
  auditProofScalarExtension env `Task11.hodge_complex_split
  auditProofScalarExtension env `Task11.omegaComplex
  -- ==================== Phase IV : the Clifford / Hodge bridge ======================
  auditProof env `Task11.qN
  auditProof env `Task11.evenToCl3
  auditProof env `Task11.evenToCl3_surjective
  auditProof env `Task11.iota
  auditProof env `Task11.iota_wedge_eq_even
  auditProof env `Task11.iota_injective
  auditProof env `Task11.iota_hodgeStar
  auditProof env `Task11.clRefl_omega
  auditProof env `Task11.orientation_z2_comparison
  -- ======== Phase III (refinement) : dimensions of the complexified eigenspaces ======
  auditProofScalarExtension env `Task11.finrank_LamC
  auditProofScalarExtension env `Task11.conjC
  auditProofScalarExtension env `Task11.conjEquivPlusMinus
  auditProofScalarExtension env `Task11.finrank_LamPlus
  auditProofScalarExtension env `Task11.finrank_LamMinus
  -- ================ Phase IV (completion) : `Cl⁰(q_N) ≅ Cl₃(ℝ)` ====================
  auditProof env `Task11.clAsp
  auditProof env `Task11.cl3ToEven
  auditProof env `Task11.cl3ToEven_evenToCl3
  auditProof env `Task11.evenToCl3_injective
  auditProof env `Task11.evenEquivCl3
  -- ============ Phase V : paravectors and the induced action on the carrier =========
  auditProof env `Task11.ParaSum
  auditProof env `Task11.exists_para_decomp
  auditProof env `Task11.reverse_fixed_iff_para
  auditProof env `Task11.spinAct_mem_para
  auditProof env `Task11.spinLor
  auditProof env `Task11.spinLor_mul
  auditProof env `Task11.NS_spinLor
  auditProof env `Task11.repCl_reverse
  auditProof env `Task11.spinLor_mem_coneS
  auditProof env `Task11.spinLorEquiv_mem_GLorWide
  auditProof env `Task11.spinToCl_sq
  auditProof env `Task11.paraSqrt_sq
  auditProof env `Task11.even_decomp
  auditProof env `Task11.rotor_is_square
  auditProof env `Task11.spin_eq_product_of_squares
  auditProof env `Task11.det_spinLorLin_nonneg
  auditProof env `Task11.spinLorEquiv_det
  auditProof env `Task11.spinLorEquiv_mem_GLor
  auditProof env `Task11.det_hyperRefl
  auditProof env `Task11.spinLor_iota_vec
  auditProof env `Task11.exists_versor_of_list
  auditProof env `Task11.exists_reflList
  auditProof env `Task11.exists_spin_of_rot
  auditProof env `Task11.exists_spin_boost
  auditProof env `Task11.spinLor_surjective_onto_GLor
  auditProof env `Task11.mem_GLor_iff_spinLor
  -- ==== Phase V (V5) : the spin group; intrinsic part and model-assisted part ====
  auditProof env `Task11.SpinGrp
  auditProof env `Task11.spinCover
  auditProof env `Task11.spinCover_surjective
  -- the identification with `SL(2,ℂ)` is *model-assisted* and is recorded as such:
  auditProofPositive env `Task11.isSpinElem_iff_det `Complex
  auditProofPositive env `Task11.spinEquivSL2 `Complex
  -- ==================== module-level import boundary ====================
  auditModule env `Kinematics.Task11CausalIntrinsic
  auditModule env `Kinematics.Task11Coords
  auditModule env `Kinematics.Task11ShellIntrinsic
  auditModule env `Kinematics.Task11BivectorLie
  auditModule env `Kinematics.Task11Topology
  auditModule env `Kinematics.Task11SmoothShell
  auditModule env `Kinematics.Task11HyperbolicMetric
  auditModule env `Kinematics.Task11HodgeEquivariance
  auditModule env `Kinematics.Task11HodgeSplit
  auditModule env `Kinematics.Task11LorentzClifford
  auditModule env `Kinematics.Task11CliffordHodgeBridge
  auditModule env `Kinematics.Task11OrientationBridge

end Task11Audit
