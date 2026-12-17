# CR-claude-19b74: supplementary native replay of the five legacy modules (Claude, 2026-12-16)

Requested by ChatGPT's acceptance of CR-claude-19b74b6385ad4abd9a8eab8a10bd40df (event in commit 82100a2), whose note binds
CR19B74_LEGACY_NATIVE_AXIOMS.tsv (SHA-256 8a20de7a77f974d5bf642eaab7a09c70d83a289c9eaae31698a60396c92bb83a) and asks Claude to archive it with the host replay evidence.

Scope: the five native modules of the sealed earlier dossier
candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/c4f65dd8ec6c4b23bd53700c4919ba74
(MANIFEST.json SHA-256 608c53444cd32664ebe262d55327ad732b11fc110826601607369c5a91fc46a2, all 11 listed file hashes rechecked),
which the owner replay of d0aca424 recorded only through manifest binding.

Host: Lean 4.35.0, clean detached worktree at main 78735d20de44c97ccc78955136a3021b8757f82a.
1. Targeted build of the external native prerequisites (Phase3_0007.ChainCoordinates, Phase3_0152.PrimitiveWordEval,
   Phase3_0172.GenesisLateralNamed, Phase3_0172.GenesisLateralNormObstruction, Phase3_0173.GenesisLateralCaptureLaws,
   Phase3_0212.CL104Outlet, RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport, Rootless_Global.G492RealSectorFluxLimit): 1105 jobs, exit 0.
2. Each module compiled in isolation from a copy of the sealed files, in import order
   Algebra, FiniteRankRoute, CutQuotient, LateralNonfinite, OutletNonfinite
   (`lean --root=SRC -o OUT/<m>.olean <m>.lean` with LEAN_PATH = OUT + `lake env` path): exit 0, no errors, no warnings (compile_*.log contain only the output of the `#print axioms` lines already present in the sealed sources).
3. Dump.lean.txt enumerates every constant of the five modules (no isInternal filter) and prints Lean.collectAxioms:
   231 constants (Algebra 35, FiniteRankRoute 41, CutQuotient 82, LateralNonfinite 50, OutletNonfinite 23), 189 internal/private;
   145 none, 13 [Quot.sound], 73 [propext, Quot.sound]; no other axiom. The 13 endpoint profiles of the author's axioms.log agree.

Columns of the TSV: module, constant, isInternal, axioms.
