# Recovered metadata and premise exporters

The original Lean bodies are recovered verbatim from
CNNA_3.0206r_UnifiedResearch08_FullProject(1).zip (SHA-256
bb7fca2ad64e1aa7f745ed28d410ad054d800568e76599ecfb1f9698c96e79a0):

- DeclMetaBody.lean.in: tools/fadenkarte/gen_lean.py, BODIES['DeclMeta'].
- PremiseIndexBody.lean.in: tools/PremiseIndexBody.lean.in.

The archive's HOST_0206 nested exports have the exact uncompressed
decl_meta and premises SHA-256 values in BASELINE.json.
The canonical ExportDeps_All.lean is not modified.
The preparation script adapts the archive's existing module selection
method without importing the obsolete registry-writing pipeline.

## Targeted host usage (manual, not CI)

    python3 tools/export/prepare_scoped.py --out /tmp/cnna-export-CL26 --module Phase3_0137.ZornQuaternion
    lake env lean /tmp/cnna-export-CL26/EnvironmentScoped.lean > /tmp/cnna-export-CL26/environment.tsv
    lake env lean /tmp/cnna-export-CL26/PremisesScoped.lean > /tmp/cnna-export-CL26/premises.tsv
    lake env lean /tmp/cnna-export-CL26/DeclMetaScoped.lean > /tmp/cnna-export-CL26/decl_meta.log

The commands require existing, up-to-date cached .olean files for the canonical
import environment. They do not invoke lake build. The selection limits
exported module rows and expensive per-declaration operations, not import
loading. Do not silently build the entire import environment if caches
are missing. All canonical imports remain in the original order because
generated declaration ownership can otherwise differ. The full project
dependency mask remains intact in EnvironmentScoped; cross-module direct
T/V edges are not removed. The summary explicitly says SCOPED, not FULL.

Preparation is not validation. Host: record exact source revision and hashes,
command exits, diagnostics, output hashes, module coverage, theorem/binder
counts, new endpoint axioms and comparison with baseline plus earlier overlays.
Reject missing, duplicate or changed pre-existing rows for an additive
integration; compare only the selected module rows and retain complete
external references. A selected-module export cannot establish global
identity or that all downstream modules build. DeclMeta historically omits
auxiliary declarations; premise export records theorem binders, not
discharged hypotheses or a minimal independent axiom set.
Do not update or replace historical HOST_0206 evidence. No automatic
promotion of stale historical metadata occurs.

Host validation of these generated Lean files is still pending.
