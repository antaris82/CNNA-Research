# Paper E anchor coverage (Claude, 2026-12-14)

Owner request: create catalogue anchors for the declarations cited in `knowledge/reports/PAPER_E_ENERGY_WEIGHTED_CHANNELS.md` that had none. At report state 47383dc this was 28 declarations (the earlier count of 22 grew with the 1a03e21/d0c3c03 extensions). `ff_logic_gain_positive` was already anchored.

- Host commit 47383dc, Lean 4.35.0; targeted `lake build` of the 10 modules, 1152 jobs, exit 0.
- `python3 -I tools/export/prepare_scoped.py --out O --module …` (10 modules), then `lake env lean -DmaxRecDepth=20000` on EnvironmentScoped.lean and DeclMetaScoped.lean, both exit 0 (184 declarations).
- `environment_rows.tsv` and `decl_meta_rows.tsv` contain the 28 rows used; `axioms.log` is the `#print axioms` probe (25 [propext, Quot.sound], 2 [Quot.sound], 1 none).
- Method check: rebuilding the existing anchor `LocalStar.Rootless.ff_drp_register_same_energy_different_lag` from the same export reproduces all 14 data fields.
- Catalogue delta: claude/0e6901ea (anchors only). No record_anchor_links, paper_scope or review states were changed; linking to records stays with ChatGPT's curation.
