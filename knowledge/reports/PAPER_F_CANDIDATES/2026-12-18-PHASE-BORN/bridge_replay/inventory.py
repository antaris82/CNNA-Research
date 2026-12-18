"""Reproduce the native discovery scope and source anchors. Run from repository root."""
import hashlib, json, re, tomllib
from pathlib import Path
roots={Path(lib.get("srcDir",".")) for lib in tomllib.loads(Path("lakefile.toml").read_text())["lean_lib"]}
files=sorted({p for r in roots for p in r.rglob("*.lean")})
topics={
    "shared and dark": "joint|shared|complement|dark|coheren|residual|precursor",
    "trigger and memory": "suppress|inhibit|compet|exclus|bank|record|releas|reserv|trigger|metastab|threshold|feedback|reopen",
    "time and coupling": "sibling|phase|clock|beat|delay|lag_|coupl|transport|outlet|reinjection",
    "causal structure": "lightcone|light_cone|spacelike|causal|lorentz|future_cone|causality"
}
anchors="""ff_shared_dark_energies ff_shared_dark_other_reopens ff_first_joint_exact
ff_entry_unit_both_records_persist ff_genesis_stored_no_future_feedback
ff_genesis_delayed_opposite_next ff_foil_pulled_feedback_read_locked
ff_drp_sibling_record_orbit ff_drp_sibling_no_later_write ff_drp_exact_regional_update
ff_drp_port_step ff_drp_pulled_axes_orthogonal ff_ew_sibling_generator_cross
cl104_autocorr_fwd cl104_no_return cl104_tail_energy c109_feeder_register_energies
c105_no_actual_singleton omegaHaarCompletion_parallelogram p3dot_word_dark_pair
ff_drp_autonomous_train_release_budget ff_drp_homometric_no_lag_predictor""".split()
seen={}
counts={k:0 for k in topics}
index=hashlib.sha256()
rx=re.compile(r'^(?:private |protected |noncomputable )*(?:def|theorem|abbrev|lemma|structure|inductive) ([^\s:(]+)',re.M)
for p in files:
    text=p.read_text()
    index.update(f"{p} {hashlib.sha256(p.read_bytes()).hexdigest()}\n".encode())
    names=[m[1] for m in rx.finditer(text)]
    signature=" ".join(names).lower()
    for key,pattern in topics.items():
        counts[key]+=bool(re.search(pattern,signature))
    for a in set(anchors).intersection(names):
        n=next(m.start() for m in rx.finditer(text) if m[1]==a)
        seen.setdefault(a,[]).append(f"{p}#{text.count(chr(10),0,n)+1}")
print(json.dumps(dict(native_source_dirs=len(roots),lean_files=len(files),index_sha256=index.hexdigest(),
    modules_matching_declaration_names=counts,anchors=seen,missing=sorted(set(anchors)-seen.keys())),indent=2,sort_keys=True))
