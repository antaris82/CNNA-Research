"""Read-only, revision-bound CL-14 catalogue audit for integration batch 7."""
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

BASE = "ba278fd31248a7d111884ac8c4aae1e987c6a033"
TREE = "5de27ff367576a4d0db6580f669163e0ba736093"
BATCH = Path("knowledge/integrations/batch7-cl215-cl218/INTEGRATION.json")
SELECTED = {
    "CL-215": {
        "ProjectiveDynamics.existence_iff": "coherence given representative cofinal Track and dyadic tail",
        "ProjectiveDynamics.composition_iff": "local composition exactly characterizes global composition",
        "ProjectiveDynamics.common_tick": "matching products of counts, no rule choosing a time",
        "ScalarCertificate.energy_preserving_exists_iff": "actual names plus sector-energy equality",
        "ScalarCertificate.global_nonexpansive_of_local": "realized map assumed, does not construct a lift by itself",
    },
    "CL-216": {
        "CompletionDynamics.compatible_iff_extension": "compatible dense packet data and uniqueness among sequentially continuous extensions",
        "CompletionDynamics.regional_extension_iff": "cross-bound plus packet cover, not arbitrary prescribed regional maps",
        "CompletionDynamics.response_uniform_error": "fixed actual pair, distance bound independent of number of repetitions",
        "OutputStability.orbit_uniform_budget": "summed local comparison errors must already have a uniform bound",
        "OutputStability.orbit_linear_drift_exact": "translated isometry shows squared distance grows quadratically for repeated fixed displacement",
    },
    "CL-217": {
        "RegionalRigidity.family_iff": "all regional pair-preserving maps descend iff one common sign",
        "RegionalRigidity.divisible_trivial": "all regional pairings and pointwise half-step existence force identity",
        "ExactStride.all_positive_strides": "no factor of one original projection for any positive adjacent-pair stride",
        "EqualEnergy.no_energy_predictor": "same first read and full energy do not determine later projected energy",
        "ReadHistory.agree_forever": "two successive reads suffice for the fixed pair, not global state reconstruction",
    },
    "CL-218": {
        "NativeCompoundEndpoint.actual_matrix_and_polynomial": "strict three-width actual word, injective four-coordinate restriction and its shifted polynomial",
        "NativeCompoundEndpoint.native_first_loss": "one actual normalized overlap defect, not cumulative or global dissipation",
        "CollectiveSpectrum.separation": "ordered-field parameter bounds give positive product and discriminant; scalar theorem distinct from actual operator closure",
        "StarCompression.crossing_span": "support result about the crossing image from CL-219, not CL-219 completion",
        "StarCompression.crossing_kernel": "support iff for crossing kernel, not arbitrary primitive transport",
    },
}

def git(*args):
    return subprocess.check_output(["git", *args])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def dump(out, filename, headers, rows):
    with (out / filename).open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(headers)
        writer.writerows(rows)

def main(out):
    assert git("rev-parse", "HEAD").decode().strip() == BASE
    assert git("rev-parse", "HEAD^{tree}").decode().strip() == TREE
    c = sqlite3.connect("file:knowledge/RESEARCH.sqlite?mode=ro", uri=True)
    c.row_factory = sqlite3.Row
    batch = json.loads(BATCH.read_text())
    mods = batch["modules"]
    assert set(mods) == set(batch["module_change"])
    records, count, kind, statuses = defaultdict(list), Counter(), Counter(), Counter()
    coverage, bound, endpoints, profile_rows = [], [], [], []
    for module, path in sorted(mods.items()):
        cl = batch["module_change"][module]
        data = Path(path).read_bytes()
        assert data == git("show", f"{BASE}:{path}"), path
        sha = digest(data)
        m, = c.execute("select * from module_queue where module=?", (module,))
        assert (m["path"], m["source_sha256"], m["layer"]) == (path, sha, "native"), module
        rows = list(c.execute("""
            select a.*,i.identity_mode,i.binding_completeness,s.release_status
            from anchors a
            left join _review_identity i on i.target_id=a.anchor_id and i.target_kind='anchor'
            left join _review_status s on s.target_id=a.anchor_id and s.target_kind='anchor'
            where a.module=? order by a.anchor_id
        """, (module,)))
        assert len(rows) == int(m["canonical_anchor_count"]), module
        links = dc = dr = 0
        lines = data.decode().splitlines()
        for a in rows:
            assert (a["path"], a["source_sha256"]) == (path, sha), a["anchor_id"]
            assert 0 < int(a["line"]) <= int(a["end_line"]) <= len(lines)
            assert all(a[k] for k in ("statement", "source", "type_hash", "value_hash")), a["anchor_id"]
            slice_ = "\n".join(lines[int(a["line"])-1:int(a["end_line"])])
            if slice_.strip() == a["source"].strip():
                dc += 1
            else:
                dr += 1
            links += c.execute("select count(*) from record_anchor_links where anchor_id=?", (a["anchor_id"],)).fetchone()[0]
            key = (a["identity_mode"], a["binding_completeness"], a["release_status"])
            statuses[key] += 1
            kind[cl, a["kind"]] += 1
            records[cl].append(a)
            bound.append([module,a["anchor_id"],str(a["line"]),str(a["end_line"]),sha,a["type_hash"],a["value_hash"],*key])
        count[cl] += len(rows)
        dot = c.execute("select count(*) from dot_declaration_coverage where module=?", (module,)).fetchone()[0]
        coverage.append([cl,module,path,sha,len(rows),dc,dr,links,dot,m["status"],m["semantic_complete"]])
    assert len({r[1] for r in bound}) == sum(count.values()) == batch["anchors"]
    for cl, picked in SELECTED.items():
        review, = c.execute("select * from _review_changes where id=?", (cl,))
        receipt = json.loads(Path(review["integration_receipt"]).read_text())
        assert receipt["change_id"] == cl
        assert receipt["candidate_sha256"] == batch["changes"][cl]
        for r in receipt["catalogue_records"]:
            profile, = c.execute("select topic from records where id=?", (r,))
            status, = c.execute("select catalogue_review_status,paper_status from _review_status where target_kind='record' and target_id=?", (r,))
            ls = {x[0] for x in c.execute("select anchor_id from record_anchor_links where record_id=?", (r,))}
            direct = sum(a["anchor_id"] in ls for a in records[cl])
            profile_rows.append([cl,review["status"],r,profile["topic"],*status,len(ls),direct])
        for name, why in picked.items():
            a, = [a for a in records[cl] if a["anchor_id"].endswith("." + name)]
            assert a["kind"] == "theorem"
            endpoints.append([cl,a["anchor_id"],a["path"],a["line"],a["end_line"],why])
    dump(out,"modules.tsv","claim module path source_sha256 anchors source_exact source_nonexact record_links prior_dot_declaration_rows status semantic_complete".split(),coverage)
    dump(out,"anchors_selected.tsv",["claim","fqn","path","line","end_line","scope_notebook"],endpoints)
    dump(out,"receipt_profiles.tsv",["claim","claim_status","record","topic","review_state","paper_state","record_links_total","links_to_claim_batch_anchors"],profile_rows)
    print(f"BASE {BASE} TREE {TREE}")
    print(f"BATCH modules={len(coverage)} anchors={sum(count.values())} selected={len(endpoints)}")
    print("BATCH anchor identity states", sorted((list(k),v) for k,v in statuses.items()))
    print("Per claim", sorted(count.items()))
    print("Per kind", sorted((list(k),v) for k,v in kind.items()))
    print("Source ranges", sum(r[5] for r in coverage), "exact;", sum(r[6] for r in coverage), "nonexact")
    print("New anchor direct record links", sum(r[7] for r in coverage))
    print("New modules dot_declaration_coverage rows", sum(r[8] for r in coverage))
    print("All anchors", c.execute("select layer,count(*) from anchors group by layer").fetchall()[0][:],
          c.execute("select layer,count(*) from anchors group by layer").fetchall()[1][:])
    print("Full coverage matrix", [tuple(r) for r in c.execute("select layer,status,semantic_complete,count(*) from module_queue group by 1,2,3 order by 1,2,3")])
    print("Ordered anchor inventory SHA256", digest(json.dumps(bound,ensure_ascii=False,separators=(",",":")).encode()))
    print("CATALOGUE_AUDIT_PASS")

if __name__ == "__main__":
    main(Path(sys.argv[1]))
