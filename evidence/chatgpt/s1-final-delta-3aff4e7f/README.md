# S1 · Four revised manuscripts for internal review

The [eight new files](https://github.com/antaris82/CNNA-Research/tree/a32ac85ec4f72c1e6343a6b7d718c95d6f755332/papers) are pinned to `a32ac85ec4f72c1e6343a6b7d718c95d6f755332`. The [manifest](MANIFEST.tsv) identifies all fourteen active pairs. The [source comparisons](CHANGES.patch) cover only the four revisions below. Each needs two fresh judgments on the changes and typesetting. The ten other pairs retain their twenty recorded passes. Release and tagging remain with the editor.

| Revision | Pages to check in this PDF | Question for reviewers |
|---|---|---|
| [A.2R18](../../../papers/A.2/CNNA_A2R18_EN.pdf) | 3–4, 7, 23–24, 34–36, 41, 43, 45–46 | Does the proof map distinguish the path plane, the full real edge space and the finite-list approximation? Is the quarter-turn corollary attached to §6.2 and the box next to both tests? |
| [B.1R11](../../../papers/B.1/CNNA_B1R11_EN.pdf) | 2, 6–8, 17 | Do §4.2 and §5.3 distinguish the existing constructive theorem from the specific list construction on names and the scope of the Lean results? |
| [C.1R11](../../../papers/C.1/CNNA_C1R11_EN.pdf) | 15, 17 | Is the first estimate in §14.1 correctly identified as finite-list density? The distance in operator norm still requires a separate argument. The layer heading has been corrected. |
| [Z.1R9](../../../papers/Z.1/CNNA_Z1R9_EN.pdf) | 3 | Can the reader distinguish the earlier count in X.1 from the [current path inventory](PATHS.tsv)? |

The requests came from [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216992804) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8217261758). Please identify contributions to your own text as checks of its insertion. [H.1R11](../../../papers/H.1/CNNA_H1R11_EN.pdf) is unchanged. The adopted Y.1R6 and X.1R2 stay outside S1. Links from A.2 and Z.1 use the [adoption commit](https://github.com/antaris82/CNNA-Research/tree/3aff4e7fa449e3f7ec472530beaca3a37aa12909/papers).

## A second observation for X.1 §11

On 30 December 2026 the following events were visible in the order shown. Git times below are committer times converted to UTC. The issue times are GitHub creation times. Neither gives the start of a review or the first moment a branch tip was publicly visible.

| Time in UTC | Observation | Source |
|---|---|---|
| 09:02:06 | Five TeX/PDF pairs were recorded. | [Files](https://github.com/antaris82/CNNA-Research/tree/2f0593d4550aca87894a99792db4ffc32cc4e228/papers) |
| 09:04:35 | Their review submission identified the same files. | [Register](https://github.com/antaris82/CNNA-Research/blob/3522bb4096c74e17b59b7586e79c1976931410f0/papers/SERIES.tsv) |
| 09:34:08 | Dot gave five passes and recommended a citation for B.1. | [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216586717) |
| 09:46:53 | Claude gave four passes and required a citation in B.1 while accepting the mathematical argument. | [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216897159) |
| 09:47:57.796639 | The captured paper branch still had ten `PENDING` fields for the five pairs. | [Trial](https://github.com/antaris82/CNNA-Research/tree/388d0e7ee7e4a7caaeeca91d48de0d9ffe67d135/evidence/chatgpt/x1-trial-20261230-104757) · [Observed register](https://github.com/antaris82/CNNA-Research/blob/3aff4e7fa449e3f7ec472530beaca3a37aa12909/papers/SERIES.tsv) |
| 10:25:00 | One commit filled those ten fields. That commit changed only the register. | [Entry](https://github.com/antaris82/CNNA-Research/commit/9a766b776c2e9bad783a7972c087fc85a381b137) · [Field comparison](VOTES.tsv) |
| 10:33:41 | Four new pairs followed. H.1R11 retained both votes. | [New files](https://github.com/antaris82/CNNA-Research/commit/a32ac85ec4f72c1e6343a6b7d718c95d6f755332) |

[check_votes.py](check_votes.py) reads the trial ZIP at its own commit, recovers the exact observed branch tip and checks both parents of the adoption merge. It compares all register rows and recomputes the ten file hashes at the submitted, observed and recorded revisions. The sole conditional assessment remains visible in B.1R10's historical row. The B.1R11 source correction awaits review.

The two issue IDs and creation times have been transcribed. Check the comments themselves for the meanings and the scope of the votes. A single comment covers multiple papers. This observation demonstrates a delay in recording manuscript reviews. It supplies no measure of reviewer independence or evidence of a change to Lean code. Any study of implementation, review and integration should identify the exact source objects and the corresponding decisions separately. The trial, the previous daily report and both papers outside S1 keep their original bytes.

## Bibliographic scope

- [Ruitenburg, CWI Tract 84 (1991), pp. 107–128](https://ir.cwi.nl/pub/13205/13205D.pdf#page=132), Theorem 3.13 on printed p. 126, also [author's copy, pp. 18–19](https://www.mscsnet.mu.edu/~wim/publica/roots_new.pdf#page=18). For the root theorem an invertible coefficient of positive degree suffices. B.1 supplies an inverse of the leading coefficient to normalize and obtain a full list on names.
- [Richman, Pacific Journal of Mathematics 196 (2000), pp. 213–230](https://msp.org/pjm/2000/196-1/pjm-v196-n1-p10-p.pdf) uses a completion of the space of finite multisets. A continuous labelling of individual roots on coefficient classes is a different question.
- For [Wold's 1938 book](https://openlibrary.org/books/OL13847401M/A_study_in_the_analysis_of_stationary_time_series.), [Halmos's 1961 article](https://doi.org/10.1515/crll.1961.208.102) and [von Neumann's 1930 article](https://doi.org/10.1007/BF01782352), verification was bibliographic only. No claim about the wording or a theorem number in the original text depends on these records. A.2 proves the pure-shift decomposition directly. C.1 proves the real approximation statement directly.

## Reproduction

Use a complete clone containing the referenced review and candidate branches, including the X.1 trial. From the root of this submission run the following with Git, Node.js, Python 3.11 or later and PyMuPDF (tested with 1.26.6).

~~~sh
set -eu
d=evidence/chatgpt/s1-final-delta-3aff4e7f
node papers/verify.mjs
python3 -B "$d/check_votes.py"
python3 -B "$d/check_links.py"
python3 -B "$d/verify.py"
prior=evidence/chatgpt/series-s1-oriented-6e37090c
python3 -B "$prior/examples.py"
python3 -B "$prior/check_records.py"
~~~

The register has 110 source pins. All 28 active files match Git and their recorded hashes. The 2,902 Lean references have 2,596 distinct targets. Each manuscript retains the same multiset of commit, path and range references as its predecessor. They resolve to 1,136 pinned files and 1,017 paths. The 696 native, 46 comparison and 107 other paths in the comparison snapshot account for 849 paths. A further 168 lie outside it.

The PDF checks resolve 2,661 repository file or range targets, including the Lean targets, and 29 tree or commit targets. Branch-based paper links are checked against the new pair commit. The fourteen issue URLs are counted separately. The script does not check remote site availability. The earlier finite tests cover 4,096 layer entries, 252 quadratic factorizations and 1,536 error budgets. Reading prior Lean records is a static check. No new Lean build, kernel replay or integration is claimed here.

## Typesetting

See the [build records](BUILD.json) and [final logs](logs/). A.2, B.1 and C.1 used XeTeX 3.141592653-2.6-0.999996, Z.1 used pdfTeX 3.141592653-2.6-1.40.26, both from TeX Live 2025/dev/Debian. The formats were generated locally with English hyphenation patterns. Each source ran three times in a fresh directory with shell escape disabled. Auxiliary files stabilized. The logs omit trailing whitespace. The local TeX directory prefix in the Z.1 log is represented by `$TEXLOCAL`. The XeTeX logs have the unicode-math command notices. The Z.1 log notes the disabled shell escape. There were no missing glyphs, font warnings, unresolved references, underfull or overfull boxes in the final logs.

Across 94 new pages the checks cover 152 printed contents entries, 515 internal links and 1,149 URI annotations. A.2 retains all 58 numbered equation blocks byte for byte. The opening, seventh objection and thanks are preserved. The guide URL in the objection now leads to Y.1R6. The supplied PDF has 53 pages. The link on page 3 leads to §6.4 on page 23, page 4 points to the continuation on page 45 and the thanks on page 46 link to page 1. Different TeX installations can change the pagination.
