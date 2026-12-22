# Joint declaration check for the energy and source-preparation studies

The 374 queries of the [terminal energy studies](../PAPER_H/terminal_energy/OVERVIEW.md) and 154 of the separate source-preparation attempt overlap on 13 SourcePreparation theorems. With a single copy of that module, Lean 4.35.0 loaded both import graphs and checked the dependencies of 515 distinct theorem names in one invocation. The joint result is 476 using propext and Quot.sound, 30 using Quot.sound alone and nine without axioms. See all_axioms.log and check.log.

The additional attempt has manifest digest 85b514b3fbfd9c51d4bbafb89a3862fb5ee9eb57e74da9f2c3b672edd1a1c8a7, authored Git object 2c34f2b8f92ef83bb1ef81ca0409311d42fcaf07, under candidates/CR-chatgpt-03c95fa560124b98bd1ca98438c00f83/b0df0eb6937d478e849dec1f757517e5. It is an isolated source of evidence with separate review and publication. None of its files are imported by registered production modules or required for the energy studies. The check makes no assertion about canonical acceptance.

Run both individual replay scripts first and preserve both output directories. With STUDIES and ATTEMPT pointing to the two source directories, pass their corresponding build directories and a new joint output directory.

    python3 -E -s -B knowledge/reports/Energy_Preparation/combined.py.txt "$STUDIES" "$ATTEMPT" "$STUDY_BUILD" "$ATTEMPT_BUILD" .lake/build/lib/lean "$OUTPUT"

The script verifies source agreement after exclusion of print commands and checks every probe against the allowed list. Individual build and checker logs remain the evidence for kernel replay. The early positive active-bank criterion of the preparation instrument, the finite binary readout under the two-ray promise and a terminal inequality of two accumulated scores are different mathematical questions. The first two results leave the exhibited terminal tie intact.
