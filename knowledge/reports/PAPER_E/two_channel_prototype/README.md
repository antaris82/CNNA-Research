# A two-channel measurement prototype

PE-20261224-R2. English research manuscript, 24 December 2026. The new manuscript and the earlier research log are distinct documents. The combined package contains research sources and is intended for internal review.

## Read and build

- Read **Paper_E_Prototype_R2.pdf**. The first page links to each major part. Page 2 maps seven devices and traces one record. Page 15 concludes the main argument. The appendices occupy pages 16–40. Page 40 compares the proof status of all 20 numbered results. Page 41 gives source status and references. Manuscript.md is a text edition with formulae and tabular transcriptions of the figures.
- **main.tex** is the entry point. All other top-level TeX files are parts of the new paper. The historical TeX file is never included in the new build.
- In this directory run **sh build.sh** with pdfLaTeX, Latin Modern and standard LaTeX packages including the AMS packages, mathtools, microtype, TikZ, titlesec, enumitem, booktabs, tabularx, fancyhdr and hyperref. The script runs three passes, checks unresolved labels and overfull boxes and produces **main.pdf**. No shell escape, network access or external illustrations are required. Dates and PDF object identifiers can change on recompilation.
- **EVIDENCE.md** maps claims to the historical log and to formal and numerical sources. The log section numbers differ from those in the new paper.

## Check the numbers

Run the following from the extracted directory using stock Python 3.10 or later. No package installation is required.

    python3 -B check_numbers.py
    python3 -B check_log.py
    python3 -B check_waiting.py

The first command verifies the rotating record, the drift example, finite lag counts, acquisition ratios, the AA planning example, the seven-block interval, timing and pilot calculations, and the sharp ready-response values. Integer or rational tests verify the stated finite comparisons. The negative-binomial table is a numerical check with a finite cutoff. The H17 calculation uses the proved emission law. It does not simulate a material detector. The listed experimental central values are printed counts, not a time-ordered laboratory data set.

The second command verifies the historical archive and its manifests, reproduces the old module inventory failure, then runs the linked finite controls for Reviews 8–16. It changes only the expected count from 498 to 501 and the corresponding checksum in a disposable copy. The three parser modules account for the difference. It checks the restored original manifests again. The archived bytes stay fixed. Do not pass an untrusted replacement archive. The third command tests the new waiting inequalities by exact rational arithmetic and evaluates the benchmark at two decimal precisions through one million blocks. The latter is a numerical cross-check, without an interval certificate. Logs are in **verification/**.

## Targeted Lean replay

Use Lean 4.35.0 on PATH and a built CNNA-Research checkout. The production files in revision 85303bf5 agree with all 1,179 hashes in the embedded manifest. A matching production build is a prerequisite. Run from this edition directory with a fresh output directory.

    python3 -B replay_d3.py /path/to/CNNA-Research --out /tmp/pe-r2-proof

The runner verifies the production source hashes, extracts only indexed sources and the required historical studies, and builds the transitive study dependencies in a temporary directory with warnings as errors. The sole JointStep adapter imports Phase3_0261.CL288JointStep after checking byte identity. The runner invokes Lean.collectAxioms on all constants of the new studies and leanchecker on the study closure. Production object files are reused. The caller must ensure they correspond to the production sources. This targeted replay does not repeat all historical studies.

The [native proof map](native/README.md) gives the assumptions for each reduction. The manuscript's proof of D.3 uses standard real analysis and a cited separation theorem. No native proof of the complete proposition is claimed.

After building the PDF, run python3 convert.py --check-gfm to regenerate the Markdown and test formula extraction using Pandoc and pdfLaTeX. GitHub rendering may differ from the local parser. The PDF is the typeset reference.

## Preserved materials

- **archive/Research-log-e43c4db4.pdf** and **archive/Research-log-e43c4db4.tex** are byte-identical copies of the original PDF and TeX under shorter names. Their embedded links still belong to the historical log.
- **archive/Review-e43c4db4.zip** contains the historical measurement study and its parser comparison at commit e43c4db46ade7de13253370d911426d110a5684b. The measurement_prototype tree is e10eb8b8e9d0fe8dc5f0858cefcd3bbfcd253a26.
- **archive/Studies-acdaca40.zip** contains the separate studies at acdaca406e29d364f2032593118a9eb1d71076fd. The omega_reservoir and omega_comparison trees are 0006f52113bf89aa9b500e4f24645ee95cde9111 and c07bc12e279d8c65b39351baeb6eb16459d0a28b.
- **archive/Predecessors.zip** supplies 160 earlier Lean sources identified by the historical studies.tsv and rigidity.tsv checksums, and ten CL-303 sources from the acdaca40 tree. It contains its own manifest. The entire production repository and Lean toolchain are outside this extract.
- **SHA256SUMS** covers the delivered files, including the PDFs, manuscript sources, numerical controls, evidence map and archives. Verify the untouched extraction with **sha256sum -c SHA256SUMS** before rebuilding.

## How to interpret the review

The new text distinguishes the prescribed H6 rule from the H17 running installation and the joint H19 readout. It also separates the independent reservoir study from those receivers. The zero-lag ratio in the experiment, the adjacent-trial exclusion at a fixed splitter and a return at positive lag in a rotating preparation are three distinct quantities. The physical identification of a completion with a click, MI1 and MI2 remain open.

Dot and Claude reviewed the preceding 39-page edition. This edition adds and changes mathematical arguments, particularly the proof and partial formalization of D.3. Those changes await independent review. The log remains unchanged. This package is a research manuscript and evidence set, with no change to the production theorem registry.
