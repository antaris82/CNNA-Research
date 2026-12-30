# Repeating the X.1 counts

The historical observation is the one from [Y.1R4](https://github.com/antaris82/CNNA-Research/tree/6e37090cf3bb15df38602b7bb014c483576c91b8/papers/Y.1/Study). It uses the fourteen sources listed in inputs/sources.tsv, including A.2R14. Keep this cohort fixed when the selected manuscripts change. The [daily observation](../Daily/README.md) has its own date and units. The eight command examples are still on page 5 of the companion guide [Y.1R5](../../Y.1/CNNA_Y1R5_EN.pdf).

## From the complete archive or the review branch

Use Python 3.11 or later with the standard library. Run these commands in this directory.

    python3 reproduce.py > local-results.json
    diff -u results.json local-results.json

The program resolves the sibling S1 directory in the archive or the papers directory in the repository. You can also pass --papers followed by the directory holding A.1, A.2 and the other twelve paper folders. A mismatch in source bytes or the path inventory stops the count.

The input observations contain the fields needed for the history, maintenance, successor and migration calculations. The code counts batches separately from requests. A recorded publication is a workflow outcome. The study does not infer a rate of scientific success. For direct citations, revisions, distinct locations and distinct paths are different units. Only the fourteen named sources enter the count.

## From the original records

Use the repository antaris82/CNNA-Research. Extract state.json from commits 17da75d5bac2d36a994e74e15ed63b29cdd24469 and af3f417520fc917c10cacae2a82aced3ee67f3ae into two distinct files called state1300.json and state1299.json. Set CODE to an isolated checkout of 1f91a2127cb34fcc04724cb8ab4554310972d50e. With those files in this directory, run the following.

    python3 reproduce.py --check-originals state1300.json state1299.json "$CODE/knowledge/config_migrations" > verified.json
    diff -u results.json verified.json

This also verifies the control file hashes and the selected fields against the original records and four migrations. The path inventory comes from Dot's [source audit](https://github.com/antaris82/CNNA-Research/tree/2b25ee66cfb30340a287a24de12fa5750b755529/evidence/dot/series-source-coverage-c502ae5d) and is checked by SHA-256. The script recomputes the cited paths directly from the selected TeX sources.

## Checking the research catalogue

The catalogue test needs the same isolated code checkout and a local rebuild. The database is generated in that checkout. Keep it separate from a working research database.

    (cd "$CODE" && python3 knowledge/review.py rebuild)
    python3 check_catalogue.py "$CODE" > local-catalogue.json
    diff -u catalogue.json local-catalogue.json

The test checks the tracked tree, catalogue event, module coverage and the source of omegaHeight_step. It follows P78 and P56 in F06 and reads the dependency names in the recorded environment. Thread membership alone does not establish a mathematical implication. Neither check compiles Lean.

## Commands in Y.1R5 and the dependency example

Use the same rebuilt checkout. The command test additionally needs Git and Poppler's pdftotext. It reads page 5 twice, compares the results with eight allowed commands before execution, and checks the five search hits, 38 members of F06 and the declaration at line 1192.

    python3 -B check_examples.py "$CODE" > local-examples.json
    diff -u examples.json local-examples.json

The second part uses a temporary TSV with two strongly connected components. X refers to A more than once. X also refers to B, which lies in the same component as A. The test observes the ordered pairs supplied to the original digest function and checks the two distinct names. This test covers the example. It leaves the general case open.

The field guide on page 3 of Y.1R5 cites the recorded source passages at a28177d8560edc34a18a267b7961229a89a0ae62. The archived counts from Y.1R4 use the fourteen manuscripts listed in [sources.tsv](inputs/sources.tsv). The [Y.1R3 data](https://github.com/antaris82/CNNA-Research/tree/ca2375d5daa1d815884b29faa7f430cc4c836056/papers/Y.1/Study) remain available for comparison.

The ten newly cited files already belonged to the same pinned tree. Their two citation flags in the [inventory](inputs/path_inventory.tsv) changed from zero to one. The other fields, category assignments and study observations are unchanged. The updated SHA-256 binds this input in the reproduction script. The citations now cover 694 native and 46 comparison modules. Of the 694 native modules, 111 have no anchor row. The [source checks](../../../evidence/chatgpt/series-compatibility-52481c1f/README.md) compare every cited file with the snapshot.
