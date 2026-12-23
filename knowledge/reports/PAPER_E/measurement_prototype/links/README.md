# Repository and source index

[CNNA Research](https://github.com/antaris82/CNNA-Research) · [Source snapshot](https://github.com/antaris82/CNNA-Research/tree/e6d305002d94a83ffc8160b5973891c2a087a6b7) · [Study files](../FILES.md) · [Verification guide](../README.md#reproduce-from-a-checkout)

The manuscript is a review draft. The links below use the pinned source commit e6d305002d94a83ffc8160b5973891c2a087a6b7 for unchanged files outside the study. For the manuscript, scripts and audit of this revision use the [study directory](../README.md).

## Research catalogue

[Knowledge base](https://github.com/antaris82/CNNA-Research/tree/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge) · [Compressed baseline](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/catalogue.sqlite.gz) · [Baseline record](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/BASELINE.json) · [Catalogue changes](https://github.com/antaris82/CNNA-Research/tree/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/catalogue_events) · [Review records](https://github.com/antaris82/CNNA-Research/tree/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/events) · [Rebuild tool](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/review.py) · [Query tool](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/query.py) · [Reports](https://github.com/antaris82/CNNA-Research/tree/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports)

The baseline alone omits later changes. From the repository root in a clean checkout, reconstruct the local catalogue and inspect its coverage. A review draft can precede its registration.

~~~sh
python3 knowledge/review.py rebuild
python3 knowledge/query.py summary
~~~

## Earlier studies

[Paper E](https://github.com/antaris82/CNNA-Research/tree/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E) · [Paper H](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_H/README.md) · [Paper H files](https://github.com/antaris82/CNNA-Research/tree/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_H)

- [pre_detection](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/pre_detection/README.md)
- [register_apparatus](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/register_apparatus/README.md)
- [register_apparatus/evidence/claude](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/register_apparatus/evidence/claude/README.md)
- [register_complexity](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/register_complexity/README.md)
- [register_complexity/temporal](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/register_complexity/temporal/README.md)
- [register_complexity/temporal/limits](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/register_complexity/temporal/limits/README.md)
- [register_complexity/temporal/limits/prototype](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype/README.md)
- [register_complexity/temporal/limits/prototype/local](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype/local/README.md)

## Every external source in the build inventories

The tables link each module to its source. Use the linked inventories for SHA-256 digests and exact paths. The final group also includes reports, data and older verification files in Paper E beyond those sources.

### Project modules

[1179 files](../evidence/products.tsv) · [1–150](Project-01.md) · [151–300](Project-02.md) · [301–450](Project-03.md) · [451–600](Project-04.md) · [601–750](Project-05.md) · [751–900](Project-06.md) · [901–1050](Project-07.md) · [1051–1179](Project-08.md)

### Other study imports

[142 files](../evidence/studies.tsv) · [1–142](Study-01.md)

### Separate threshold checks

[18 files](../evidence/rigidity.tsv) · [1–18](Calibration-01.md)

### Additional Paper E files

147 files · [1–147](Earlier-01.md)

## Interferometer source copies

[Provenance and import rename](../dot8support/PROVENANCE.md) · [Original hashes](../dot8support/upstream.tsv)

The historical CL-287 candidate paths do not occur at the pinned source commit. These links point to the checked copies used here. The original import in Peak can be recovered as documented. MirrorOverlap also has a source in Paper H.

- [TwinMirror](../adapter/TwinMirror.lean)
- [MirrorReadout](../dot8support/MirrorReadout.lean)
- [Recombination](../dot8support/Recombination.lean)
- [MirrorVisibility](../dot8support/MirrorVisibility.lean)
- [ReadError](../dot8support/ReadError.lean)
- [MaskError](../dot8support/MaskError.lean)
- [Aperture](../dot8support/Aperture.lean)
- [Orientation](../dot8support/CL287Orientation.lean)
- [Peak](../dot8support/Peak.lean)
- [OneStepVisibility](../dot8support/OneStepVisibility.lean)
- [MirrorOverlap](../dot8support/MirrorOverlap.lean) · [Paper H source](https://github.com/antaris82/CNNA-Research/blob/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_H/relational_motion/src/MirrorOverlap.lean)
