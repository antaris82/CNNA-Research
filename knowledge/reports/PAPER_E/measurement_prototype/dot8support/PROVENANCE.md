# Frozen imports for the interferometer

`upstream.tsv` gives the original module names, SHA-256 digests and repository
paths in antaris82/CNNA-Research. The CL-287 files match the pins supplied
with Dot's delayed-choice study. TwinMirror is already provided by the
existing adapter. MirrorOverlap comes from PAPER_H. These are source
snapshots for reproducing this study. Their use implies no change of
candidate status.

The existing study already uses a different module named Orientation.
To keep both on one search path, the CL-287 file was renamed to
`CL287Orientation.lean`. Its contents are unchanged. In `Peak.lean` change
the first line back to `import Orientation` to reproduce its upstream digest.
All other digests match directly. The Lean namespaces are unchanged.

After TwinMirror and OmegaConsequences the following order works.

1. MirrorOverlap
2. MirrorReadout
3. Recombination
4. MirrorVisibility
5. ReadError
6. MaskError
7. Aperture
8. CL287Orientation
9. Peak
10. OneStepVisibility
11. DotDelayedChoice
