# Raw owner instance probe for the comparison batch CL-29 … CL-87 (supplement)

Uploaded by the owner on 2026-12-15 21:08 CET as `comparison_batch_instance_probe.tar.gz`
(sha256 d5d2f0609e197c006612593d173ef6f607280e6d6efc0318dc9ed2e3e3505e96), after the integration
commit 5057f03 had been published with a console transcript of the probe log.

- `00_checkout.log`: HEAD = expected = 35bb12ab51a00090812cade13c71fc30998b6f7c, Lean 4.35.0 eb6cafb.
- `01_instance_probe.log`: byte-identical to
  `../comparison-batch-cl29-cl87/07_instance_probe_console_transcript.log` (checked with diff).
- `InstanceProbe.lean.txt`: identical to the heredoc of
  `../comparison-batch-cl29-cl87/OWNER_INSTANCE_PROBE.sh.txt`.

The published evidence directory, receipts and events are unchanged; this folder only adds the raw files.
