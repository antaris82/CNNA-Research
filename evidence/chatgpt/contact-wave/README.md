# Finite packets on Ω

Wave.md supersedes the earlier discussion of stationary reflection in contact-cascade/Cascade.md. The previous algebra for a fixed drive remains valid.

Base 4714ce3ed32849e85680a6a70524e952d7f72d03. DriveCheck.lean is Claude's unchanged file from a4422be66ba3b84073c2b33b70aaa4067d96248e, evidence/claude/contact-cascade-review, SHA256 d08a823c35306fef0aeb7aac30a5b4b1bfdf43ba927afedfaa41ac2d67813caa.

Follow the contact-cascade README through the compilation of Series. Copy the files in this directory into that same temporary working directory. With the same Lean 4.35.0 environment run

```bash
set -eu
lean -DwarningAsError=true -o DriveCheck.olean DriveCheck.lean
lean -DwarningAsError=true -o Wave.olean Wave.lean
lean AuditWave.lean
lean --run ReplayWave.lean
python3 checks.py
```

Wave contains 24 theorems. Local builds used cached native dependencies and fresh evidence targets. Of 41 named profiles, 38 use propext and Quot.sound, three use Quot.sound alone. Kernel replay returned 134/139. The five exclusions are individually named partial runtime helpers. Replacing alternating coefficients with constant coefficients broke the proofs. The rational checks cover 6864 sample pairs and the second-cycle ledger.

* energy, endpoint, sharp and finiteLaw prove the squared norms and identities without division.
* adj, step and window connect bilateral evolution to the inlet probe. The predicate sees tests the full incoming sequence. It leaves outgoing modes unconstrained.
* packetResponse uses a matched initial load. coldComparison and delayedComparison compare empty initial loads. The packet length is n+1 and the latter tests n+2 zero samples.
* The two-contact path length d in the source is independent of the sampling interval. The note uses d for the contact coefficient instead.
