# CL-322 — choice-free decimal CLI input, exact K9 reuse

## Statement and scope

Claim: 24e544d01ad64d81ac904e1f00ac1d20, base a99521bdc2a29e6600c582cac4147a317f37398a (baseline 1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9). Local canonical replay at f904a67a4f30476a6aecf5560bdcd3f1c4cdafd4, conflicts 0. Lean 4.35.0, no Mathlib. This is an IO boundary obligation, not a new mathematical number tower. Standard Nat, UInt8, Char, String and literals in byte/CLI code are deliberate; no new Nat arithmetic is introduced into the CNNA mathematical layers.

The exact stock native endpoints are:
* NativeDecimal.bytes_spec (cs : List Char) (n : Nat) (prev : Bool) : decimalBytes (cs.flatMap String.utf8EncodeChar) n prev = spec cs n prev.
* NativeDecimal.ofList_spec (cs : List Char) : decimalUtf8? (String.ofList cs) = spec cs 0 false.
* NativeDecimal.native_spec (s : String) : ∃ cs : List Char, s = String.ofList cs ∧ decimalUtf8? s = spec cs 0 false.
* NativeDecimal.demo_spec and gain_spec prove equality of the actual CLI argument parsers with the grammar specification for every list of lists of Char. This includes defaults, invalid counts and every rejection (Option equality is not limited to successful parse). The native_spec representation theorem covers every Lean String without requiring a choice function.

The parser recognizes ASCII decimal digits and a single underscore between digits, with at least one digit, no leading/trailing underscores, no sign, whitespace, non-ASCII digit or other character. Arbitrary precision Nat accumulation is part of CLI representation only. It does not derive a physical detector, modify thresholds or assert a SI time-scale.

## Reuse and dependencies

Searched canonical main for NativeDecimal, decimalUtf8?, DecimalSpec, and both endpoint names. The existing K9 unsealed review source designated by CL-322, and cited in Paper E R2 EVIDENCE.md, supplies the entire proof already. No second parser or redundant universal equality was invented. Exact source revision e43c4db46ade7de13253370d911426d110a5684b, tree bacdb8a1ec6989527db83c339edeb4125fb9881c, ref review/paper-e-k9-native-io-ddfb9de1. The commit object SHA was rehashed locally and the remote ref checked. The five target files in src/ are byte-identical to their original locations listed in source-pins.tsv. The standard library comparison is provided as reference/CompareDecimal.lean.txt, not a native Lean module.

The two driver proofs depend on the unchanged K9 binary engines, Contacts and UniformGain. The exact graph is materialized from the pinned Git object via prepare.py, with 206 target/study nodes and 32 direct production dependencies. Of these 206 nodes, 139 sources are byte-identical on canonical claim base and replay; 67 are from the pinned K9 review branch and not part of main. 5 are target files, 201 are support. The accepted CL-291, CL-306 and CL-307 manifest digests and every listed file were rechecked; their matching support source bytes agree (accepted-support.tsv). No sealed candidate is changed or re-adopted as part of this one.

The one and only temporary build adaptation is the exact JointStep resolution already prescribed by the K9 author's replay.py: the study JointStep and integrated Phase3_0261.CL288JointStep sources are byte-identical. After an initial duplicate-declaration error at ReducedDecision, the temporary flat JointStep.lean was reduced to a single import of the integrated module, with all source identities checked (adapter.tsv). This changes neither target code nor any canonical source. No changes to production Lake configuration or imports.

## Derivation and countercheck

ChatGPT authored the K9 native parser, argument handling, grammar proofs, executable revisions and reference comparison. Dot made the fresh isolated replay, provenance verification, independent scalar-value tests and candidate package; both actors are disclosed, so this package requires an independent non-author review. The accepted CL-291, CL-306, CL-307 support provenance is separately preserved.

The first byte of any non-ASCII UTF-8 encoding is at least 128, so cannot be an ASCII digit (48–57) or underscore (95). non_ascii and encoded_step establish every character's step, including rejection. Induction on the list simultaneously generalizes the accumulator and preceding-digit Boolean; bytes_spec proves equality with the independently defined predicate and fold. ofList_spec links String.ofList UTF-8 encoding to the concatenated character encoding, and native_spec uses String.exists_eq_ofList to cover every String. No dependence on a standard parser or choice enters this calculation. The grammar's Option value disambiguates acceptance and rejection and the CLI wrappers preserve the result for all argument counts.

The separate reference proof proves NativeDecimal.decimalUtf8_eq (s : String) : decimalUtf8? s = s.toNat? and demo_eq/gain_eq for arbitrary argument lists. Its statement itself mentions the standard Lean parser, which imports Classical.choice transitively via slice iteration. This is an explicit comparison boundary; it is not part of the native theorem dependency graph. It is replayed only in a separate environment.

The independent UnicodeControls proves nothing by sampling, but actually executes the native parser on every valid Unicode scalar value, both alone and embedded in the ASCII context "1" ++ c ++ "2", with an independent arithmetic expectation rather than String.toNat?. All 1,112,064 scalars (2,224,128 exact checks) passed, including 3- and 4-byte and rejected non-ASCII inputs. The universal Lean theorems are the correctness evidence, not these tests.

## Primary sources

The primary sources are the exact project's K9 revision (linked above), canonical CL-322 target / Paper E R2 evidence map, and the pinned Lean 4.35.0 library definitions of String.ofList, String.toUTF8, String.utf8EncodeChar, Char.isDigit and String.Slice.toNat?. No external physical result is assumed or imported. The direct reference theorem names the exact pinned Lean standard parser, not a different implementation or a claim about another version.

## Implementation and build evidence

Final isolated native build: 206 study/target modules, one exact import adapter, 32 direct stock production modules; Lake stock build 1,171 jobs (using existing production cache, no claim of entire fresh production build). All 206 study sources freshly translated with -DwarningAsError=true, no warnings. The initially attempted monolithic leanchecker process exceeded resources (exit 137), recorded as such; subsequent batches use independent processes with 12 modules each.
All-constant environment audit: 11,020 declarations including private/generated helpers across 205 nonempty study modules; the JointStep import-only adapter defines no constants. Profiles: 7,210 axiom-free; 972 Quot.sound; 84 propext; 2,754 propext and Quot.sound. Exactly 81 declarations in the five target modules (NativeDecimal 6, DriverArguments 8, DecimalSpec 51, Demo 7, Gain 9). NativeDecimal.decimalUtf8? is axiom-free; both actual main declarations use only propext; the grammar endpoints use propext and Quot.sound. 1,170 transitive production source pins were matched to K9, claim base and replay. The detailed sorted audit is split across axioms-all-*.tsv with aggregate SHA-256 in axioms.log. The initial and final stock logs are separately preserved in ordered shards; source scan confirms the 206 native study sources exclude the reference comparison and disallowed proof constructs.
External comparison: translated and kernel-replayed independently, 20 declarations, 8 with Classical.choice. Its axioms are explicitly reported in reference/axioms.log and never permitted in a native declaration. No reference equality is imported by either executable.
The sequential 12-module kernel replay completed all 206/206 modules, exit 0. Both drivers were run: 19 command invocations (including 10 deliberate usage-error cases); default, underscore forms, invalid inputs, 21 and 64 block traces, six bits per block matched to the independent unreduced amplitude checker; gain boundaries (20,202) false, (20,203) true, (0,8) false, (0,9) true. The original finite test checked 37,449 strings plus 12 expected outputs, all passed. Additional Unicode scalar check: 2,224,128 exact tests passed. The runtime controls and all endpoint probes are recorded; no unsupported hardware/OS claim.

## Result and remaining obligations

Already present, full requested scope reproduced and isolated. Candidate ready for independent review; not accepted, integrated or closed by Dot. No new mathematical or technical child obligation is needed for the stated parser equality and driver checks. No physical interpretation or claims beyond the actual CLI parser and selected demonstrations. The reference dependency is explicitly external. The 67 K9 branch-only modules are exact pinned study prerequisites, not a production-integration proposal.

## Integration and paper placement

Paper E R2 §8.8 executable reproduction, not the measurement model. The parser/grammar and both demonstrations are a choice-free IO infrastructure candidate; retain the two executable entrypoints separately (each declares its own global main). Keep the technical Nat/UInt8 domain at the IO boundary. Do not add the reference comparison or audit scripts to the native production import graph; do not integrate the K9 study closure wholesale merely because the two executables compile against it. Existing binary and mathematical prerequisites retain their own catalogue/source scope. No mathematical premise, detector claim, prior certified theorem or repository workflow changes.
