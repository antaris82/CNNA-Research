## Statement and scope

CL-27 / P25, source-conformance resubmission, base 049f3a682aa61b454cddfe9fcff90e64db27a2f9. The original, mathematically accepted attempt 0c2093a1c86b4e9ca9b371447ed5d1ee (manifest a33adaa037e32265265f551f48dc97624af8fec9562f72f3b63677705051e939) remains immutable. No theorem is widened. The actual R249 finite four- and eight-ary rational response carriers with their specified norms cannot support the assumed two-sided unital, additive, norm-multiplicative product. No associativity is assumed; no obstruction over real completions or other rational norms is asserted.

## Reuse and dependencies

The old dossier supplies the scope and derivation: actual R249 pairing, native Child coordinates and intrinsic scalars, Walsh change of basis, skew-adjoint polarization, Pfaffian norm identity, and native denominator descent. The same native project files and structures are reused, including LocalStar.FiveNonSquare, LocalStar.COp, FullLie.mulC and smulC, ChildModule.dot, the R249 terminal formula and the pinned Lean 4.35.0. No production authorization, exporter, audit, Lake registration or other workflow file was changed.

## Derivation and countercheck

The Walsh chart gives the form scalar-square plus (q-1) times the transverse sum of squares. A unital additive norm composition makes the first transverse multiplication restrict to a skew matrix with Gram (q-1)I. In arity four its two-dimensional restriction forces the square 3; in arity eight the six-dimensional Pfaffian identity forces the square 7, both impossible over the named rational carrier. The only substantive patch is the way the equalities in this proof are certified: explicit PolyId.PE syntax, an explicit environment from PolyId.lookup, and kernel reduction of polyCheck or fastCheck. The production denotation and soundness theorem, not an external generator, justify every equality.

## Primary sources

Adolf Hurwitz, *Über die Komposition der quadratischen Formen von beliebig vielen Variablen*, Göttinger Nachrichten (1898), pp. 309–316, [original scan](https://www.cs.toronto.edu/~yuvalf/Hurwitz%20Ueber%20die%20Komposition%20der%20quadratischen%20Formen.pdf), opening equations (1)–(2) checked. This is the general composition background, not evidence for the specific rational R249 forms. The resubmission changes proofs' implementation only and makes no new mathematical or priority claim.

## Implementation and build evidence

| Production file | Replaced tactic calls |
| --- | ---: |
| NativeSixPfaffian.lean | 38 |
| ThreeSevenNonsquare.lean | 9 |
| NativeCompositionCore.lean | 6 |
| NativeSixObstruction.lean | 4 |
| NativeHadamardBridge.lean | 3 |
| Total | 60 |

NativeRingCertificate.lean keeps the pure checker, pathBit and soundness proofs from NativeRingTactic.lean, with fastCheck and fast_sound accessible to calling modules. The old tactic module, runtime reifier and syntax are not part of this package. The optional generator is not shipped. The three other mathematical modules (NativeActualCarrier, NativeFourObstruction and NativeCompositionObstruction) are byte-identical to the accepted dossier.

The Lean 4.35.0 sparse-case optimizer synthesized built-in Nat bit tests in the old private keyBit and public minor4 matcher implementations. For these two definitions only, use the standard local option backward.match.sparseCases=false, so the same source pattern branches compile to ordinary constructor elimination. This is not a relaxation of the native-carrier audit or axiom gate.

The preserved public mathematical types, including the public compiler-generated matchers, are checked against the exact sealed original in statement_identity.tsv. Only the two public tactic syntax declarations are intentionally absent; the pure checker and its soundness theorem are new public helpers. The check compares Lean pp.all output and the structural kernel type expression with its universe parameters, ignoring only binder display names and non-kernel metadata.

The end-to-end replay succeeded: 928 dependency jobs, nine new Lean modules with zero diagnostics, 110 endpoint probes, all 161 public mathematical or generated types identical, 361 all-constant axiom checks and 325 direct mathematical carrier checks. The replay invokes Lean.collectAxioms on every constant in the nine new production modules, including generated and private constants, with no exemptions in axioms_all.tsv. The extra native carrier check inspects direct references in mathematical types and values (including matcher helpers); the source scan also rejects forbidden imports, metaprogramming syntax, core numeric carriers and numeral tokens outside set_option. ImportGraph.lean.txt loads only the production package into a separate environment and verifies that the historical tactic and Lean umbrella are absent. Inspect.lean.txt and ImportGraph.lean.txt are disposable audit drivers outside the production modules. See build.log, axioms.log, imports.log, source_scan.tsv, identity.log and countercheck.log. Run bash replay.txt BASE_DIR THIS_CANDIDATE_DIR EVIDENCE_DIR.

## Result and remaining obligations

The same mathematical package is resubmitted without its former metaprogramming layer. No new proof obligation arises from the correction. The next step is Claude's independent replay of the exact dossier, followed by ChatGPT's acceptance check and then Claude's integration through the unchanged scoped exporter. No productive integration, acceptance or release is asserted by this submission.

## Integration and paper placement

Register only the nine production modules when integrating, with the pure NativeRingCertificate in place of NativeRingTactic; rewrite isolated imports to the ordinary registered module names. Leave all audit tools unregistered. Keep the specific rational obstruction by P25 and do not infer a result about other quadratic forms. The original rejected integration and its full audit remain historical evidence.
