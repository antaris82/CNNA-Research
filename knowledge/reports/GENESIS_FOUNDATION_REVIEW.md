# Genesis as a cross-thread orientation — unified review 06

**Basis:** the existing `ORIENT-GENESIS` in `GENESIS_GUIDE.md`, integrated native host 3.0206 and UnifiedResearch05. This is a thematic synthesis and source/graph audit, not a new kernel theorem, physical theory, or competing research thread. The registered Lean sources are unchanged. The four profiles P76–P79 retain the previous findings from Claude and Dot; `FOUNDATION_ORIENTATION_LINKS.tsv` connects 26 records to the existing editorial orientation.

## 1. Minimal specified constructions, not uniqueness of foundations

Lean's dependent type theory permits inductive types and their recursors; it also provides `Quot`. The project **uses** the inductively defined prelude `List`, and declares its own one-constructor `UnitChild`. These are specified constructions, not a deduction that type theory forces this single universe of mathematical objects. The rules, `propext` and `Quot.sound` must not be erased from the account of the accepted kernel basis. See the Lean language reference, *Inductive Types* and *Quotients*, https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/ and https://lean-lang.org/doc/reference/latest/The-Type-System/Quotients/ (reference consulted, not a version-specific replay). The classical list/free-monoid universal property is not novel; see *List Objects with Algebraic Structure*, FSCD 2017, DOI 10.4230/LIPIcs.FSCD.2017.16 (abstract consulted).

Actual sources:
- `PrimitiveTree.UnitChild`, `PrimitiveTree.UnaryPaths`, `TreeNumbers.PathNaturals`: `TreeN := UnaryPath := List UnitChild`; empty path, one step, concatenation, repeated concatenation. `TreeN.recN_unique` is the explicit recursion uniqueness theorem.
- `PrimitiveTree.FiniteWords`: `Word α := List α`; newest step at head, `c :: w` is the child operation. `WordAlg.unary_appL_eq_add` proves equality of the two operations on the definitionally identical unary carriers; do not identify independently defined concatenation operations by syntax.
- `WordAlg.lift_unique`, `UnaryUniversal.treeNLift_eq_lift`, `UnaryUniversal.unary_free_monoid`, `UnaryUniversal.treeZ_group_completion`: universal properties of words, unary counts and normalized signed pairs. `TreeZ` is a structure with two `TreeN` fields and a normalization proof, not a kernel quotient; `mkZ_sound` and `mkZ_exact` give its exact raw-pair equivalence.
- `WordPre.pathSum_universal`: the unique monoid homomorphism to `TreeN` sending each generator to one; valid also for the empty alphabet. `DepthQuotient.count_realize`, `realize_count`, `count_add`, `count_mul`: depth classes are identified with unary numbers when a letter is provided. The counting structure does not require branching.

## 2. First structural threshold: branching, commutativity and retained information

`WordAlg.appL_comm_iff` and `PathInfo.pathSum_injective_iff` each characterize their respective property by `∀ a c : α, a = c`. Consequently the two properties are equivalent constructively, without deciding whether the alphabet is subsingleton. Explicit distinct letters yield distinct words of equal depth and a noncommuting word pair. Conversely, under `DecidableEq α`, an explicit unequal equal-depth pair yields two distinct letters (`Alph.exists_ne_of_words`). An explicit noncommuting pair supplies such a pair because `WordAlg.depth_appL` and `TreeN.add_comm` give equal depths of the two concatenations. Do not equate mere negation of a universal with an existential witness in arbitrary constructive logic.

An optional common endpoint (CL-67) concerns any monoid homomorphism `f` from words, with a specified letter `a0`: it factors through pathSum iff all one-letter images agree. Necessity follows from equal singleton depths; sufficiency from structural induction/free-monoid uniqueness with unary iteration of `f [a0]`. This is a short mathematical corollary; reuse existing `WordAlg.lift_unique`, `WordPre.pathSum_universal`, `UnaryUniversal.treeNLift_eq_lift` and `Info.factors_iff_quot`. No implementation is requested in this collection phase.

## 3. Rationals: exact presentation boundary and information fibers

`TriplePath α` stores three pairwise distinct words and a strictly positive gap between the second and third path lengths. Numerator is `mkZ` of the first two lengths; denominator is the positive difference of the second and third. `TreeQ α` is the `Quot` of valid triples by cross multiplication. Under `DecidableEq α`, `Alph.realization_iff_two_letters` gives an exact iff for every fraction datum to have a triple witness. The necessity uses the zero numerator and distinct equal-length words. A `TwoLetters` instance supplies the actual letters and distinction in Type.

Crucial correction against an overstrong reading: `TreeQ.orderedFieldIsoFracQ` and `TriplePath.unary_obstruction_scope` in `Research/Integration/TreeAnalysis/FractionCharacterization.lean` already prove that the *ordinary fraction quotient* `FracQ` is a field using unary counts alone. Two letters are necessary only for the pairwise-distinct **triple presentation**, not for rational numbers or fraction fields as such. `TreeQ.fieldIso_unique`, `TreeR.realIso_unique` (note namespace TreeR), and `TreeQ.toFracQ_transfer` show canonicity under the specified interfaces. The representative itself may change: `Prov.r195Equivariant_section_iff_fixed_pair` characterizes the equivariant section for an injective relabelling by two distinct fixed letters.

`NumPre.toFrac_chain` is already a native theorem about exact fibers and explicit collisions at each of three stages: triple addresses -> lengths -> fraction datum -> rational class. `NumRealBridge.realTriple_fiber_eq_mk` and `realLength_fiber` show that the subsequent injective real embeddings add no further identifications on these inputs. The general `TreeR K` uses Cauchy sequences indexed by `TreeN`, with named moduli, modulo Cauchy equivalence. This links to the existing scalar completeness, sequence lifting and logical-strength profiles; it does not assert unrestricted completeness.

## 4. Rootless geometry and operator words

`WordOmega := Word TreeN` is the rooted word tree, literally a list of unary lists. Rootless `OmegaNode axis` in `PrimitiveOmegaCore` is a separately specified inductive carrier: `spine (z : TreeZ)` or `side (z : TreeZ) (c : TreeN) (off : c ≠ axis) (w : Word TreeN)`. `omegaHeight_step`, `omega_descend_comp`, `omega_no_primitive_cycle`, `p3go_no_equivariant_point` give signed height, concatenated descent, acyclicity and the absence of a translation-fixed node. The axis is presentation data, not a selected physical direction; static incidence is not physical evolution.

On the rooted finitely supported potential carrier, `GlobalOp.word_action_faithful` proves identity, composition, and faithfulness of the address shifts. `shiftComb_indep` and `shiftComb_comp` show that the associated finite shift combinations represent the word monoid algebra faithfully with multiplication by concatenation. `shift_comm_iff` gives the same subsingleton criterion for shift commutation. This is not a proof of faithfulness of the primitive reflection group on the rootless carrier.

On the named rootless energy carrier, `p3dn_word_append` gives evaluation of `appL w v` as evaluation of `w` composed with evaluation of `v`. `p3dn_reverse_left_inverse` and `p3dn_reverse_right_inverse` identify reversal as inverse (generator reflections are involutions). `ff_compile_calculated` is a later actual packet compiler, not just a generic free monoid definition.

The native history theorem `HistInfo.complete_order_collision` states that different complete duplicate-free child lists have identical final responses but different second-order history observable. `complete_order_reconstruction` proves exact recovery from the combined data for duplicate-free lists. These statements, and the number fiber theorems, display a shared *question*: which distinctions survive a constructed map? They are not the same quotient or the same information measure. A local projection of a globally reversible state, an arithmetic equivalence class and an ordered history are separate carriers. The regional reduction and DRP profiles P49, P52, P62 and the global history work can be explained in this common framework without conflating them.

## 5. Whole-project kernel dependency evidence

`FOUNDATION_REACHABILITY.tsv` contains the results of reverse traversal of the **direct** exported T (type) and V (value/proof) references, using `environment.tsv` SHA256 b82d112236e76d34f58900f29b95cb9499a30cd9ebbc8d1471ba282b53ae8fd7. The actual exporter uses `getUsedConstants` on type and value expressions; raw graph edges are not transitive imports. The denominator is 33,801 theorem constants among 70,043 non-audit constants (70,154 total including 111 audit constants). Traversal includes generated/private declarations and all exported native constants; counted targets exclude audit-module paths. `List` is external to this export and is reached via its exact direct occurrence in `allTypeDeps` or `allValueDeps`; no traversal through other external library definitions. Counts exclude the seed itself. T-only and V-only are separately supplied; T_OR_V permits mixed paths. For inductive types this raw dependency graph does not artificially add reverse constructor edges. This is not a minimality, indispensability, independence, or axiom-reduction proof.

| Seed | Native theorem targets via T_OR_V |
|---|---:|
| List | 32918 |
| UnitChild | 32394 |
| TreeN | 32375 |
| Word | 26570 |
| ListOps.appL | 24937 |
| TreeZ | 24742 |
| TreeQ | 22823 |
| TreeR | 12622 |
| OmegaNode | 12863 |
| TreeN or Word | 32722 |

For the joint TreeN/Word seed, 27,229 theorem targets have a T-only path. The other targets require value edges or mixed paths in this graph. All counts overlap. A dependency through a bundled instance or proof is a real syntactic dependency but does not imply the theorem statement is essentially about the foundation. The raw counts do not prove that the project covers all mathematics or that the remaining targets are independent of lists. `FOUNDATION_KERNEL_PATHS.tsv` gives 302 actual edge rows for 16 selected endpoints; `rebuild/ur06_graph.py` reproduces these from the serial host export. For example, `ff_compile_calculated` ->(T) `ffIncomparable` ->(V) `ListOps.appL`. `ff_logic_record_lpo` ->(T) `TreeQ.instTOField` ->(V) `TreeQ.archQ_spec` ->(V) `TriplePath.numer` ->(V) `Word.pathSum` ->(V) `Word.rootEdges` ->(V) `Word.rootEdges._f` ->(V) `ListOps.appL` is a mixed path, not a claim that list concatenation alone entails LPO.

## 6. Paper strategy

Use this as the opening orientation of the paper rather than a new independent discipline or a sequence of isolated reconstruction claims. Show (i) typed inductive syntax and its universal properties, (ii) canonical numerical quotients and precise information loss, (iii) intrinsic geometry and faithful actions, (iv) operator protocols and responses, (v) completions and decision costs, (vi) regional reduction, records and the explicit limits of physical interpretation. In the actual mathematical DAG, these are branches with shared ancestors and cross-links, not one linear implication chain. The type-theoretic and free-algebra background is established mathematics; scientific novelty of each project-specific connection requires independent review. Avoid asserting that all mathematical physics follows from list syntax or that physical reality is a list.

## 7. Validation status

No Lean source was changed or compiled in this round. 3,007 registered module hashes were checked against the previous archive, 38,312 declaration metadata rows and all 70,154 native export constants were searched/traversed; 54 curated anchors are source- and host-hash-bound. The existing 42 Dot full-source reports remain reviewer reports, not independently revalidated full module reviews. Primary literature was not comprehensively read. Claude's independent review queue is `CLAUDE_REVIEW_QUEUE_06.md`. CL-10 and release checks remain open. No old registry or historical evidence has been removed.
