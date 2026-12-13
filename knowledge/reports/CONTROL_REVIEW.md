# Problem-oriented control review (unified snapshot 02)

All conclusions refer to the host-accepted 0206 source, without a new kernel run. P49–P55 in RECORDS.tsv are the canonical new profiles. Existing analytic results of phases 0118 (endpoint rank / trace norm), 0153 (angular transfer), 0154 (safe routing existence), 0178 (cell observability) are not claimed as new.

## Analytic deductions to review

P50: M=[[19,1],[1,19]], inverse [[19,-1],[-1,19]]/360. Its infinity norm is 20/360=1/18; symmetric eigenvalues 18,20 give condition number 10/9 in Euclidean norm. With calibrated additive error <= eps in infinity norm, inverse decoder reaches eps/18. The two opposite inputs +/-eps(1,-1)/18 both permit zero reported data, so every decoder has at least that worst-case error. This is not a claim about raw reads or normalized states.

P51: restrict a fixed word to a d-dimensional dark subspace. The actual scalar-factor theorem gives at most c scalar linear functionals, where c counts crossed letters. Its kernel is contained in the kernel of the full regional history map, so rank(history)<=c. An injective history requires c>=d. The analogous endpoint bound is already in 0118; this uses the full history factorization, not a new endpoint proof.

P52: for each fixed prefix n<=m the explicit unit bank mode x is read as zero; linearity gives the same data for -x. For any decoder value z, 2=||x-(-x)||<=||x-z||+||-x-z||. Thus worst-case norm error on the unit ball is >=1 and the zero decoder achieves 1. Pointwise cofinal recovery has a different quantifier structure, so no contradiction.

P54: for a bare crossing relative to fixed Q, the already derived off-diagonal singular value g=2sqrt(lambda(1-lambda)) is bounded by sqrt(8/9) on [0,1/3]. Commuting prefix/suffix preserve dark/visible subspaces and norms. For a unit dark input the final exterior energy is >=1/9. For unit target y in ran Q and final unit z, <z,y><=||Qz||<=sqrt(8/9); squared error >=2-4sqrt(2)/3. In particular exact pure transfer is impossible for a nonzero input with one crossing. Do not apply to arbitrary composite complement gates. Existing native 0201 proves a different two-input midpoint/rank exclusion.

P55: pair extensionality applied to p3rq_prepare_word_pair gives W=I-2P where P is the sum of the two rank-one orthogonal shell projections. W x+x=2(x-Px). Pythagoras proves the distance to ran(P) is ||x-Px||. This is a quantitative eigenspace test, not a physical state preparation operation.

## Source reuse and scope

The full registered source and declaration-metadata scans use eight targeted regex families. CONTROL_SOURCE_HITS.tsv, CONTROL_METADATA_HITS.tsv and CONTROL_DOCUMENT_HITS.tsv preserve raw hit rows; not every hit was read semantically. All 3007 source hashes checked against the prior canonical queue. Exact source ranges and host hashes for the new anchors are in ANCHORS.tsv. Prior records remain intact. Relevant literature abstracts/bibliographic references only; no priority assessment. No mathematical Lean changes, no fresh kernel run, no Dot import. Registry and release validators are deliberately untouched: before replacing them the full declaration universe, premise classifications, direct and contracted graph, release validation and legacy consumer interfaces must be accounted for. The catalogue currently cannot replace all release functions.

## Executed independent finite counterchecks

See CONTROL_CHECKS.log and rebuild/check_control.py. Exact Fraction checks of the calibrated entry decoder, actual arity-angle formula, and finite preparation projection model. All passed; these are neither universal proofs nor fresh Lean runs. All 77 current-round source ranges and exported type/value hashes independently rebound to the archived source and HOST_0206 metadata.
