# Native Haar weights and finite twisted trace

This unsealed Paper G draft uses the Haar multiplicities of D1 and the thermal comparison of D2. The new question is how much of a weighted state can be certified before passing to the complex Hilbert representation.

## Exact scope

Fix a positive native integer b, let q = b + 1 and choose a rational per-mode ratio r ≥ 0. In G690 the level multiplicity is mₙ = b qⁿ. Write Zₙ for the sum of mⱼ rʲ over 0 ≤ j < n. The choice of a geometric per-mode profile is an explicit hypothesis of this test.

* `g_word_partition_threshold` and `g_word_normalized_iff` give boundedness precisely when qr < 1. A positive scale a makes 1 the least upper bound of aZₙ if and only if qr < 1 and a = (1 − qr)/b. For qr ≥ 1 the partial sums dominate bn. At r = 0 only the first level contributes.
* `g_word_normalized_remainder` gives 1 − aZₙ = (qr)ⁿ at this scale. `g_word_tail` gives an explicit depth for every positive rational tolerance using the native Archimedean bound of 1/((1 − qr)ε). The proof uses n(qr)ⁿ ≤ Σⱼ<ₙ(qr)ʲ.
* `g_word_first_mass` and `g_word_ratio_identified` recover r from the total level-zero mass at fixed q. Among the actual cylinder weights r = Wₖ₊₁ = q⁻⁽ᵏ⁺¹⁾ a normalization exists precisely for k > 0. In particular W₁ fails. For W₂ the scale is 1/q and the exact missing mass after n levels is Wₙ. These examples test the threshold. They do not select W₂ as a physically preferred weight.
* On the finite Haar coordinate lists of `Phase3_0095.HaarFullMatrix`, write Dᵢ = r to the power of the depth of word i and Φ(A) = Σᵢ Dᵢ Aᵢᵢ. Then Φ(AᵀA) ≥ 0. For r > 0 the entrywise twist σ(A)ᵢⱼ = Dᵢ Aᵢⱼ / Dⱼ preserves products and Φ(AB) = Φ(Bσ(A)). For an operator supported only one level higher, including the displayed child prefix matrix, Φ(AB) = r Φ(BA). The prefix entry at a child and its parent is exactly one. A finite list omitting that edge can still give zero for both reads.
* On the actual ball through depth N, Φ(I) = Zₙ with n = N + 1. The finite restriction at the infinite-volume scale retains the tail defect (qr)ⁿ. The matrix identities also hold for lists with repetition under the specified list multiplication. Use duplicate-free lists for the ordinary coordinate matrix interpretation.

Here transpose is the rational coordinate transpose. A physical Hilbert adjoint would require an appropriate metric identification. The twist is an algebraic identity. Real-time automorphisms, strip analyticity, a state on a completed observable algebra and physical temperature remain open. No O6 forward/reverse contact assumption enters these results.

## Reuse and evidence

Sources at `787a63622f4aa3d77fc100022eed3864adac1792` include G370 for cylinder weights, G690 for the native multiplicity, CL-34 for the native geometric sums and powers in `Phase3_0212.CriticalShellMoment`, and `Phase3_0095.HaarFullMatrix` for the index, product and identity. The private level-sum adapter follows the proof of its inaccessible private `levelSumMatch`. The spectral powers of Phase3_0061, the jump moments of CL-34, CL-25 and CL-88 and the different O6 test in CL-180 were checked for overlap. Existing classical material was read only. No Mathlib extension was used.

Run the two files in dependency order with the matching native imports available and the local output directory on LEAN_PATH.

```sh
lean -j1 -o GWordPartitionDraft.olean GWordPartitionDraft.lean
lean -j1 -o GWordTraceDraft.olean GWordTraceDraft.lean
```

The targeted Lean 4.35.0 check used an existing build cache. All 541 repository source files in the scanned transitive import closure matched the reference checkout byte for byte. Of these, 36 missing modules were compiled from the reference sources. The other 505 used cached objects. This was an isolated check without a cold host build, catalogue approval or independent candidate review. The log records source hashes and axiom queries on all 23 public theorems and nine public definitions. Each reports only `Quot.sound`.
