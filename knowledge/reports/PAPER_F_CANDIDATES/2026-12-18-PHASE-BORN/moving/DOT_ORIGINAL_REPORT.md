# Arbitrarily many marked siblings and the full-marking hidden collective mode

Native CNNA candidate drafts for Paper E/F. Replay base 9a30ee47e3fc96bd42a57d17998ec3588457abd1, tree f8c80afb5c31ddb8856cfec1a8fef0105a0de6e0. Observed successor 0d678c3803e4fc95ae69840744b0b436200adcb5 changed only seven archival events. No repository write, catalogue registration, claim, seal or independent check.

## FullMarkingDraft

For a fixed arity P, take actual visible sibling modes e_i, actual child projections P_i, and the base read Q, on one named Ω Haar energy completion. For distinct marked list L construct a different collective vector from the visible sum:

    g_L = Σ_{i∈L} P_i e_i.

The kernel proves Qg_L=gap·Σ_{i∈L}e_i, and each selected child reads P_i g_L=P_i e_i. For the full enumeration, the known visible collective sum is zero but the new g_L has positive energy (P−1)/P², and each child carries exactly 1/P of that energy. It is a coherent hidden collective direction for the base cut, not an empty state and not an exclusive child entry.

The actual word (the enumerated child reflections followed by the base reflection) sends g_L to parity times itself. Its signed paired read thus evolves by that same parity on **every ambient input** without forcing from other coordinates. No new phase angle or independent duration is derived: a parity read by itself is not a continuous clock. One primitive child reflection does not preserve this ray; it preserves the sign in its own child and reverses the sign in each other child. The exact overlap with the original normalized ray in one such step is 2/P−1 (the kernel proves the unnormalized identity). At P=2 the two rays are orthogonal; this is a coherent change, not loss of energy.

## MarkedFamilyDraft

For any reduced or full list L, use the actual generator family consisting of e_i and P_i e_i for all i in L. The single-child rank-one formula, on the visible chart generators, is

    P_i e_j = amplitude(j,i) · P_i e_i.

Kernel: the span is invariant under every word in the base and marked child reflections, no chosen order or fixed timestep required. It is the smallest real-linear invariant span containing a selected e_j with j∈L: the rational coefficients amplitude(j,i) on this chart are all nonzero, so from e_j every marked projected line is recoverable in the linear span; the base projects it back to a nonzero multiple of e_i. This is span generation, not observational reachability of arbitrary linear combinations by a single unpadded word.

Analytical dimension, not another native theorem: for distinct L with m marks the visible Gram rank is m if m<P and P−1 for full marking. The m projected lines are nonzero and orthogonal. Their intersection with the visible subspace is zero: on the visible subspace the compressed marked projection has eigenvalues λ=1/P² and μ=(P−m)/P³ on the two nondegenerate sectors, both below one. This yields 2m or 2P−1. The native claims are in terms of actual linear span, not a dimension API. No single geometric region, detector event, counting law or suppression rule follows.

## Reproduction

check.sh builds the registered dependencies and both isolated sources, runs the external all-constant audit, scans native sources and runs exact arithmetic controls. Audit.lean.txt is not imported by the drafts. Exact controls exercise the parity algebra and child-share identities, not physical locality or a detector. Reuse integrated CL-95, CL-103, CL-107 and CL-21, plus the same actual sibling disjointness and Gram lemmas as the earlier switched-block package.

## Executed replay

Lean 4.35.0; dependency build 1153 jobs; both isolated modules exit 0 without warnings. Audit: 131 declarations, all within propext and Quot.sound. Exact controls: 4094 single-step fixtures and 5912 order/parity fixtures.
