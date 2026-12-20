# Regeneration by two positive, noncommuting comparison generators

This is a constructive comparison, proposed CL-286, not an inferred coupling. Use the actual previously derived flat band E in (0,2) and the equal-band fold of [SPECTRAL_CLOCK §5](../active_reference/SPECTRAL_CLOCK.md). No independent oscillator or new spectral gap is introduced. Classical comparison uses the already derived complex structure. The aim is to exhibit exactly what changing the direction of the generator, rather than scalar feedback, can achieve.

## 1. A second positive generator made from the same existing gap

Fold into energies E and E+1 with E in (0,1). With L=L_1, define the Pauli operators X=L+L*, Z=LL*-L*L, Y=(L-L*)/i. On the folded fiber they have the usual matrices. H=(E+1/2)I-Z/2. Define G=L-L*, so G*=-G, G^2=-I (the two half bands exhaust the carrier). The explicitly constructed unitary V=(I+G)/sqrt(2) is complex-linear and real orthogonal in the original carrier. Direct multiplication gives V Z V*=-X. Hence

    H' = V H V* = (E+1/2) I + X/2.

H' is positive with exactly the original spectrum. A different generator relative to the unchanged read L is a different dynamics, not just changing notation. Starting with any normalized folded packet (f,0), C_1=0 under H and stays zero. Under H' its folded coefficients become cos(t/2) f and -i sin(t/2) f times the common phase exp(-it(E+1/2)). Thus C_1=-i sin(t)/2: a previously missing gap read is regenerated and then periodically lost. This is not an energy-conserving operation relative to H individually: the old H expectation grows from the initial energy expectation of f by sin^2(t/2). H' itself is conserved. Supplying this term as an actual autonomous process would require a justification of the new conserved quantity (or exchange with other degrees of freedom).

## 2. Simultaneous competing generator comparison

Set H_c=(H+H')/2. Equal weighting is a symmetric comparison choice, not a derived update policy. Both summands are positive bounded, so H_c is positive bounded; explicitly

    H_c=(E+1/2)I+(X-Z)/4.

The two components fail to commute, since [X,Z] is nonzero. There is one derived rotation rate 1/sqrt(2) in the folded block, no independent adjustable frequency once this averaging choice has been made. On the same starting packet (f,0) use phi=t/sqrt(2). The unitary is exp(-it(E+1/2))[cos(phi/2) I - i sin(phi/2)(X-Z)/sqrt(2)]. Direct coefficient multiplication yields

    C_1(t)= -(1-cos(phi))/4 - i sin(phi)/(2 sqrt(2)).
    <Z>(t)=(1+cos(phi))/2.
    <X-Z>(t)=-1.

At t=pi sqrt(2), C_1=-1/2 attains the largest possible modulus for a unit folded state (2|a b|<=|a|^2+|b|^2). At t=2 pi sqrt(2) it vanishes again. The invariant combination X-Z shows how the change in the old population imbalance compensates the newly generated real phase component. This is genuine regeneration of the old chosen gap, unlike the read recovery or scalar-rate modulation in MONOTONE and FEEDBACK. It is not asymptotic phase locking, a detector, entropy production, or an irreversible record. Under one common unitary no distinction of two inputs is contracted in full norm. No convergence toward a preferred nontrivial phase for all states follows.

## 3. Native and physical boundary

Every factor is constructed from the existing gap algebra of the conditional group; no further dimensions or independent spectral frequency were supplied. But choosing the half-band gap, V, H' and the equal-weight sum as the dynamics remains a mathematical choice. The original Ω construction has not been shown to issue that coupling through its competing response operations. H and H' individually need not commute with the combined generator. If one demands conservation of the original H rather than H_c, this particular comparison fails; a physically motivated exchange or alternative generator must be derived.

Classically the bounded-generator Lie-Trotter product of alternating H and H' evolutions converges to the H_c group. The prior strong finite-real-rotation synthesis from MIX can approximate V on compact sets by first truncating to finite real spans and extending finite isometries, with conjugate approximations on those sets. Such programmed realizability of a comparison does not imply actual autonomous competition. No implementation or native Lean certificate is claimed here. The decisive next target for CL-282 is to derive a response-controlled coupling which is noncommuting in the gap algebra, rather than a scalar regulator, and simultaneously find an asymptotically retained record with controlled read disturbance. Exact finite-time protected entry remains obstructed for any resulting bounded, closed autonomous group by RECORD.

## 4. Controlled native reachability of a regenerated gap

For the specific prepared unit x=(f,0) in the mathematical fold and y=U_c(pi sqrt(2))x, one has C_1(x)=0 and |C_1(y)|=1/2. For every eps>0 choose normalized finite real coordinate approximants x_F,y_F (the original actual edge basis), both with norm distance <eps/4 from x,y, in one finite connected coordinate span of dimension at least two. There is a special orthogonal finite matrix sending x_F to y_F (complete two oriented orthonormal frames or use a plane rotation). Its extension fixes the complement. As in PROGRAM §1, decompose it into adjacent rotations routed over the finite connecting edge set and apply MIX's strong positive-native-word synthesis. For sufficiently accurate word W, ||W x_F-y_F||<eps/2. Isometry and the triangle inequality give ||W x-y||<eps. Because L_1 is a contraction, |C_1(W x)-C_1(y)|<=2 eps on unit states. With eps<1/8, the ACTUAL finite native word therefore produces a missing collective gap with amplitude >1/4 in this prepared test. This is an existence deduction from MIX, not a numerically executed word or constructive angle extractor. The word is chosen for the preparation/target. It does not derive switching, equal averaging, attraction, or recurrent execution from the autonomous responses. No physical input is obtained by merely expressing a spectral packet in the original coordinates.
