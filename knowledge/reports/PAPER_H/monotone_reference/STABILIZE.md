# A spectral coupling that regenerates and asymptotically stabilizes a collective gap

**Proposed CL-287.** This strengthens COUPLED's periodic comparison. Work in the same folded spectral carrier of the stipulated weighted Ω group, with H=(E+1/2)I-Z/2, L=L_1, X=L+L*, Z=LL*-L*L, V=(I+L-L*)/sqrt(2), H'=VHV*=(E+1/2)I+X/2. All identities are analytical. No new physical degree of freedom, independent oscillator, continuous tuning parameter or external timing signal is introduced.

## 1. Operator-derived energy weight, but still a selected law

The existing folded energy operator Lambda=H-L*L is multiplication by E in (0,1) and commutes with H, H', and the Pauli block. Define the positive bounded comparison generator

    H_Lambda=(I-Lambda)H+Lambda H'
             =(E+1/2)I+[E X-(1-E) Z]/2.

Because the coefficient operators are commuting positive contractions and both summands positive, the new generator is positive. Its fiber splitting is omega(E)=sqrt(E^2+(1-E)^2), in [1/sqrt(2),1], nonconstant. Nothing here proves that the underlying interacting Ω responses intrinsically choose this operator combination: the use of the already available Lambda as the weight is a new, explicit comparison law. H need not be separately conserved under it. Distinguish the absence of an extra free coefficient from derivation of the update law.

## 2. Restoration from zero and asymptotically stable read

For normalized folded input (f(E),0) with f in L2((0,1);W_C), the old gap C_1(0)=0. The fiber Bloch vector initially (0,0,1) rotates about n(E)=(E,0,-(1-E))/omega(E), with angle omega(E)t. Thus the original gap read becomes

    C_1(t)= -1/2 integral_0^1 ||f||^2 E(1-E)/omega^2 (1-cos(omega t)) dE
            -i/2 integral_0^1 ||f||^2 E/omega sin(omega t) dE.

All oscillatory coefficients are in L1. On each of (0,1/2),(1/2,1) the function omega is smooth strictly monotone with nonzero derivative. Changing variables to omega pushes each weighted L1 coefficient to an L1 function (the stationary point is a null set). The Riemann--Lebesgue lemma then kills both oscillatory integrals in the actual continuous-band limit. Therefore

    lim_(|t|->infinity) C_1(t) =
       -1/2 integral_0^1 ||f(E)||^2 E(1-E)/(E^2+(1-E)^2) dE < 0.

The strict inequality holds for every normalized packet in this lower band because the integrand multiplier is strictly positive in the open interval. Unlike COUPLED, this read regenerates from zero and approaches a nonzero constant on both time ends. For f supported in [1/4,3/4], the ratio is at least 3/10, so |C_1(infinity)|>=3/20. For the flat unit spectral packet it is exactly pi/8-1/4 in magnitude, because E(1-E)/omega^2=1/[1+4(E-1/2)^2]-1/2. These are preparation-scale comparisons, not a Born outcome or attracting global state.

More generally for any two folded components a(E),b(E) in L2 the fiber Bloch entries are L1: r_x=2 Re <a,b>, r_y=2 Im <a,b>, r_z=||a||^2-||b||^2. The same change of variables removes oscillatory terms of the Bloch rotation; the global limiting vector is integral n(n dot r)dE. In particular

    Re C_1(infinity)=1/2 integral (E^2 r_x - E(1-E)r_z)/omega^2 dE,
    Im C_1(infinity)=0.

This is a genuine limiting read, not time averaging of a periodic curve. Uniform continuity with respect to the initial preparation follows from |C_1(Ux)-C_1(Uy)|<=2||x-y|| for unit x,y, valid at every t, and passage to the limit. The global group remains unitary/reversible; oscillatory fine information has not disappeared. There are also preparations with zero or opposite limiting read; this is NOT universal convergence to one pure reference.

## 3. Uniform stability on every original edge preparation

Do not rely only on a specially prepared lower-band test. For original edge e the previously derived real profiles f_n(E), fixed phases (-i)^n and mutually orthogonal wandering directions give a mixture with p_0>=29/36 and sum p_n=1. Each normalized scalar folded profile contributes a real limit A_n with |A_n|<=1/2 because L is a partial isometry and the folded two component norm is one. Dominated convergence justifies the weighted series A_e=sum p_n A_n. For n=0 put f_0(E)= (4-E^2)^(1/4)/sqrt(pi) on (0,2). Then

    pi A_0 = integral_0^1 [E^2/omega^2] ((4-E^2)(4-(E+1)^2))^(1/4) dE
             - integral_0^1 [E(1-E)/(2 omega^2)] (sqrt(4-E^2)-sqrt(4-(E+1)^2)) dE.

The second integral is nonnegative and at most (sqrt(3)-pi/3)/4 < 3/16, using E(1-E)/(2 omega^2)<=1/4 and the elementary semicircle integral. The first is bounded below by an explicit rational lower Riemann sum. The factor E^2/omega^2 is increasing, the fourth root is nonnegative decreasing. At the 32 right endpoints j/32 take lower bounds k_j/100:

    185,184,182,181,180,179,177,176,
    174,172,170,168,166,164,162,160,
    157,154,151,148,145,141,138,133,
    129,124,118,111,103,93,78,0.

Every lower bound is certified by comparing fourth powers as rational integers, and multiplying by the left endpoint factor ((j-1)/32)^2/(((j-1)/32)^2+(1-(j-1)/32)^2) and the width 1/32 gives total >59/100 (checked exactly in stabilize_check.py). Thus with pi<22/7:

    A_0 > (59/100-3/16)/(22/7) = 1127/8800.

Worst-case negative tail of ALL other wandering components yields

    A_e > (29/36)*(1127/8800) - 7/72 = 1883/316800 > 0.

This is a uniform positive lower bound independent of original edge and of any numerically fitted asymptotic value. In particular all original edges have a real nonzero asymptotic phase read of the SAME sign in this comparison. The lower-only prepared states in Section 2 instead have negative read; the two cases cannot be conflated. The stability statement is about the selected collective read, not a spatially localized deposit. By continuity small fixed perturbations of each original edge preserve the sign given a sufficient norm margin. The bound is intentionally conservative.

## 4. What has and has not been achieved

This is a positive, parameter-free-in-coefficients **comparison law on the actual previously constructed spectral carrier**, producing asymptotically stable regenerated gap energy/phase through a nonconstant internal splitting and continuum dephasing. It avoids a separately stipulated oscillator, clock, coupling constant or switch, but it does not demonstrate that the Ω responses select H_Lambda. The positive half-band choice, the conjugating V and the operator-weighted sum remain explicit model choices. It does not produce physical time, show native local readers implementing the noncompact collective read on an unbounded interval, or yield a unique exclusive click. The invariant-read/record and finite-time exact-latch obstructions remain. Since C_1 is an off-diagonal read relative to the old H, its nonzero limit in this modified comparison is not a statement that all quantum coherences decay. Fine global information remains under the new unitary group; the limiting coarse read and the reversible microscopic state have different status.

The earlier exact periodic native word reachability (§4 of COUPLED) gives finite witnesses only. Derivation of the actual noncommuting spectral-weighted coupling from dynamically competing native responses and a protected regional record still lies in CL-282. A convincing next test must track the energy and phase of those responses under the actual operations, not stipulate H_Lambda as the physical Hamiltonian.
