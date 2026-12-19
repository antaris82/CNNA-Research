# CL-205 · Lorentz generators and the clock on the energy carrier

Isolated native Lean drafts against `b958a992e8235a604a8268c74121b111e19ee896`, pending independent review. The common space is the named real energy completion $H_p$. Its positive pairing and the signed form on an embedded four-frame have distinct roles.

## The marked generators

Use the [G659 signed action](https://github.com/antaris82/CNNA-Research/blob/b958a992e8235a604a8268c74121b111e19ee896/Interfaces/LocalGlobalBridge/Rootless_Global/G659HaarTwistedLieBridge.lean#L66) with signature $(+---)$, frame embedding $E$ and coordinate map $C$. [G666](https://github.com/antaris82/CNNA-Research/blob/b958a992e8235a604a8268c74121b111e19ee896/Interfaces/LocalGlobalBridge/Rootless_Global/G666HaarMarkedLorentzLieClassification.lean#L112) supplies two actual marked-shell operators whose bivectors generate the Lie algebra. In [HLorentzClockDraft.lean](HLorentzClockDraft.lean), `h_lie_marked_realization` retains both operator equalities. The example `h_lie_marked_example` uses successive mark lists $[0],[0,1],[0]$ and both selected labels zero, for every pin and base vertex.

* A signed generator is skew for the positive energy pairing exactly when its three boost coefficients vanish. Equivalently it kills $Ee_1$. The first marked generator fails this test (`h_lie_energy_skew_iff`, `h_lie_time_fixed_iff`, `h_lie_marked_boost`).
* For any generating pair, the common kernel is exactly $\ker C$ (`h_lie_joint_kernel`). In particular no nonzero vector in the frame is annihilated by both.
* A real-linear endomorphism $T$ of $H_p$ commutes with both exactly when $TE=kE$ and $CT=kC$ for a common scalar $k$ (`h_lie_commutant_iff`). No invariance of the frame is assumed. Commutation propagates through [Lie generation](https://github.com/antaris82/CNNA-Research/blob/b958a992e8235a604a8268c74121b111e19ee896/Interfaces/LocalGlobalBridge/Rootless_Global/G660HaarSignedLieGeneration.lean#L29). The product of the squared 12 and 13 boosts isolates the first axis. Boosts from that axis recover all spatial coordinates.
* For skew $T$ this forces $k=0$. For a [G716 history](https://github.com/antaris82/CNNA-Research/blob/b958a992e8235a604a8268c74121b111e19ee896/Interfaces/LocalGlobalBridge/Rootless_Global/G716HaarResponseHistories.lean#L38) it forces $k^2=1$. Two applications then fix every embedded vector. The orthogonal complement remains unrestricted by this scalar conclusion.

## A direct clock test

[HArmBoostDraft.lean](HArmBoostDraft.lean) connects the same carrier to Paper G's [stabilized binary clock](https://github.com/antaris82/CNNA-Research/blob/b958a992e8235a604a8268c74121b111e19ee896/knowledge/reports/PAPER_G/dynamics/binary/GGlobalClockDraft.lean#L123).

**Conditional result.** If arbitrarily late finite clock cuts commute with both generators, then $C\,\mathrm{Rep}(\mathrm{globalClock}(a))E=0$ for every response $a$ (`h_lie_clock_compression`). For each $a$, choose a commuting cut after its stabilization threshold. The two compressed terms in the commutator then have identical scalar factors.

**Explicit test.** The first four O6 arm modes provide a second frame. On all of $H_p$, the actual response $K=E_{01}+E_{10}$ realizes the signed first boost on this frame. For the binary arm, $\mathrm{Rep}(\mathrm{globalClock}(K))X_0=X_1$. Every cut including modes zero and one fails to commute with that boost (`h_arm_boost_action`, `h_arm_boost_clock`, `h_arm_cut_boost_obstruction`).

No identification between this arm frame and a particular G666 marked frame has been proved. A clock commuting with all Lorentz generators is a stronger demand than covariance of time translations as part of a four-vector. These tests establish neither a spacetime interpretation nor a spin representation, group integration, physical time scale or obstruction to relativistic covariance in general.

## Replay

With native dependencies and Paper G's `GGlobalClockDraft` built, place both files in the same temporary directory and run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -o HLorentzClockDraft.olean HLorentzClockDraft.lean
lean -j1 -o HArmBoostDraft.olean HArmBoostDraft.lean
```

Lean 4.35.0 rebuilt G664 through G666 from the pin. Other dependencies were reused. Both drafts compiled without warnings. All 24 public declaration reports used only `propext` and `Quot.sound`. The [joint replay](../joint/README.md) includes generated and private constants.
