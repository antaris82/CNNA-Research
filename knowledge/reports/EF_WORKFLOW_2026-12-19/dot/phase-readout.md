# Paper E ↔ F: native drafts for phase balance and read schedules

Base: CNNA-Research 32f661b10b09285307b82e534d4237c694f96b2b, Lean 4.35.0.
These are review drafts for PR #62, not registered changes or sealed candidates. No change to main, the catalogue, or the Lake configuration.

## PhaseFluxDraft.lean: finite imbalance on the actual E feeder

Paper E contributes CL-109's actual adjacent rotation and the two native protected register energies, not an arbitrary external phase oscillator. For a state (x,y) and unit step (c,s), let X=x²−y², Y=2xy and T=cX+sY. The old left/right register energies have difference Y by the native square split. After one step T'=T−2sY, and T has an orthogonal companion satisfying T²+K²=1 on a unit input. The prefix theorem telescopes the actual native phase, without division or an externally supplied stopping law:
  
    2s Σ (E_L−E_R) = T_initial−T_final.
  
Since the two weights sum to one on a normalized input, this is also 4s Σ(E_L−1/2). For any finite window the same bound follows by subtracting prefixes: when s≠0 the left weight sum differs from half the window length by at most 1/(2|s|). The latter inequality and the window subtraction are analytical consequences, not separate native declarations in this draft.

The weighted companion is also native. For a supplied sampling mass m_j it gives the exact summation-by-parts identity

    2s Σ m_j (E_L−E_R)_j = m_0 T_0 − m_N T_N + Σ (m_{j+1}−m_j)T_{j+1}.

Thus changing the sampling weight adds a phase-correlated interior term, not just a normalization or a boundary correction. The proof places no positivity or normalization requirement on m; an interpretation as probability would require both, and a derivation of the mass from the joint detector dynamics. This complements PR #62's chosen geometric weight without deriving that choice.

Paper F may use this identity to distinguish an actual sampling law from an all-tick average, or to bound discrepancy in an already conditional complementary counter. It does not convert register energy into physical event counts. The theorem c109_axis_fed_records_both_lit is the finite-time negative control already on main.

## ReadScheduleDraft.lean: a sign-changing native energy contrast

Paper E contributes the actual CL-104 adjacent chart, two-tick rotation V with coefficients (a,β), and actual base projection C. On the same chart input (x,y), compare C V² C (final read only) with (C V C)² (intermediate projection plus final read). Both use the same number of Response ticks. The Haar energy is obtained from the existing pair/self theorem and chart pairing; the signed difference is
    
    E(final only) − E(repeated) = β²(β²−2a²)x² = β²(1−3a²)x².

For x=1 the difference is positive for P=2 and P=3 and negative for every P≥4. Analytical sign proof: CL-104 gives a=1−8λ(1−λ), λ=(P−1)/P³. At P=2 and 3, a=1/8 and 329/729, respectively, both with 3a²<1. For P≥4, 3P³−64(P−1)=(P−4)(3P²+12P−16)≥0, so λ≤3/64; monotonicity of λ(1−λ) on [0,1/2] gives a≥329/512, hence 3a²>1. CL-104 already proves β²>0. The sign across all arities is an analytical consequence here; the native theorem gives the exact factor on the actual cut.
  
This is **not** a detector that writes an autonomous event, nor a signal traveling between independent detectors. It is an exact intervention/sampling counterexample: even on one pinned Response system, an intermediate projection need not lower the read energy. The intermediate projection is distinct from passively changing a timestamp. An energy-removal argument for Paper F needs a condition on which component is actually lost, not just its nonnegative energy. No distribution or event exclusivity is assumed or proved.

## Reproduction and layering

From a clean checkout at the pinned base, run bash /path/to/check.sh with the pinned Lean/Lake binaries on PATH. Only the two draft files are native modules; Audit.lean.txt is an external, unregistered evidence generator. exact_controls.py reproduces finite quadratic-field and rational checks. build.log and axioms_all.tsv, when included, record the actual replay.

## Primary sources and physical scope

- Frabboni et al., *The Young-Feynman two-slits experiment with single electrons* (2012), https://doi.org/10.1016/j.ultramic.2012.03.017: an actual slit experiment records both spatial pattern buildup and an arrival-time distribution.
- Auad et al., *Time calibration studies for the Timepix3 hybrid pixel detector in electron microscopy*, https://arxiv.org/abs/2308.14503: the operational pixel timestamp is a pulse threshold crossing, with charge transport and electronics affecting timing. The paper does not identify a CNNA step with physical time.
- Guerreiro et al., *Single-photon space-like antibunching* (2012), https://arxiv.org/abs/1204.1712, Table I: strongly suppressed coincidences in separate detectors even across spacelike separation. This is not established by a causal after-click shutdown. The present draft compares two protocols on one native chart; it does not model that spatial experiment.

## Remaining obligations and proposed placement

Use the phase identity in Paper F alongside explicit sampling assumptions; link rather than duplicate CL-109 in Paper E. Use the energy-sign countercontrol immediately after the conditional sequential-read budget, explicitly marking the two protocols and the different notion of an autonomous stable detector record. Open issue for the E/F bridge: derive sampling mass and the joint no-record/left/right/both outcomes from one common, outcome-open coupling; neither draft assigns a task ID for that issue or presumes its solution.

## Executed evidence

PASS on the pinned base and Lean 4.35.0 (eb6cafb): targeted Lake replay, direct compilation of each native draft to an olean, and joint import in the external audit. Both native draft modules build warning-free; their 73 environment constants (including generated/private auxiliaries) have no axioms outside propext and Quot.sound. All 5,934 finite quadratic-field fixtures and 46 exact schedule controls passed. The audit and source scan do not certify a physical detector or an independent review.
