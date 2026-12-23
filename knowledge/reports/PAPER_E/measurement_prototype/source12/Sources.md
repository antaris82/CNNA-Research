# What would make a source mark a herald?

[Manuscript](../CNNA_Two_Channel_Measurement_Prototype.pdf) · [Proof map](README.md) · [Clock checks](check_clocks.py) · [Raw control checks](check_pilot.py)

All page and equation locators refer to the linked primary preprints, consulted on 23 December 2026. The optical comparisons and proposed tests are interpretations, separate from the Lean proofs.

## The preparation in the reference experiment

T. Guerreiro et al., [Single-photon space-like antibunching](https://arxiv.org/pdf/1204.1712), Fig. 2 and experimental description on p. 2, Figs. 5 and 7, Table I. A continuous-wave 532 nm pump illuminates periodically poled lithium niobate. The 810 nm arm provides the herald, and the 1550 nm arm reaches a fibre splitter. The setup does not report changing the preparation direction per herald. A timing bin and an acceptance window are different from a source step.

The triple runs use 17,145,000 and 18,345,000 heralds in 1,800 s. The corresponding reciprocal observed rates are 104.987 and 98.119 microseconds. A continuously operating source with one accepted herald per positive pilot control at 1 ns per step would have at least approximately 200 million such heralds per second. Table I therefore rejects that direct identification. The upper fraction $5N_H/(1.8\cdot10^{12})$ uses the longest allowed gap and the central counts. It is an order-of-magnitude diagnostic under an assumed continuous duty cycle. It is not a measured herald efficiency. Conditioning on detector availability, additional dead time or changing which event drives the source changes the model. The ordered B-to-A test still requires raw trial order.

## Conditional preparation

V. D’Auria, O. Morin, C. Fabre and J. Laurat, [Effect of the heralding detector properties on the conditional generation of single-photon states](https://arxiv.org/pdf/1206.0824), Eqs. (10)–(14). Their general conditional state uses a partial trace with the effect of the herald detector. In the ideal two-mode example with a number-diagonal herald effect $H$ it becomes

$$
 \rho_{S|H} = \frac{\sum_{m\ge0}|\lambda|^{2m}r_{m,H}|m\rangle\langle m|}
 {\sum_{m\ge0}|\lambda|^{2m}r_{m,H}},\qquad
 p_H=(1-|\lambda|^2)\sum_{m\ge0}|\lambda|^{2m}r_{m,H}.
$$

The denominator must be positive. For example $r_{m,H}=1-(1-\eta)^m$ for an idealized on/off response without dark counts. Then a herald still admits multiple pairs at nonzero gain. The consequences for a sequence require further assumptions. Repeating the same independent pair preparation and the same memoryless operation gives the same conditional state at each accepted index. A rotation per accepted index requires memory or modulation. H15 supplies deterministic memory and a proposed interaction. It does not derive this optical state, the pair law or the detector effect.

## Three operations with direct experimental precedents

- D. Bonneau et al., [Fast path and polarisation manipulation of telecom wavelength single photons in lithium niobate waveguide devices](https://arxiv.org/pdf/1107.3476), Fig. 1(b), pp. 1–2 and Fig. 2. A detected photon triggers a voltage pulse at a Mach–Zehnder interferometer. Their single-photon output direction is $(\sin(\chi/2),-\cos(\chi/2))$. They demonstrate identity and swap. Our suggested sequence is a new setting protocol. With $\theta_k=-\pi/4+k(\pi-\varphi)$, use $\chi_k=\pi-2\theta_k$ modulo $4\pi$ for the signed amplitudes. Modulo $2\pi$ suffices for rays or weights. This implemented direction would test the receiver separately. It would not test the endogenous origin of the pilot.
- G. Brida et al., [An extremely low-noise heralded single-photon source](https://arxiv.org/pdf/1301.2090), Fig. 1 and pp. 3–5. The herald controls a switch. The circuit accepts only when both output detectors have recovered. They use 50 microseconds of dead time for those two detectors. This is a separate experiment. It shows why raw triggers, accepted triggers and excitations reaching the measurement should be logged individually.
- F. Kaneda et al., [A Time-Multiplexed Heralded Single-Photon Source](https://arxiv.org/pdf/1507.06052), Fig. 1 and pp. 1–2. A switched optical cavity with cycle time matched to the time bins allows selected photons to be released in a target time slot. Storage loss, switching and selection affect the sample. This is a physical counterpart to a retiming operation, not a demonstration of the lossless transfer assumed by our calculation.

## Tests that separate the hypotheses

1. Measure the actual input direction, independently of A and B. Use fixed, externally stepped and freely running preparation controls, keeping the optical analysis fixed. Record raw and accepted triggers together with reset and readiness flags. For a history-dependent preparation store the index that really advanced it.
2. Before fitting the receiver, test the pilot on its own. At a calibrated rate and with adequate gain it predicts full marks at slots 4, 8, 13, 17, 21, 26, 30 and so on from the specified initial phase. A pilot interval of 100 or 752 events spans 434 or 435, or 3,268 or 3,269 raw steps, respectively. These spans follow analytically from the irrational rotation and the [angle enclosure](../cert11/README.md). Their [finite verification](../evidence/review12/pilot.log) does not constitute a Lean proof of these four particular integers.
3. Independently check H4 conversion and tag delays on the prepared H12 transport. A one-to-one order map is weaker than a common clock. A passive delay cannot in general reconcile two irregular schedules. Do not equate $1\,\mathrm{ns}$ with both periods by fitting the delayed ratios.
4. Only then perform the [ranked comparisons](../noise11/README.md), retaining empty and double outcomes. Compare the recorded conditional weights and their independent-trial baseline to the same sequence of settings. A failure at one stage constrains that stage and the joint assignment, not every possible source coupling.
