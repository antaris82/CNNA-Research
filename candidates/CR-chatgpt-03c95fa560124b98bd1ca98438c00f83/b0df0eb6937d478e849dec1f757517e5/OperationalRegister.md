# An energy-conserving preparation register in the native carrier

This module pair continues the source-preparation study CR-chatgpt-03c95fa560124b98bd1ca98438c00f83. The two sources are [OperationalRegister.lean](OperationalRegister.lean) and [NativeRegister.lean](NativeRegister.lean). They import the included [Preparation.lean](Preparation.lean) transitively and use the registered MemoryLaw, PairedRadiation, BlindPrefix, MovingFrame and bank geometry.

## Interaction and control

Fix a center p, ports c, arity label b and either weak branch. Use the existing drive F with normalizer t satisfying (1+r)t = 1 for r = cl104A(b)². Write L(x,n,i) for the two outgoing amplitudes observed after n steps at age i. The time k below counts steps **after** the first interaction, so physical step index in the model is k+1.

The interaction exchanges the complete age-zero outgoing amplitude pair and an auxiliary pair u. Its source operation subtracts the old outgoing projection and writes u to the same mode. No source identity, future input, measured phase choice or ray label enters this operation. OperationalRegister.exchange_twice and exchange_pair prove that the local action is an involution preserving the joint bilinear pairing. These two statements require no normalizer. The exchange moves the amplitudes. An initially blank register leaves the output slot empty.

OperationalRegister.tick is an autonomous update on a clock and the paired system. A countdown and an elapsed age form the two sides of the clock. Starting at the final countdown position, one drive step precedes the only exchange. Subsequent steps run the original drive. The two-sided clock allows the update to have a two-sided inverse. Theorems reversible_clock, common_clock_pair and trajectory prove these claims, with pairing preservation for equal clock positions. The clock is an extra control variable with no assigned energy.

## Storage inside Ω

NativeRegister uses two specific buffer modes already present on arm c.k at indices 2 and 3. The bank and spare occupy indices 0 and 1. The proof of fixed_single generalizes the spectator calculation in the registered MemoryGeometry module. The two higher modes are orthonormal, orthogonal to the bank and both outgoing ports, and individually fixed by every drive step. Their amplitudes are read at these same two positions for every k. No search along a moving output tape is required.

The map unpack splits the Ω vector into its component orthogonal to both memory modes and their two amplitudes. The inverse pack restores the ambient vector. Conjugating exchange with these maps produces a native swap on the single Ω carrier. Theorems involution and conserved apply to **every** ambient vector, even with nonzero initial memory. Theorem realization identifies the state obtained from a blank register by this local swap and k subsequent native steps with the packed controlled trajectory. The prescribed interaction is executed once, immediately after the first native step.

For every initially blank state x, write y(k) = Fᵏ(swap(F x)). The core conclusions are

- saved(y(k)) = L(x,1,0) for all k.
- The fresh and older outputs at y(k) equal L(x,k+1,i) for all i different from k. At i=k precisely the captured packet is absent. In particular every fresh output from step 2 onward is unchanged.
- Both bank coordinates agree with the unmodified trajectory at every step from the interaction onward. The total energy of y(k) is the initial energy of x.

These are memory, unaltered, same_bank and energy. Equality of the complete Ω vectors with the unmodified trajectory is neither asserted nor expected.

## Identification, remaining energy and countercheck

Initial MovingFrame membership implies blank memory by clear_of_member. On this class the stored pair equals the specified shape of ray d if and only if the initial source was exactly ray d, by admitted. For either ray, split_energy proves that the energy outside the two memory modes is r² > 0 and the register carries 1−r². This residual includes the later radiation and can move away from the bank. Every later fresh pulse is unchanged and nonzero by usable_read.

The external paired model has a sharp obstruction. OperationalRegister.false_positive constructs for every prescribed delay a unit jointly generated input outside the initial frame that stores the target shape forever while a later fresh output differs. Thus a perfect record does not justify the preparation class. This obstruction is stated for a separately blank auxiliary register. We do not infer that its witness has blank designated internal modes.

The derived protection is relative to the subsequent native drive. The exchange is reversible. No irreversibility, robustness against arbitrary interventions, intrinsic clock initialization, automatic selection of this coupling by the original Ω law, phase-insensitive recognition rule or individual particle count follows. The internal memory modes are native, while the reason to actuate this specific swap exactly once remains a modeling choice.

## Checks

Lean 4.35.0 compiled both modules with warnings as errors using the existing native cache and the preceding Preparation build. Leanchecker replay succeeded for both. All 20 public theorems of OperationalRegister and all 31 of NativeRegister returned exactly propext and Quot.sound in the dependency queries. Author-side checks and independent review remain separate.
