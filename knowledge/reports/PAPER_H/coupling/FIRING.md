# Does the next action really change sides?

[FiringDraft.lean](FiringDraft.lean) · [Two tests on actual Ω preparations](MUTUAL.md)

Use the two *request* bits $A=a\oplus c,\ B=b\oplus d$. They absorb both possible polarities of each responsive test. Take one enabled three-turn block and immediately reevaluate before choosing again. Tests which decline an action do not count as executed blocks. This is a separate schedule from a simultaneous round.

| Requests | Legal action and successor |
|---|---|
| 00 | None |
| 10 | Upper to 11 |
| 01 | Lower to 11 |
| 11 | Upper to 10 or lower to 01 |

The table is the native `upper`, `lower`, `ready`, `forced` and `silent` calculation. Every action preserves its own request and flips the other. From 11 the next two executed blocks **must be identical**, and the full preparation returns to its starting value (`two_actions`). With any deterministic choice function of the full current preparation alone, the original choice therefore recurs (`no_change`). This includes any fixed priority based on the parent coming first in a construction. Such a priority does not produce continuing exchange. A one-sided start reaches 11 after one action.

Conversely the legal four-action path from 11 executes upper, upper, lower, lower and returns. Its reverse ordering works too (`four_actions`). From 11 one can freely concatenate the two identical-action pairs. In a deterministic finite controller visiting both sites indefinitely, at least two distinguishable control states are required at 11. One bit suffices, by alternating the choice at successive visits. The bit is additional information unless the larger construction supplies it. Resolving both requests together at 11 would reach 00 immediately.

## Which count shows a three-cycle?

Starting at 10 with upper-first sequential checks, one sweep applies the upper and lower blocks, reaching 01. The next sweep applies just the lower, reaching 11. The third applies just the upper, returning to 10. Consequently three sweeps correspond to **six decisions, four issued blocks and twelve individual turns**. The first and fourth blocks are adjacent across repeated sweeps. The scheduler retains which test is due. The preparation alone does not retain it. These are counts of operations. No relation between their physical durations has been supplied.

There is also a simple first-passage consequence under a mixed rule allowing either joint or single execution at 11. An active initial state reaches rest exactly if joint execution is eventually chosen there. Arbitrarily many double returns before this event are compatible with the same local tests. Neither a waiting-time distribution nor even an inevitable stop follows.
