# Which finite order choices make a difference?

[ScheduleSwapDraft.lean](ScheduleSwapDraft.lean) · [GridCommuteDraft.lean](GridCommuteDraft.lean) · [native word action](../reactivation/WORD.md)

Use chronological precedence $R(a,b)$ for “$a$ must run before $b$”. A list follows the native convention of [WordBound.run](../reactivation/WordBoundDraft.lean). Its head acts **last**. The predicate `Valid` excludes duplicate event identifiers and forbids $R(a,b)$ when $a$ stands to the left of $b$. The relation can include its diagonal. The predicate `Same` tests equality of finite supports by membership. No decidable equality of event labels is required.

## Exact criterion

For arbitrary maps $A_a:X\to X$, the following are equivalent by `ScheduleSwap.exact_test`.

* Every two valid lists with the same support give the same output on every input, for all finite supports.
* $A_a A_b=A_b A_a$ on each distinct incomparable pair.

For necessity take the two valid orders of that pair. For sufficiency, take the last event of the first execution. In the second execution everything after it must be incomparable with it. Move it past those events, remove it from both lists, and recurse. This is the constructive proof in `extract_last` and `extensions`. Necessity uses all two-element supports. Equality on one particular completed experiment alone would be a weaker requirement.

## Actual Ω actions

An event $(u,n)$ acts by the actual turn at $u$ with arities $n+2,n+3$. Here the addition describes the arity indices of the native code. Put

$$
(u,n)\preceq(v,r) \quad\Longleftrightarrow\quad
v\in\operatorname{Cone}(u)\quad\text{and}\quad n\le r.
$$

The cone includes its vertex. The event action uses the same fixed comparison pin throughout. For $r<n$ and incomparable events, $u$ cannot lie below $v$. Thus `GridCommute.commute` applies. For $n<r$ reverse the roles. At equal widths neither vertex lies in the other's cone, giving `GridCommute.disjoint`. Hence `grid_compatibility` and `grid_equal` prove equality of the full output state under all valid linear extensions of a given finite support. Any order with additional precedence constraints inherits this conclusion whenever it still respects the product order.

## Exact regional stability under changes of support

At a fixed node $a$ let a relevant event be any $(u,n)$ with $a\in\operatorname{Cone}(u)$. Then `local_read` proves that two valid words agreeing on the set of relevant events have exactly the same signed output on **every** edge leaving $a$, for any common input. The output away from this row may differ.

Indeed, the relevant events form a lower ideal by cone transitivity. The lemmas `subword` and `join_valid` allow all of them to run first. Each remaining turn fixes every probe unit on the row by [OtherRoot.outside_fixed](../reactivation/OtherRootDraft.lean) and preserves the pairing. Thus it preserves the signed read on arbitrary states. The proof uses the native cone decision and the actual rebased operators.

Consequently any sequence of such supports that eventually agrees on the ancestor events of $a$ stabilizes that entire row. Merely adding deeper sites cannot change it. Enlarging the arity or adding higher ancestors can change the relevant support. The result requires the stated order, distinct events and fixed initial data. It supplies neither a compulsory event inventory nor a time parametrization.
