# Visiting every Ω node again

[RevisitDraft.lean](RevisitDraft.lean) · namespace `LocalStar.Rootless.Revisit`

## A discrete schedule

Choose a priority node $r$. At step $t$ the anchor index is exactly $t$, so the selected arity is $t+2$. At steps $2n$ visit $r$. At steps $2n+1$ take the source of the oriented edge

$$
e_n=\operatorname{r26EdgeDecode}\big(\operatorname{pairDec}(n)_1\big).
$$

The native decoder in G744 reads a position in a finite edge exhaustion, with a default when out of range. Repetition and default hits are allowed. The extra diagonal enumeration comes from `LocalStar.Scalar.pairDec`. For an edge $e$ and any threshold $k$, the pair consisting of `r26EdgeIndex e` and $k$ occurs at some $n\ge k$, since the second coordinate never exceeds the index. This proves `scan_late`. The definition of the schedule uses neither a choice function nor a real time parameter.

`edge_hits` proves that every actual edge $(v,c)$ is seen arbitrarily late at its own source $v$ with $c<t+2$. Thus `hits` revisits every node at unbounded arities. `avoids` also leaves every node arbitrarily late. An identical anchor is never repeated because its width index increases strictly.

## What cofinality guarantees

By `finite_upper`, arbitrarily late single views dominate **all** anchors from any prescribed finite list. But `late_crossing` proves an equally late pattern of containment, lack of containment and containment again for any one anchor. A view rooted at a child cannot reach its parent by a descending word. Consequently there is no monotone tail.

The native `p3dotOut` has the opposite combination. Its root $-n$ on the spine occurs at most once, while every fixed anchor lies below all sufficiently late outward views. See `outward_once` and `outward_and_recurrent`. An eventual bound for a directed family cannot simply be applied to every late term of the repeated schedule.

## Exact difference in visit counts

Take $r$ to be the spine origin and $w$ its zero-labelled child. Write $V_r(v,T)$ for the number of visits rooted at $v$ in steps $0$ through $T-1$ with priority $r$. The schedules share every odd visit and the entire arity sequence. By `native_rate_gap`, for every path count $n$,

$$
V_r(r,2n)=V_w(r,2n)+n,\qquad V_w(w,2n)=V_r(w,2n)+n.
$$

For positive $n$ the difference in empirical fractions is exactly one half. No individual limiting frequency is assumed. The common decoder may itself be biased. Both priority choices are expressible with native words. The priority rule and the alternation are explicit choices. Neither fairness nor growth of arity determines the visit counts. These schedules order observations, with no requirement that consecutive roots be neighbours. The proof does not derive a dynamical law or a physical clock.

Direct imports are `Rootless_Global.G744HaarCompletionRangePrinciples` and `Phase3_0130.ArityCofinality`. The draft compiled with Lean 4.35.0 using one thread and passed targeted replay with `leanchecker -v RevisitDraft`.
