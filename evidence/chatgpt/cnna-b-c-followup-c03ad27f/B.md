# Paper B · When is the first majority protected?

**Proposed example for [§12.2](https://github.com/antaris82/CNNA-Research/blob/c03ad27f405e3d1fa040ed792f7ffae2c38b4a7f/evidence/chatgpt/cnna-papers-b-c-d78726ea/CNNA_Paper_B_EN.tex#L431-L444).** Dot pointed out the negative gap at the binary cubic window. The argument below determines the first protected prefix and all later prefixes. It is an analytic consequence of the linked identities. The endpoint claim has no new Lean certificate in this submission.

## A decision after two readings

Use the [quiet preparation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L151-L154) with $U=(1,0)$ and blank inlet and storage. Write $L_n,R_n$ for the cumulative left and right readings after $n$ terms, counted from $j=0$. Let $r$ be the fraction of the reserve surviving each step. Protection on the right means $R_n>L_n+r^n$. This is equivalent to winning strictly for **every** nonnegative allocation of the remaining reserve, since the most adverse allocation gives it all to the left.

**Proposition.** At $q=2$ with the sibling phase, the first protected prefix has length two. The right side wins for every allocation at each length $n\ge 2$, including the cubic length eight.

**Proof.** With $a=1/q$, $c=a\sqrt{1-2a}$ and $m(t)=(\sqrt{1-t^2},t)$, identify a pair with a complex coordinate. At $q=2$ the second mode equals $1$. Thus

$$
z=\bigl(m(a)m(c)^{-1}\bigr)^4
  =\left(\frac{\sqrt3+i}{2}\right)^4
  =\frac{-1+i\sqrt3}{2},
\qquad z^2=\frac{-1-i\sqrt3}{2}.
$$

The survival fraction is $r=2^{-6}$. The finite register identities with initial turn $U$ give

$$
L_n+R_n+r^n=1,\qquad
D_n:=L_n-R_n=(1-r)\sum_{j=0}^{n-1}r^j\operatorname{Im}(z^{2j}).
$$

The phase entering the moment is squared. In particular $D_0=D_1=0$. At the next prefix,

$$
R_2-L_2=(1-r)r\frac{\sqrt3}{2}
        =r^2\frac{63\sqrt3}{2}>r^2 .
$$

This proves protection for the first time and gives $R_2>1/2$. Subsequent right readings are nondecreasing. Hence $R_n\ge R_2>1/2$ and $R_n>L_n+r^n$ for every $n\ge2$. $\square$

As a check, $(z^2)^3=1$ gives the exact cubic score

$$
D_8=-\frac{\sqrt3}{2}(1-r)(r-r^2+r^4-r^5+r^7).
$$

## Which limit is being taken?

Here $q$ is fixed. In the [terminal gap theorem](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L108-L114), $q=b+2$ grows. For every $k$, the window length must eventually be at least $2^kq^2$. The limiting left-minus-right score is then $2/5$. The [cubic theorem](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L116-L121) gives a left victory for every reserve split once $b$ is sufficiently large. The binary result rules out extending that conclusion to all arities. With the unit turn in place of the sibling phase, [the scores stay tied](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L145-L152). These are statements about cumulative scores in the specified preparation. They supply no selector for individual detection events in Paper E.

## Source trail

| Step | Native source at the manuscript revision |
|---|---|
| Parameter $q=b+2$ and inverse | [arity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_II/RESEARCH_R248_GENERAL_ARITY/R248_ProfileTruncation.lean#L9-L9) · [cast](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean#L13-L13) · [reciprocal](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/C109Clock.lean#L440-L440) |
| Turns and orientation | [product and inverse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G637HaarRotationCoordinates.lean#L18-L23) · [sibling phase](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeSiblingBeat.lean#L18-L23) |
| Readings and reserve | [sampling](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L251-L255) · [read model](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L12-L27) · [budget](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L38-L44) · [real protection](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288TerminalTail.lean#L8-L15) |
| Binary survival | [amplitude and survival](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L348-L375) |
| Signed moment | [masses](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L193-L194) · [power sum](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L213-L218) · [register identity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L235-L249) |
| Persistence | [monotonicity of both partial sums](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeEventWindow.lean#L73-L87) |
| Growing arity | [long windows](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean#L18-L25) · [cubic scale](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean#L305-L307) · [limiting pair](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L530-L530) |

[Exact arithmetic check](checks.mjs) · [Review scope](README.md)
