t=open('/home/claude/r7/A2R8.tex').read()
def r(a,b):
    global t
    assert t.count(a)==1,(t.count(a),a[:70]); t=t.replace(a,b)
r('On a rooted tree with equal edges we found a quarter-turn $J$ with $J^2=-I$. But $-J$ worked too. Unequal edge growth picked a sign. Then someone asked about that rule. We had put the asymmetry in ourselves.',
  'In an early version, on a rooted tree with equal edges, we found a quarter-turn $J$ with $J^2=-I$. But $-J$ worked too. So we made up a rule that let the edges grow unequally, and it picked a sign. Then someone asked about that rule. We had put the asymmetry in ourselves. That is what the exclamation mark in the title is for.')
closing=r'''So why?! Because these questions can be worked on. We started from finite words and a few choices, each of them named. What follows from them is proved or marked as open. It needs no interpretation. The reductions kept giving. Two real projections held a quarter-turn. The depth factor in their angle returned in a trace. An observation time came with the square of a width. Some of our own hopes failed on the way, and a proof told us so.

Whether nature uses any of this we do not know. We do know how to ask the next question so that a proof or a counterexample can answer it. Here are a few. We hope you take one up.

\begin{readerbox}{Where to go next}
\textbf{A proof or a counterexample would settle these.}
Can the lower bound on positive excesses in \seriesref{E.2}{Paper E.2}, Appendix IV.3, be proved in native Lean?
Can a receiver with memory do what \seriesref{E.2}{Paper E.2}, §8, rules out for one fixed wiring?
Can the relative phase of \seriesref{F.1}{Paper F.1}, §8.2, be calibrated to an additive elapsed reading through arbitrary contacts?

\textbf{These need a new idea first.}
Which microscopic law produces the contact of \seriesref{E.2}{Paper E.2}? What ties a step to a physical clock? What makes a stored energy a single event?
\end{readerbox}
'''
r('We have not answered why these structures exist. For each entry of the two tables we have said what it is built from and where it ends. The quarter-turn behind the imaginary unit we have computed.',
  'For each entry of the two tables we have said what it is built from and where it ends. The quarter-turn behind the imaginary unit we have computed.')
a='The original tree is available throughout.'
i=t.index(a); e=t.index('\n',i)
t=t[:e]+'\n\n'+closing+t[e:]
open('main.tex','w').write(t); open('CLOSING.tex','w').write(closing)
