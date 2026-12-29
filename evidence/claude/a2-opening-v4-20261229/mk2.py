t=open('/home/claude/thread/main.tex').read()
def r(a,b):
    global t
    assert t.count(a)==1,(t.count(a),a[:60]); t=t.replace(a,b)
hook=r'''\textbf{Why yet another paper written with AI?} Because of a minus sign. We wanted to know where the imaginary unit comes from. Early on we found a candidate in a rooted tree with equal edges, a quarter-turn $J$ with $J^2=-I$. But $-J$ was just as good. So we let the edges grow unequally, and the growth picked a sign. It worked. Then someone asked about the growth rule, and we saw what we had done. We had chosen the rule because it broke the symmetry.

We threw the growth out and made all edges equal again. Now make two crossing cuts in the tree. Each cut is a projection over the real numbers, and each is symmetric on its own. Apply them in one order, then in the other, and subtract. The difference is skew. On a single plane it gives a quarter-turn, and swapping the cuts reverses its sign. No unequal edges are needed. The sign records the order of the cuts. And we can say where the complex structure sits. Neither cut has it alone. It sits between the two, on the one plane where their order matters. We had missed this because we had started from a finished tree. Built from words, the tree shows where its order comes from.

The two cuts hold a surprise of their own. Reflecting in one and then in the other gives a second rotation of the same plane. With the narrower cut above the wider one it never returns to its start, except for a single choice of widths and distance. Why that one?

Larger questions stand behind this one. Why should a description begin with a space, a clock or a first moment? We do not explain why there is a universe. We ask of each familiar structure what has to be given before it can appear, and where it ends.

'''
r('% 1 para\n\\textbf{Abstract.}',hook+'\\textbf{Abstract.}') if t.count('% 1 para\n\\textbf{Abstract.}')==1 else r('\\textbf{Abstract.}',hook+'\\textbf{Abstract.}')
r('The title of this paper is meant literally. Some structures are so familiar that asking where they come from sounds like a misunderstanding. The imaginary unit is one of them. Consider six obstacles to answering that question.','The title is meant literally, and it stands for more than one question. Some structures are so familiar that asking where they come from sounds like a misunderstanding. The imaginary unit is one of them. Six obstacles stand in the way of an answer.')
r('An earlier growth rule was chosen because it broke a symmetry, and so the asymmetry had been put in with the rule. It was dropped as well.','The growth rule was our own case. The asymmetry had been put in with the rule.')
r('Ten ordered triples of shell sizes generate four dimensions. All others generate six','For the admitted marked shells, ten ordered size triples generate a Lie algebra of dimension four. All others generate dimension six')
r('With all admitted children it fixes a later read only at','With all admitted children it fixes a later read for every input only at')
r('A register read and the energy of its cut','A designated packet read and the energy of its cut')
r('The register can read zero although its cut has gained energy','The read can vanish while the cut gains energy')
r('Two complementary doses, equal prices and empty counters','Nonnegative complementary doses with a fixed total per block, and two empty counters')
r('One mark per block after the first, if no cumulative dose at a positive block endpoint is a multiple of the price','With both prices equal to that total, one mark per block after the first, if no cumulative dose at a positive block endpoint is a multiple of it')
r('On a binary arm it gives a derivation of the whole response algebra. In the complex ternary comparison the phase action is not norm continuous','On the specified binary arm it gives a derivation of the algebraic response algebra. The specified ternary comparison fails pointwise norm continuity')
r('With positive initial storage energy, a strong limit exists exactly when the depth grows more slowly than the square of the width','With positive initial storage energy, the two-sided compressed terminal response converges strongly exactly when the depth grows more slowly than the square of the width. The formal proof of necessity is a draft')
r('p{.155\\linewidth} >{\\raggedright\\arraybackslash}p{.275\\linewidth}','p{.135\\linewidth} >{\\raggedright\\arraybackslash}p{.23\\linewidth}')
i=t.index('\\section*{Why ask?}'); k=t.rfind('\\clearpage',0,i); assert i-k<40; t=t[:k]+t[i:]
open('/home/claude/thread/main2.tex','w').write(t)
open('/home/claude/thread/OPENING.tex','w').write(hook)
a=t.index('The table near the beginning named'); b=t.index('\\end{tabularx}',a)
open('/home/claude/thread/THREAD_SECTION_v2.tex','w').write(t[a:b]+'\\end{tabularx}\\par\\endgroup\n')
