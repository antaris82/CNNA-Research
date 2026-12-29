t=open('/home/claude/foil/test.tex').read()
S=lambda p:r'\seriesref{%s}{%s}'%(p,p)
rows=[
('Geometry','A labelled response on unit edges','Without the labels, two different tripods can have the same spectrum',S('D.1')),
('Symmetry','Two turns on a marked frame of three shells','Ten ordered triples of shell sizes generate four dimensions. All others generate six',S('C.1')),
('Law of motion','The present read of one region','With all admitted children it fixes a later read only at widths \\((2,3)\\) and \\((3,9)\\), and only at strides divisible by three',S('D.2')+', '+S('H.1')),
('Exterior','A register read and the energy of its cut','The register can read zero although its cut has gained energy',S('D.3')),
('Direction of change','The contrast of two recorded energies','It fixes neither the size of a step nor a later record',S('D.4')),
('Count','Two complementary doses, equal prices and empty counters','One mark per block after the first, if no cumulative dose at a positive block endpoint is a multiple of the price',S('E.2')),
('Order of events','The state after all writes','Two orders can end in the same state. A kept history can tell them apart',S('F.1')),
('Clock','A count along one selected arm','On a binary arm it gives a derivation of the whole response algebra. In the complex ternary comparison the phase action is not norm continuous',S('G.1')),
('Limit of a read','One fixed state, with depth and width growing','With positive initial storage energy, a strong limit exists exactly when the depth grows more slowly than the square of the width',S('H.1')),
]
tab=r'''The table near the beginning named what familiar structures start from and where they end. The later papers continue it.

\medskip\begingroup\small\renewcommand{\arraystretch}{1.12}
\noindent\begin{tabularx}{\linewidth}{@{}>{\raggedright\arraybackslash}p{.155\linewidth} >{\raggedright\arraybackslash}p{.275\linewidth} >{\raggedright\arraybackslash}X l@{}}
\toprule
\textbf{Familiar} & \textbf{What we start from} & \textbf{What it costs, or where it ends} & \textbf{Paper}\\ \midrule
'''+'\n'.join(' & '.join(r)+r'\\' for r in rows)+r'''
\bottomrule
\end{tabularx}\par\endgroup\medskip

'''
a='The paper opened by asking what must be given'
assert t.count(a)==1; t=t.replace(a,tab+a)
b='It says what a result rests on.'
assert t.count(b)==1
add=' We have not answered why these structures exist. For each entry of the two tables we have said what it is built from and where it ends. The quarter-turn behind the imaginary unit we have computed.'
t=t.replace(b,b+add)
c='The papers cited explain them.\\par\\endgroup'
assert t.count(c)==1; t=t.replace(c,'The papers cited explain them. The table continues on page~\\pageref{why-continued}.\\par\\endgroup')
t=t.replace('The later papers continue it.\n','The later papers continue it.\\label{why-continued}\n')
import re
i=t.index('\\section*{One tree, many views}'); j=t.index('\\markboth{One tree, many views}{}',i+80)
seg=t[i:j]; k=max(seg.rfind('\\clearpage'),seg.rfind('\\newpage')); assert k>0
n=len('\\clearpage') if seg[k:].startswith('\\clearpage') else len('\\newpage')
t=t[:i+k]+t[i+k+n:]
open('main.tex','w').write(t); open('THREAD_SECTION.tex','w').write(tab+'% end of the closing paragraph:\n%'+add+'\n')
