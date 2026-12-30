"""Join the decision IDs to existing topic files, never publish a second dictionary."""
import csv, io, re, unicodedata
from collections import Counter, defaultdict
groups="""
343 depth-quotient alphabet-index ray cylinder word omega height basepos sector width path cross terminal pin
344 fraction-order triple-transfer integer-ops normal-pair fraction-equivalence nat int triple rat coef
345 mp lpo wlpo hit sup pllpo inverse roots apart aw
346 sequence-sign resampling name modulus real tracked cofinal outputs
347 min proj order comp dtn green overlap greenpair branch
348 edge flux storage retain pair-store weight back energycost reserve deficit energy-difference energy-gap
349 haar-block haar-detail haar-stage trace haarform gradient
350 finite-support uniform-line finite-coordinates hp pair defect storage-space
351 reflect angle comm
337 localj polar herm pairedj array
352 rigid eta localdiff olddiff
357 two round settled
358 opword site inlet sequence ports hold shell aperture radiative forward reload rest chart delivery return shared ladder
361 bottom middle top foil
362 algebra state domain
363 lane packet occupied mi1 mi2 mc mb md persistence dose mark completion click threshold remainder counter funded read history write binstore output-test
364 weights
345 bound
370 cnna native mathlib library supp draft partial cond paper exact physical source kernel register catalogue fingerprint receipt batch control count request dbanchor thread
"""
move=dict(triple="A.1@486-490",rigid='C.1@297-300',herm='C.1@364',cofinal='D.2@1023',gradient='D.2@1021',
          opword='D.2@1026',aperture='D.2@1028',library='Z.1@268',partial='E.2@125',
          cond='D.4@130',kernel='Z.1@174',fingerprint='X.1@144-152',bound='F.1@205',
          history='F.1@121',comm='A.2@1102-1109',storage='D.2@343',dbanchor='X.1@141',
          **{'return':'E.2@1908-1913'})
extras={
 'sequence-sign':('A.1@1171-1176', 'sequence positivity|nonnegativity|strict positive gap'),
 'resampling':('A.1@1101', 'monotone schedule|resampl\\w+'),
 'finite-support':('A.1@877-881', 'finite support|finitely supported|zero.padding'),
 'uniform-line':('A.1@723-726', 'uniform (?:line|vector)|L_b|S_b'),
 'finite-coordinates':('A.1@678-681', 'F_b|finite coordinate|unary arity'),
 'fraction-order':('A.1@588-591', 'order test|raw fractions|cross.product comparison'),
 'triple-transfer':('A.1@578-585', 'transport through|\\\\Phi_A|\\\\Psi_A'),
 'integer-ops':('A.1@457-461', 'raw pairs?|before normalization'),
 'normal-pair':('A.1@444-447', 'normaliz(?:ed|ation) (?:pairs?|of signed pairs)|common successor'),
 'depth-quotient':('A.1@416-421', '\\\\sim_d|depth quotient'),
 'alphabet-index':('A.1@329', 'alphabet of arity|finite alphabets?'),
 'ray':('A.1@937',r'rays?|finite prefixes'),
 'fraction-equivalence':('A.1@499-502',r'raw fractions?|cross products?|cross multiplication|\\sim_F'),
 'cylinder':('A.1@955',r'cylinders?|prefix topology'),
 'cnna':('A.2@441',r'CNNA|ComplemeNt Net Architecture'),
 'haar-block':('A.2@828-838',r'Haar blocks?|zero.sum tables?'),
 'haar-detail':('A.2@816-822',r'(?:Haar |balanced )?details?|deviations?|d_c'),
 'haar-stage':('A.2@908',r'(?:Haar |sector )stages?|stage (?:space|vector)'),
 'pairedj':('C.1@289-293',r'pair(?:ed)? space|realized pair|Ju_'),
 'storage-space':('D.3@417',r'storage subspace'),
 'energy-gap':('A.2@659-663',r'energy gap|excess over the minimum'),
 'output-test':('E.2@499',r'(?:test|same) threshold|\\alpha\^2/2')
}
extra_rx={'rigid':r'weighted sum|W_m','outputs':r'names.*modulus','weight':r'squared projection|projected energy',
 'defect':r'missing initial coordinates','storage':r'for storage','lane':r'registers?|orthogonal subspaces',
 'weights':r'nonnegative readings?|left and right weights','reserve':r'reserve energy decrease','cond':r'under stated hypotheses',
 'return':r'storage and return|storage amplitude','delivery':r'matched storage pair',
 'threshold':r'subtraction thresholds?','cofinal':r'cofinal','read':r'function of a state','sequence':r'age.indexed',
 'chart':r'two.rate comparison','site':r'distinct arms','funded':r'funded write','bound':r'unit subtraction',
 'inlet':r'first pair','retain':r'stored fraction','opword':r'composition of maps'}
def clean(t):
    t=re.split(r'(?<!\\)%',t,1)[0]
    t=re.sub(r'(?:https?://|\\repo/)[^}\s]+',' ',t)
    t=re.sub(r'\\(?:ref|eqref|label|cite|url|pageref|autoref|bibitem)\{[^}]*\}|\\hyperref\[[^]]+\]',' ',t)
    t=re.sub(r'\\(?:textbf|emph|textsf|textit|texttt|markit|kicker|text|href|sources|seriesref|mathsf)\b','',t)
    t=unicodedata.normalize('NFKC',t).translate(str.maketrans('‐‑−–—~','----- '))
    return ' '.join(t.replace('{','').replace('}','').replace('$','').replace('\xad','').split())
focus={
'sequence-sign':'Positivity means',
'resampling':'monotone schedule',
'finite-support':'finite support',
'uniform-line':'L_b=',
'finite-coordinates':'finite unary arity',
'fraction-order':'On raw fractions set',
'triple-transfer':'path-triple operations',
'integer-ops':'raw pairs',
'normal-pair':'cancel a common successor',
'depth-quotient':'set w',
'alphabet-index':'alphabet of arity','fraction-equivalence':'raw fractions form','ray':'a ray is a function','triple':'admissible path triple',
'apart':r'x\Apt y','modulus':r'm,n\ge\mu(k)','real':r'\RR(K)=','hit':r'\hh(p)\equiv','height':'height',
'array':'same rational array','pairedj':'Ju_2n=', 'angle':r'\lambda_k(q,r)', 'edge':r'\sum','reserve':r'\Delta E_2',
'round':'One round writes','flux':'For source columns','order':r'b\preceq','retain':'F_q(N)=1-',
'energy-gap':'quadratic energy','localdiff':'local response after','shell':'shell',
'rigid':'W_m(T)','batch':'Sealed batch','energy-difference':'d_k=','history':'history retains',
'lane':'registers occupy','greenpair':'G=C','fingerprint':'F(C)&=','outputs':'Y_X,','site':'lateral site',
'eta':r'\eta','forward':'input-dependent control','foil':'interface within Middle','roots':'root names',
'sequence':'pair of age','state':'A state on','basepos':'integer base coordinate','defect':r'D=\Id-TS',
'mark':'mark an integer increment','library':'main library','draft':'Drafts remain','storage':'for storage',
'binstore':'resulting operator','weight':'squared projection weights','partial':'partial a partial','threshold':'subtraction thresholds',
'completion':'cell reaches','dbanchor':'anchor points','delivery':'matched storage pair','remainder':'Equivalently the remainder',
'funded':'write funded','shared':'storage amplitude','cond':'proof under stated hypotheses','return':'storage and return',
'storage-space':'storage subspace','cnna':'ComplemeNt Net Architecture','path':'path is admitted','chart':'two-rate',
'counter':'maximal-subtraction counter','herm':'h(u,v)=','olddiff':'x_','opword':'ordered composition','click':'click is',
'read':'A read is','weights':'nonnegative readings','pair':'pairing is','back':'backreaction','comm':'[D_r,D_q]',
'two':'Two ticks','coef':'characteristic zero','bound':'unit subtraction',
'min':'least rational','cross':'crossed','cofinal':'cofinal sequence increases','hp':'energy completion','trace':r'\mathcal T_N',
'green':'Green matrix','dose':'dose is','energycost':'minimum energy','word':'finite words','rat':'quotient of triples',
'pair-store':'storage coordinates','write':'protected write survives','output-test':'pass the same test'}
def scope(k):
    if k in 'native mathlib library supp draft partial cond paper exact physical source kernel register'.split():return 'Belegart oder Prüfgrenze'
    if k in 'cnna count receipt control batch request thread dbanchor catalogue fingerprint'.split():return 'Name oder Fallstudie'
    if k in 'eta localdiff olddiff deficit storage-space output-test energy-difference binstore delivery return shared weights history site bound cofinal pair-store hold shell inlet sequence'.split():return 'lokale Festlegung'
    return 'fachlicher Bezug'
def parse(s):
    k,r=s.split('@')
    return k,int(r.split('-')[0]),int(r.split('-')[-1])
def check(tex,orig,logs,git,main,save,rows,sha,pair):
    maps={}; plan=rows('begriffe')
    for row in groups.strip().splitlines():
        n,*ids=row.split()
        for code in ids:
            assert code not in maps
            maps[code]=int(n)
    index='knowledge/reports/PAPER_GLOSSARY/'
    prior=git('show',main+':'+index+'README.md').decode()
    for i in range(334,363):
        assert git('cat-file','-t',main+':'+index+'CL-'+str(i)+'.md')==b'blob\n'
    entries={}
    for item in plan:
        old=item['id'];key=old if old!='gap' else 'energy-difference'
        location=move.get(key,item['ziel'])
        search=item['suchmuster'] if key!='energy-difference' else r'energy difference|d_k|outward history'
        entries[key]=(old,location,search)
    for code,(loc,rx) in extras.items():entries[code]=('-',loc,rx)
    assert len(plan)==140 and len(entries)==162 and set(maps)==set(entries),(set(maps)^set(entries))
    corpus={}
    for k,t in tex.items():
        start=t.split(r'\begin{document}',1)[0].count('\n')
        corpus[k]=['']*(start+1)+list(map(clean,t.splitlines()[start:]))
    review=[('id','vote_id','type','paper','source','topic','topic_file','source_url','topic_url','matches_elsewhere')]
    hits=[('id','paper','candidate_lines')]
    sigs=[('id','paper','line','unique_fragment')]
    texts={k:'\n'.join(x) for k,x in corpus.items()}
    assert set(focus)<=set(entries)
    for key,(old,loc,rx) in sorted(entries.items()):
        group='CL-'+str(maps[key])
        assert '| '+group+' |' in prior
        topic=group+'.md' if maps[key]<=362 else 'README.md'
        d,a,b=parse(loc)
        source=logs[d]['path']+'#L'+str(a)+('-L'+str(b) if a!=b else '')
        assert 0<a<=b<len(corpus[d]),(key,loc)
        if key in extra_rx:rx+='|'+extra_rx[key]
        pat=re.compile(r'(?<![A-Za-z])(?:'+rx+r')(?![A-Za-z])',re.I)
        # One contextual witness per entry. It tests copied wording, not paraphrases.
        candidates=[]
        for i in range(a,b+1):
            s=corpus[d][i]
            if len(s)<12:continue
            m=re.search(re.escape(focus[key]),s,re.I) if key in focus else pat.search(s)
            if key in focus and not m:continue
            start=max(0,(m.start() if m else 0)-27)
            frag=s[start:start+100].strip()
            if len(frag)<20:frag=s[-100:].strip()
            candidates.append((int(m is not None),len(frag),-i,frag))
        for _,_,j,frag in sorted(candidates,reverse=True):
            if sum(t.casefold().count(frag.casefold())for t in texts.values())==1:break
        else:raise ValueError((key,loc))
        sigs.append((key,d,-j,frag))
        count=0
        for other,lines in sorted(corpus.items()):
            places=[str(i) for i,s in enumerate(lines) if (other!=d or not a<=i<=b) and pat.search(s)]
            if places:
                count+=len(places)
                hits.append((key,other,','.join(places)))
        stem='https://github.com/antaris82/CNNA-Research/blob/'
        topic_link=stem+main+'/'+index+topic
        if topic=='README.md':
            line,=[n for n,raw in enumerate(prior.splitlines(),1) if raw.startswith('| '+group+' |')]
            topic_link+='#L'+str(line)
        review.append((key,old,scope(key),d,source,group,index+topic,stem+pair[d]+'/'+source,topic_link,count))
    save('GLOSSAR_BEZUEGE.tsv',review)
    save('FUNDSTELLEN.tsv',hits)
    save('KONTEXT.tsv',sigs)
    # Strictly reject repeated explicit introductions of these high-risk terms.
    rules={
    'cylinder':r'define the cylinder C\(w\)',
    'cross':r'two sectors are crossed if','path':r'a path is admitted if',
    'name':r'a modulated Cauchy datum is','triple':r'(?:an admissible path triple .*? consists of|a triple .*? is admissible when)',
    'ray':r'a ray is a function','fraction-equivalence':r'(?:the raw fractions form|raw fractions are pairs)',
    'dtn':r'give the Dirichlet-to-Neumann response','pllpo':r'let pair-LLPO assert',
    'cnna':r'ComplemeNt Net Architecture \(CNNA\)','herm':r'h\(u,v\)=g\(u,v\)\+i',
    'pairedj':r'Ju_2n=u_2n\+1','cofinal':r'a cofinal sequence increases',
    'read':r'a read is a specified function','write':r'a protected write survives',
    'history':r'a history retains the reads','dose':r'a dose is an additive',
    'completion':r'a cell reaches completion when','click':r'a click is an observed',
    'mark':r'a mark an integer increment','occupied':r'call a register occupied',
    'funded':r'call a write funded if','threshold':r'fix subtraction thresholds',
    'dbanchor':r'an anchor points to a declaration','thread':r'a research thread groups',
    'opword':r'a word is an ordered composition','foil':r'interface within Middle is the foil'}
    rules.update({'depth-quotient': '(?:set|declare) w\\\\sim_d v', 'int': '(?:define|set) \\(m,n\\)\\\\sim(?:_Z)?\\(p,q\\) if', 'finite-support': 'Let K\\^\\(\\\\N\\) denote functions', 'resampling': '(?:define the monotone schedule|set) \\\\rho_\\\\mu\\(n\\)=', 'alphabet-index': '\\\\Fin\\(b\\)=\\\\i\\\\in\\\\N:i<b\\\\', 'normal-pair': '(?:Repeatedly cancel a common successor|Simultaneously remove a successor)', 'integer-ops': '(?:On raw pairs, before normalization, define|On formal pairs take)', 'finite-coordinates': '(?:put F_b=K\\^\\\\Fin\\(b\\)|let F_b consist of functions)', 'sequence-sign': '(?:Positivity means that some representative|Sequence positivity means)'})
    for key,rx in rules.items():
        d,a,b=parse(entries[key][1])
        found=[(k,i) for k,s in corpus.items()for i,v in enumerate(s)for _ in re.finditer(rx,v,re.I)]
        assert len(found)==1 and found[0][0]==d and a<=found[0][1]<=b,(key,found)
    assert sum(t.count('C(w)=')for t in texts.values())==1
    for k,t in texts.items():
        if k[0] in 'XY':continue
        assert not re.search(r'\b(?:native candidates?|prices?|counter credits?|weighted rigidity functional|response projections?|cofinal track|rank contact|head defect|record subspaces?|ffHistoryRawEntry|in the project convention)\b',t,re.I),k
    assert not re.search(r'\b(?:spare|sibling) lane\b',texts['E.2'],re.I)
    assert not re.search(r'\bMP\b',texts['E.1'])
    assert 'energy gap' not in texts['H.1'].lower() and 'energy difference' in texts['H.1']
    assert 'reserve energy decrease (before minus after)' in texts['E.2']
    assert 'input-dependent control' in texts['D.2']
    assert 'test' in corpus['E.2'][499] and 'subtraction' not in corpus['E.2'][499]
    print('term targets',len(review)-1,'explicit introduction tests',len(rules),'secondary candidate lines',sum(x[-1] for x in review[1:]),flush=True)
