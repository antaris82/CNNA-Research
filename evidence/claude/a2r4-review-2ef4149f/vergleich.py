import re
a=open('/home/claude/r4/R3.tex',encoding='utf-8').read(); b=open('/home/claude/r4/R4.tex',encoding='utf-8').read(); v=open('/home/claude/r4/ap/A.2.tex',encoding='utf-8').read()
L=lambda t:re.findall(r'https://github\.com/antaris82/CNNA-Research/blob/[^}]+\.lean[^}]*',t)
print('Lean-Links',len(L(a)),len(L(b)),L(a)==L(b))
def eq(t): return re.findall(r'\\begin\{(equation|align|gather|multline)\}(.*?)\\end\{\1\}',t,re.S)
print('nummerierte Blöcke',len(eq(a)),len(eq(b)),eq(a)==eq(b))
ea,eb=[re.findall(r'\\\[(.*?)\\\]',t,re.S) for t in(a,b)]; print('abgesetzte Formeln',len(ea),len(eb),ea==eb)
T=lambda t:re.findall(r'\\begin\{(theorem|definition|lemma|proposition|corollary|readerbox)\}(.*?)\\end\{\1\}',t,re.S)
ta,tb=T(a),T(b); print('Sätze/Kästen',len(ta),len(tb),'geändert/neu:',[x[1][:90] for x in tb if x not in ta],'entfallen:',[x[1][:90] for x in ta if x not in tb])
lab=set(re.findall(r'\\label\{([^}]+)\}',b))|set(re.findall(r'\\hypertarget\{([^}]+)\}',b)); 
print('Labels doppelt',len(re.findall(r'\\label\{([^}]+)\}',b))-len(set(re.findall(r'\\label\{([^}]+)\}',b))))
print('ref ohne Ziel',[x for x in re.findall(r'\\(?:eq)?ref\{([^}]+)\}',b) if x not in lab], [x for x in re.findall(r'\\hyperref\[([^\]]+)\]',b) if x not in lab])
print('R3 erwähnt',[b[m.start()-40:m.end()+30].replace('\n',' ') for m in re.finditer(r'A\.?2R3',b)])
for w in ('TomS','Jakito','ralf','albertus','astronews','physikerboard','forum'): print(w,len(re.findall(w,b,re.I)),end='; ')
print()
import difflib
al,bl,vl=a.split('\n'),b.split('\n'),v.split('\n')
for o in difflib.SequenceMatcher(None,vl,bl,autojunk=False).get_opcodes():
    if o[0]!='equal': print('V2->R4',o[0],o[3]+1,o[4])
