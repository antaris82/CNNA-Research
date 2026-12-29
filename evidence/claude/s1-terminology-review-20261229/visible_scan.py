import re,glob,os,collections,csv
D='/home/claude/term/tex/'
def braces(s,i):
    d=0
    for j in range(i,len(s)):
        if s[j]=='{' and s[j-1]!='\\': d+=1
        elif s[j]=='}' and s[j-1]!='\\':
            d-=1
            if d==0: return j
    return len(s)
def visible(t):
    # blank out same-length: preamble, comments, urls, labels, verbatim
    t=re.sub(r'(?<!\\)%[^\n]*',lambda m:' '*len(m.group()),t)
    i=t.find('\\begin{document}'); t=re.sub(r'[^\n]',' ',t[:i])+t[i:]
    t=re.sub(r'\\begin\{(verbatim|lstlisting)\}.*?\\end\{\1\}',lambda m:re.sub(r'[^\n]',' ',m.group()),t,flags=re.S)
    out=list(t)
    for m in re.finditer(r'\\(href|url|label|ref|eqref|pageref|cite|hyperref|hypertarget|hyperlink|includegraphics)\s*(\[[^\]]*\])?\{',t):
        a=m.end()-1; b=braces(t,a)
        for k in range(m.start(),b+1):
            if out[k]!='\n': out[k]=' '
    t=''.join(out)
    t=re.sub(r'https?://[^\s}]*',lambda m:' '*len(m.group()),t)
    return t
P=collections.OrderedDict([
('ticket',r'\b(?:CL|CR|PR|WLN|FR)-?[-A-Za-z]*\d{1,3}[a-z]?\b|\bCR-(?:chatgpt|claude|dot)[-\w]*'),
('profile',r'(?<![\w$^_\\])[PG]\d{2,3}\b|\bGF-?\d\b|\bG\d{3}\b'),
('round',r'\bR\d{3}\b|\bPhase3?_?\d+|\bRunde\b|\bround R'),
('actors',r'\b(?:ChatGPT|Claude|Dot|Codex|Aristotle|Terra)\b'),
('workflow',r'\b(?:worktree|stock|backlog|handoff|ledger|registry|register export|host (?:run|check|log)|candidate|sealed|integrated|catalogue|owner|draft|audit|checkpoint|kernel replay|leanchecker|patch(?:ed)?)\b'),
('hcode',r'\bH\d{1,2}\b'),
('camel',r'\b(?:[a-z]+[A-Z]\w+|[A-Z][a-z]+[A-Z]\w+|[a-z]+_[a-z]\w+)\b'),
('F0',r'\bF0\b|\bA\$?\\?Omega|\bO6\b|\bGF\b|\bAΩ'),
('metaphor',r'\b(?:pin(?:ned|s)?|foil|lamp|lane|donor|reserve|funded|quiet|pilot|tape|bank|lock(?:s|ed)?|birth|dyad|seam|service[ds]?|settle(?:ment|d)?|feeder|holonomy|echo|credit|price|dose|click|mark)\b'),
('bmt',r'\b(?:Bottom|Middle|Top)\b(?=[\s/,:–-])'),
])
if __name__=='__main__':
    dot=collections.defaultdict(set)
    for r in csv.reader(open('/home/claude/term/dot/k.tsv'),delimiter='\t'):
        m=re.search(r'([A-H Z]\.\d)',r[0]) if r else None
        for c in r[:5]:
            if m and re.fullmatch(r'\d+',c): dot[m.group(1)].add(int(c))
    tot={}
    for f in sorted(glob.glob(D+'*.tex')):
        n=os.path.basename(f); pid=re.match(r'CNNA_([A-Z])(\d)',n); pid=pid.group(1)+'.'+pid.group(2)
        v=visible(open(f).read())
        res={}
        for k,p in P.items():
            c=collections.Counter(); ln=collections.defaultdict(list)
            for m in re.finditer(p,v): l=v.count('\n',0,m.start())+1; c[m.group()]+=1; ln[m.group()].append(l)
            res[k]=(c,ln)
        tot[pid]=res
        print('=====',pid,'dot-lines',len(dot[pid]))
        for k,(c,ln) in res.items():
            if c: print(' ',k,sum(c.values()),', '.join(f'{w}×{q}' for w,q in c.most_common(22)))
