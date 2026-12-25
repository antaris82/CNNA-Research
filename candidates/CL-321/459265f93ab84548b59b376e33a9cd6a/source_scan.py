import re,pathlib,sys
T=pathlib.Path(sys.argv[1])
pat=re.compile(r'\b(?:Nat|Int|Rat|Fin|Classical|classical|sorry|admit|native_decide|axiom)\b|\bimport\s+Lean\b|\bpartial\s+def\b|^\s*(?:elab|macro)\s')
bad=[]
for f in sorted(T.glob('*.lean')):
 for i,l in enumerate(f.read_text().splitlines(),1):
  if re.fullmatch(r"\s*/-.*-/\s*",l):continue
  if pat.search(l):bad.append((f.name,i,l))
  if not (l.lstrip().startswith(('--','set_option','local infix:')) or re.fullmatch(r'\s*congr [0-9]+\s*',l)):
   s=re.sub(r'\.[0-9]+\b','',l)
   if re.search(r'(?<![\w])[0-9]+(?![\w])',s):bad.append((f.name,i,l))
print('scanned',len(list(T.glob('*.lean'))),'modules')
print('tuple projections, parser precedence, set_option and congr tactic depth are technical syntax')
print('native forbidden-code hits',len(bad))
for hit in bad:print(hit)
assert not bad
