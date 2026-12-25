import pathlib,sys,re
w=pathlib.Path(sys.argv[1]);c=pathlib.Path(sys.argv[2])
for p in sorted((c/'src').glob('*.lean')):
 text=re.sub(r'/-.*?-/', '', p.read_text(),flags=re.S)
 text=re.sub(r'--[^\n]*','',text)
 for line in text.splitlines():
  assert not re.search(r'(^\s*import Lean\b|\b(?:sorry|admit|native_decide|Classical|classical|axiom|partial|elab|MetaM|TacticM|Nat|Int|Rat|Fin)\b)',line),(p,line)
  if re.search(r'\bmacro\b',line):assert p.name=='NativeRingMacro.lean',p
  if not re.match(r'\s*set_option\b',line):
   assert not re.search(r'(?<![\w])[0-9]+(?![\w])',line),(p,line)
 print(p.name,'native math: no Nat/Int/Rat/Fin, numerals, Classical, sorry, admit, native_decide, import Lean, elab, partial; explicit macro declarations only in tooling module')
for folder in ('history','study'):
 for p in sorted((w/folder).glob('*.lean')):
  text=re.sub(r'/-.*?-/', '',p.read_text(),flags=re.S)
  text=re.sub(r'--[^\n]*','',text)
  assert not re.search(r'(^\s*import Lean\b|\b(?:sorry|admit|native_decide|Classical|classical|axiom|partial|elab|MetaM|TacticM)\b)',text,re.M),p
 print(folder,'all study/test sources exclude rejected metaprogram/choice/unsound constructs')
