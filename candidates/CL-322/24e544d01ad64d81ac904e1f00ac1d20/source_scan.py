import sys,pathlib,re
W=pathlib.Path(sys.argv[1]); C=pathlib.Path(sys.argv[2])
targets={f.name for f in (C/'src').glob('*.lean')}
for f in sorted((W/'flat').glob('*.lean')):
 s=f.read_text()
 text=re.sub(r'/-.*?-/', '', s, flags=re.S)
 text=re.sub(r'--[^\n]*','',text)
 assert 'CompareDecimal' not in text,f
 hits=[(i+1,l) for i,l in enumerate(text.splitlines()) if re.search(r'(^\s*import Lean\b|\b(?:sorry|admit|native_decide|Classical|axiom|partial|elab|macro)\b)',l)]
 assert not hits,(f,hits)
 if f.name in targets:
  assert (C/'src'/f.name).read_bytes()==f.read_bytes()
  print(f.name,'target bytes identical; no forbidden source identifiers; standard Nat/Char/UInt8/String/IO intentional at CLI boundary')
print(len(list((W/'flat').glob('*.lean'))),'study sources scanned; no imports of CompareDecimal or prohibited proof constructs.')
