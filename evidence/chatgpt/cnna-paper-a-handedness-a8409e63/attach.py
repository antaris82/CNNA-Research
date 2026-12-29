"""Optional after XeLaTeX: attach the exact nine modules without changing the typeset pages."""
from pathlib import Path
import fitz,sys
source,target=map(Path,sys.argv[1:])
assert source.resolve()!=target.resolve()
p=fitz.open(source)
assert not p.embfile_names()
for f in sorted((Path(__file__).parent/'proof').glob('*.lean')):
    p.embfile_add(f.name,f.read_bytes(),filename=f.name,desc='Paper A, Lean 4.35.0')
p.save(target,deflate=True)
p.close()
