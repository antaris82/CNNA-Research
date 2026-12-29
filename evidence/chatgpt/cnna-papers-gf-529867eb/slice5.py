from pathlib import Path
import hashlib,subprocess as sp,os,sys,shutil
src=Path(sys.argv[1]).resolve(); work=Path(sys.argv[2]).resolve();work.mkdir(exist_ok=True,parents=True)
base=src/'PHASE_III'
if not shutil.which("lean"):raise SystemExit("Lean required")
assert '4.35.0' in sp.check_output(['lean','--version'],text=True)
os.environ.update(LEAN_PATH=str(work)+':'+os.environ['LEAN_PATH'],LEAN_NUM_THREADS="1",MIMALLOC_PURGE_DELAY='0',MIMALLOC_ALLOW_LARGE_OS_PAGES='0')
def assemble():
 s=(base/'Phase3_0145/ChannelStep.lean').read_text()
 assert s.startswith('import Phase3_0145.PacketPassage\n')
 a=s[s.index('import Phase3_0107.ModeLadder'):s.index('theorem p3cs_packet_cut')]
 b=s[s.index('local notation "J"'):s.index('theorem p3cs_spine_succ')]
 assert [x.split()[1] for x in b.splitlines() if x.startswith('theorem ')]==['p3cs_root_potential','p3cs_root_transport','p3cs_mode_transport']
 (work/'TransportExtract.lean').write_text('import Phase3_0119.SelectionTransport\nimport Phase3_0151.SideChildCompletion\n'+a+b+'end LocalStar.Rootless\n')
 for m in ['Phase3_0163.GenesisMassTransport','Phase3_0212.CL114Ritz','Phase3_0212.CL114Filter']:
    path=m.replace('.','/')+'.lean'
    t=work/path
    t.parent.mkdir(exist_ok=True)
    data=(base/path).read_bytes()
    if 'GenesisMassTransport' in m:
        assert data.count(b'import Phase3_0145.ChannelStep\n')==1
        data=data.replace(b'import Phase3_0145.ChannelStep\n',b'import TransportExtract\n')
    t.write_bytes(data)
assemble()
for folder in ['Phase3_0163','Phase3_0212']:
    for d in os.environ['LEAN_PATH'].split(':')[1:]:
        for q in (Path(d)/folder).glob('*'):
            t=work/folder/q.name
            if q.stem in ['GenesisMassTransport','CL114Ritz','CL114Filter'] or t.exists() or t.is_symlink():continue
            if q.is_file():t.symlink_to(q.resolve())
for m in ['TransportExtract','Phase3_0163.GenesisMassTransport','Phase3_0212.CL114Ritz','Phase3_0212.CL114Filter']:
 p=m.replace('.','/')
 for args in [['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',p+'.olean',p+'.lean'],['leanchecker','--verbose',m]]:
    print('run',*args,flush=True)
    r=sp.run(args,cwd=work)
    print('exit',r.returncode,flush=True)
    if r.returncode:raise SystemExit(1)
