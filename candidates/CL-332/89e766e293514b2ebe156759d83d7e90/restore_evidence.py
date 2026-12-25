import pathlib,hashlib,gzip,base64,json,sys
C=pathlib.Path(sys.argv[1]);W=pathlib.Path(sys.argv[2]);W.mkdir(parents=True,exist_ok=True)
for name,v in json.loads((C/'evidence-encoding.json').read_text()).items():
 raw=gzip.decompress(base64.b64decode(b''.join((C/p).read_bytes() for p in v['parts'])))
 assert len(raw)==v['bytes'] and hashlib.sha256(raw).hexdigest()==v['sha256']
 (W/name).write_bytes(raw)
 print(name,v['sha256'],len(raw),'PASS')
