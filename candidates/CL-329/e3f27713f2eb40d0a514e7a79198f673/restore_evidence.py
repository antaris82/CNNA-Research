import base64,gzip,hashlib,json,pathlib,sys
C=pathlib.Path(sys.argv[1]);T=pathlib.Path(sys.argv[2]);T.mkdir(parents=True,exist_ok=True)
for name,v in json.loads((C/'evidence-encoding.json').read_text()).items():
    assert pathlib.Path(name).name==name
    for part in v['parts']: assert pathlib.Path(part).name==part
    body=gzip.decompress(base64.b64decode(b''.join((C/p).read_bytes() for p in v['parts'])))
    assert len(body)==v['bytes'] and hashlib.sha256(body).hexdigest()==v['sha256']
    (T/name).write_bytes(body)
    print(name,len(body),v['sha256'],'PASS')
