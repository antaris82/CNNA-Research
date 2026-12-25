import pathlib,json,hashlib,base64,gzip,sys
C=pathlib.Path(sys.argv[1]);T=pathlib.Path(sys.argv[2]);T.mkdir(parents=True,exist_ok=True)
for item in json.loads((C/'evidence-encoding.json').read_text()):
 b=gzip.decompress(base64.b64decode(''.join((C/f).read_text().strip() for f in item['parts']),validate=True))
 assert len(b)==item['length'] and hashlib.sha256(b).hexdigest()==item['sha256'],item['name']
 (T/item['name']).write_bytes(b)
