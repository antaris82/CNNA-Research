import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'

const bytes = p => readFileSync(new URL(p,import.meta.url))
const read = p => bytes(p).toString('utf8')
function file(path,expected) {
    const buf=bytes(path)
    if (createHash('sha256').update(buf).digest('hex')!==expected) throw Error('SHA-256 '+path)
    return buf
}
function pdf(r) {
    const b=file(r.pdf,r.pdf_sha256)
    if (b.subarray(0,5).toString('ascii')!=='%PDF-') throw Error('PDF header '+r.pdf)
    const oid=createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')
    if (oid!==r.pdf_blob) throw Error('Git object '+r.pdf)
}

function verify(text,source,pdf,read) {
    const [head,...lines] = text.trimEnd().split('\n')
    const keys = head.split('\t')
    const required = 'A.1 A.2 B.1 C.1 D.1 D.2 D.3 D.4 E.1 E.2 F.1 G.1 H.1 Y.1 Z.1'.split(' ')
    const ids = new Set(), active = new Map(), latest = new Map(), incoming = new Set()
    const counts = {proofs: lines.length, approvedFiles: 0, active: 0, incoming: 0, sourcePins: 0, energyClaims: 0, turnClaims: 0}
    const check = (v,m) => {if (!v) throw Error(m)}
    for (const line of lines) {
        const a = line.split('\t')
        check(a.length === keys.length, 'ragged register')
        const r = Object.fromEntries(keys.map((k,i)=>[k,a[i]]))
        const no = r.number, id = no + 'R' + r.revision
        check(required.includes(no) && /^[1-9]\d*$/.test(r.revision) && !ids.has(id), 'number or revision '+id)
        ids.add(id)
        latest.set(no, Math.max(latest.get(no) || 0, Number(r.revision)))
        const stem = no + '/CNNA_' + id.replace('.','') + '_EN'
        check(r.source === stem+'.tex' && r.pdf === stem+'.pdf', 'name '+id)
        check(['approved','historical proof'].includes(r.status), 'status '+id)
        for (const k of ['source_commit','pdf_evidence','old_commit','pdf_blob']) {
            check((no==='Z.1' && k==='old_commit' && r[k]==='-') || /^[0-9a-f]{40}$/.test(r[k]), 'bad '+k+' for '+id)
        }
        check([r.source_sha256,r.pdf_sha256].every(x=>/^[0-9a-f]{64}$/.test(x)),'digest '+id)
        const s = source(r)
        check(s.includes('PAPER '+id+' '), 'title '+id)
        pdf(r)
        counts.sourcePins++
        if (r.status !== 'approved') continue
        for (const field of ['claude_vote','dot_vote']) {
            check(/^PASS .+ #76\/[1-9]\d*$/.test(r[field]),'missing review '+id+' '+field)
        }
        check(!active.has(no),'multiple active texts '+no)
        active.set(no,{r,s})
        if (no==='Y.1') {
            check(s.includes('\\textbf{From \\emph{Why?!} to \\emph{How?!}}') &&
                s.includes('\\emph{How could we find out?}'),'opening '+id)
        } else {
            check((s.match(/Place in the series\./g)||[]).length===1 || no==='A.2'||no==='Z.1','opening '+id)
        }
        check(!/\\newcommand\{\\newsec\}[^\n]*Place in the series/.test(s),'opening in macro '+id)
        for (const match of s.matchAll(/\\seriesref\{([^}]+)\}/g)) {
            const to = match[1]
            check(required.includes(to),'bad target '+id+' → '+to)
            if (to !== no) incoming.add(to)
        }
    }
    // A.2 links directly to the guide in its closing paragraph.
    const closing = active.get('A.2')?.s.split('\n').filter(l=>l.startsWith('\\noindent\\textbf{So why?!}'))
    const guide = active.get('Y.1')?.r.pdf
    const base = 'https://github.com/antaris82/CNNA-Research/blob/evidence/chatgpt/series-s1-7ccf5859/papers/'
    check(guide && closing?.length===1 && closing[0].includes('\\emph{How could we find out?}') &&
        closing[0].includes('\\href{'+base+guide+'}{Paper Y.1, \\emph{How?!}}'),'A.2 closing link to Y.1')
    incoming.add('Y.1')
    const sums = []
    for (const no of required) {
        check(Number(active.get(no)?.r.revision) === latest.get(no),'missing or stale '+no)
        check(incoming.has(no),'no incoming reference '+no)
        const {r} = active.get(no)
        sums.push(r.source_sha256+'  papers/'+r.source, r.pdf_sha256+'  papers/'+r.pdf)
    }
    check(read('S1.SHA256SUMS')===sums.join('\n')+'\n','S1 file list or digest')
    counts.approvedFiles = sums.length
    counts.active = active.size
    counts.incoming = incoming.size
    function anchors(no,path,probe) {
        const [title,...rr]=read(path).trimEnd().split('\n')
        const fields=title.split('\t')
        const names=new Set()
        const q=read(probe)
        for (const line of rr) {
            const cells=line.split('\t')
            const t=Object.fromEntries(fields.map((k,i)=>[k,cells[i]]))
            check(!names.has(t.decl) && +t.line>0 && +t.end>=+t.line && /^[0-9a-f]{40}$/.test(t.commit),'manifest '+t.decl)
            names.add(t.decl)
            const pin=t.commit+'/'+t.path+'\\#L'+t.line+'-L'+t.end
            check(active.get(no).s.includes(pin),'missing TeX pin '+t.decl)
            check(q.includes('#check '+t.decl+'\n') && q.includes('#print axioms '+t.decl+'\n'),'probe '+t.decl)
        }
        check(names.size===(q.match(/^#print axioms /gm)||[]).length,'extra queries '+no)
        return names.size
    }
    counts.energyClaims=anchors('E.1','E.1/anchors.tsv','E.1/Probe.lean')
    counts.turnClaims=anchors('D.2','D.2/angle-anchors.tsv','D.2/AngleProbe.lean')
    return counts
}

function nativeProfiles(read,sha){
    const records=read('review/native-profiles.tsv').trimEnd().split('\n').slice(1).map(l=>l.split('\t'))
    const recordsByName=new Map()
    const root='../candidates/staging/chatgpt/series-d2-replay-7ccf5859/'
    const modules=read(root+'sources.tsv').trimEnd().split('\n').slice(1).map(l=>l.split('\t'))
    const done=new Set(),queries=read(root+'D2All.lean'),seen=new Set()
    function ok(value,reason){if(!value)throw Error(reason)}
    for (const [area,name,axioms,rev,path,ln,hash,url] of records){
        ok(!recordsByName.has(name),'repeated '+name)
        ok(['none','Quot.sound','propext','Quot.sound propext'].includes(axioms),'axioms '+name)
        ok(url.endsWith('/'+rev+'/'+path+'#L'+ln),'url '+name)
        recordsByName.set(name,{area,hash,rev,path,ln})
        if(area.startsWith('D.2')){
            ok(queries.includes('#check '+name+'\n') && queries.includes('#print axioms '+name+'\n'),'probe '+name)
            seen.add(name)
        }
    }
    for(const [mod,author,deps,rev,p,blob,hash,n] of modules){
        ok(!done.has(mod) && /^[a-f0-9]{40}$/.test(blob) && author.length>0,'module '+mod)
        const s=read(root+mod+'.lean')
        ok(sha(s)===hash,'module digest '+mod)
        const imports=[...s.matchAll(/^import (\S+)/gm)].map(x=>x[1])
        ok(imports.join(' ')===deps && imports.every(d=>/^Phase3_[0-9]+\./.test(d)||done.has(d)),'imports '+mod)
        ok(!/\bsorry\b|\badmit\b|\bnative_decide\b|\bClassical\.choice\b|^set_option linter\.\S+ false/m.test(s),'proof source '+mod)
        const supported=records.filter(r=>r[4]===p)
        ok(supported.length===Number(n),'name count '+mod)
        const lines=s.split('\n')
        for(const [,name,,commit,,ln,digest] of supported){
            ok(commit===rev && digest===hash && lines[Number(ln)-1].includes(name.split('.').at(-1)),'source line '+name)
            ok(seen.delete(name),'query identity '+name)
        }
        ok(queries.includes('import '+mod+'\n'),'missing import '+mod)
        done.add(mod)
    }
    for(const name of seen)ok(recordsByName.get(name).area==='D.2 stock','missing module '+name)
    ok((queries.match(/^#print axioms /gm)||[]).length===records.filter(r=>r[0].startsWith('D.2')).length,'probe count')
    for (const p of ['D.2/angle-anchors.tsv','E.1/anchors.tsv']){
        const [h,...r]=read(p).trimEnd().split('\n')
        const fields=h.split('\t')
        for (const l of r){
            const cells=l.split('\t')
            const name=cells[fields.indexOf('decl')],data=recordsByName.get(name)
            if (name==='TreeR.CL43PairLLPO')continue
            ok(data && data.ln===cells[fields.indexOf('line')],'anchor '+name)
            if(p.startsWith('D.2'))ok(data.hash===cells[fields.indexOf('source_sha256')],'focus hash '+name)
        }
    }
    return {modules:done.size,profiles:records.length,stock:seen.size}
}

function radianProfiles(read,sha){
    const root='../candidates/staging/chatgpt/series-d2-replay-7ccf5859/'
    const prefix='https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/'
    const pairs = read('D.2/radian-anchors.tsv').trimEnd().split('\n').slice(1).map(l=>l.split('\t'))
    const definitions = read('D.2/RadianProbe.lean')
    const imports = [...definitions.matchAll(/^import (\S+)$/gm)].map(x=>x[1])
    const done = new Set(read(root+'sources.tsv').trimEnd().split('\n').slice(1).map(l=>l.split('\t')[0]))
    const seen = new Set()
    const sources = new Map()
    const check = (v,reason)=>{if(!v)throw Error('radians '+reason)}
    for (const mod of imports){
        check(/^AngleRadian\w*$/.test(mod)&&!done.has(mod),mod)
        const s = read(root+mod+'.lean')
        for (const [,dep] of s.matchAll(/^import (\S+)/gm)){
            check(done.has(dep)||/^Phase3_0271\.(LagCesaro|D3RealAngleModulus)$/.test(dep),'import '+dep)
        }
        check(!/\bsorry\b|\badmit\b|\bnative_decide\b|\bClassical\.choice\b|^set_option linter\.\S+ false/m.test(s),'proof source '+mod)
        sources.set(mod,{hash:sha(s),lines:s.split('\n')})
        done.add(mod)
    }
    for (const [mod,name,kind,line,digest,blob,axs,url] of pairs){
        const source = sources.get(mod)
        check(source && source.hash===digest && /^[0-9a-f]{40}$/.test(blob),mod)
        check(source.lines[Number(line)-1].includes(kind+' '+name.split('.').at(-1)),'line '+name)
        check(!seen.has(name) && url===prefix+mod+'.lean#L'+line,'reference '+name)
        check(['Quot.sound','Quot.sound propext'].includes(axs),'axioms '+name)
        check(definitions.includes('#check '+name+'\n#print axioms '+name+'\n'),'probe '+name)
        seen.add(name)
    }
    check(seen.size===144 && (definitions.match(/^#print axioms /gm)||[]).length===seen.size,'count')
    check(sources.size===6 && new Set(pairs.map(r=>r[0])).size===sources.size,'module count')
    return {modules:sources.size,profiles:seen.size}
}

const result=verify(read('SERIES.tsv'),r=>file(r.source,r.source_sha256).toString('utf8'),pdf,read)
const native=nativeProfiles(read,s=>createHash('sha256').update(s).digest('hex'))
const radians=radianProfiles(read,s=>createHash('sha256').update(s).digest('hex'))
console.log(JSON.stringify({result,native,radians}))
