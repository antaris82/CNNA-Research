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
    const required = 'A.1 A.2 B.1 C.1 D.1 D.2 D.3 D.4 E.1 E.2 F.1 G.1 H.1 Z.1'.split(' ')
    const ids = new Set(), active = new Map(), latest = new Map(), incoming = new Set()
    const counts = {proofs: lines.length, active: 0, incoming: 0, sourcePins: 0, energyClaims: 0, turnClaims: 0}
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
        check(['review','historical proof'].includes(r.status), 'status '+id)
        for (const k of ['source_commit','pdf_evidence','old_commit','pdf_blob']) {
            check((no==='Z.1' && k==='old_commit' && r[k]==='-') || /^[0-9a-f]{40}$/.test(r[k]), 'bad '+k+' for '+id)
        }
        check([r.source_sha256,r.pdf_sha256].every(x=>/^[0-9a-f]{64}$/.test(x)),'digest '+id)
        const s = source(r)
        check(s.includes('PAPER '+id+' '), 'title '+id)
        pdf(r)
        counts.sourcePins++
        if (r.status !== 'review') continue
        check(!active.has(no),'multiple active texts '+no)
        active.set(no,{r,s})
        check((s.match(/Place in the series\./g)||[]).length===1 || no==='A.2'||no==='Z.1','opening '+id)
        check(!/\\newcommand\{\\newsec\}[^\n]*Place in the series/.test(s),'opening in macro '+id)
        for (const match of s.matchAll(/\\seriesref\{([^}]+)\}/g)) {
            const to = match[1]
            check(required.includes(to),'bad target '+id+' → '+to)
            if (to !== no) incoming.add(to)
        }
    }
    for (const no of required) {
        check(Number(active.get(no)?.r.revision) === latest.get(no),'missing or stale '+no)
        check(incoming.has(no),'no incoming reference '+no)
    }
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

const result=verify(read('SERIES.tsv'),r=>file(r.source,r.source_sha256).toString('utf8'),pdf,read)
console.log(JSON.stringify(result))
