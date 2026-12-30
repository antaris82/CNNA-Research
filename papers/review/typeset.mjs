import {copyFileSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {spawnSync} from 'node:child_process'
import {join} from 'node:path'
import {tmpdir} from 'node:os'

function select(register,selection) {
    const [header,...data]=register.trimEnd().split('\n')
    const keys=header.split('\t')
    const requested=new Set(selection)
    const result=[]
    for (const line of data) {
        const cells=line.split('\t')
        if(cells.length!==keys.length)throw Error('Malformed register')
        const r=Object.fromEntries(keys.map((k,i)=>[k,cells[i]]))
        if(r.status!=='approved')continue
        if(selection.length && !requested.delete(r.number))continue
        if(!/^[A-Z]\.[1-9]\d*$/.test(r.number)||!/^[1-9]\d*$/.test(r.revision))throw Error('Identifier')
        const stem='CNNA_'+r.number.replace('.','')+'R'+r.revision+'_EN'
        if(r.source!==r.number+'/'+stem+'.tex'||r.pdf!==r.number+'/'+stem+'.pdf')throw Error('Filename '+stem)
        const engine=['E.1','E.2','Y.1','Z.1'].includes(r.number)?'pdflatex':'xelatex'
        result.push({stem,engine,source:r.source,hash:r.source_sha256})
    }
    if(requested.size || !result.length)throw Error('Invalid selection '+[...requested].join(', '))
    return result
}

function inspect(log) {
    const info=log.match(/Output written on main\.pdf \((\d+) pages?[,. )]/)
    if(!info || /Overfull \\[hv]box|Missing character:|^! |^LaTeX Error:|LaTeX Warning: (?:Reference|Citation|There were undefined|Label\(s\) may have changed)|multiply defined|undefined references|rerun to get|rerunfilecheck Warning/i.test(log))return 0
    return Number(info[1])
}

const hash=buf=>createHash('sha256').update(buf).digest('hex')
const selected=select(readFileSync(new URL('../SERIES.tsv',import.meta.url),'utf8'),process.argv.slice(2))
const output=mkdtempSync(join(tmpdir(),'cnna-typeset-'))
console.log(output)
for (const part of ['pdf','log','work'])mkdirSync(join(output,part))
const report=['pdf\tpages\tengine\tpdf_sha256\ttex_sha256']
for(const {stem,engine,source,hash:expected} of selected){
    const src=readFileSync(new URL('../'+source,import.meta.url))
    if(hash(src)!==expected)throw Error('Source digest '+stem)
    const cwd=join(output,'work',stem)
    mkdirSync(cwd)
    writeFileSync(join(cwd,'main.tex'),src)
    let pages=0
    for(let i=1;i<=5;i++){
        const run=spawnSync(engine,['-halt-on-error','-interaction=nonstopmode','-no-shell-escape','main.tex'],{cwd,encoding:'utf8',maxBuffer:16777216})
        writeFileSync(join(cwd,'run-'+i+'.txt'),(run.stdout||'')+(run.stderr||''))
        if(run.error)throw run.error
        if(run.status!==0)throw Error('Typesetting failed in '+cwd)
        if(i<3)continue
        pages=inspect(readFileSync(join(cwd,'main.log'),'utf8'))
        if(pages>0)break
    }
    if(!pages)throw Error('Inspect final warnings in '+cwd)
    const buf=readFileSync(join(cwd,'main.pdf'))
    if(buf.subarray(0,5).toString('ascii')!=='%PDF-')throw Error('PDF header '+stem)
    writeFileSync(join(output,'pdf',stem+'.pdf'),buf)
    copyFileSync(join(cwd,'main.log'),join(output,'log',stem+'.log'))
    report.push([stem+'.pdf',pages,engine,hash(buf),expected].join('\t'))
}
writeFileSync(join(output,'PDF.tsv'),report.join('\n')+'\n')
console.log(report.join('\n'))
