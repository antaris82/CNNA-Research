import {readFileSync} from "node:fs"
import {createHash} from "node:crypto"

const read = file => readFileSync(file,"utf8")
const bytes = file => readFileSync(file)
const digest = value => createHash("sha256").update(value).digest("hex")

// Read-only check from the repository root. No Lean execution.
const original = "evidence/chatgpt/cnna-papers-b-c-d78726ea/"
const review = "evidence/chatgpt/cnna-b-c-followup-c03ad27f/"
const src = "https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/"
function requireThat(ok,msg) {
    if (!ok) throw new Error(msg)
}
function lines(s) { return s.trimEnd().split("\n") }
const manifest = lines(read(original+"SHA256SUMS"))
requireThat(manifest.length===35,"manifest size")
for (const row of manifest) {
    const file = row.slice(66)
    requireThat(digest(bytes(original+file))===row.slice(0,64),file)
}
console.log("PASS | 35 original files")
const cache = new Map()
function spans(table,count) {
    const [header,...data]=lines(read(table))
    const columns=header.split("\t")
    requireThat(data.length===count,table)
    for (const row of data) {
        const cells=row.split("\t")
        const r=Object.fromEntries(columns.map((name,i)=>[name,cells[i]]))
        const f=r.path
        if (!cache.has(f)) {
            const file=bytes(f)
            cache.set(f,{sha:digest(file),lines:read(f).split("\n")})
        }
        const file=cache.get(f), i=Number(r.line), j=Number(r.end)
        requireThat(file.sha===r.sha256 && i>=1 && i<=j && j<=file.lines.length,f)
        const snippet=file.lines.slice(i-1,j).join("\n")
        requireThat(r.source===src+f+"#L"+i+"-L"+j,r.source)
        if (table===review+"sources.tsv") {
            requireThat(digest(snippet)===r.span_sha256,r.source)
        } else {
            requireThat(snippet.includes(r.name.split(".").at(-1)),r.name)
        }
    }
    console.log("PASS | "+count+" rows | "+table)
}
spans(original+"anchors.tsv",337)
spans(original+"comparison.tsv",59)
spans(original+"audit/revision-sources.tsv",47)
requireThat(cache.size===173,"original source files")
spans(review+"sources.tsv",47)

// This parser accepts only the line-preserving changes in editorial.patch.
const expected={
    "CNNA_Paper_B_EN.tex": "6ae891f11ece27053973d1379a2e4f18f72757525cc8257a54c73037195fca87",
    "CNNA_Paper_C_EN.tex": "15a474c68e8ef522d93d1d28259053fe36f99cfd1764cf5a594d6255895eafcf"
}
const chunks=read(review+"editorial.patch").split("diff --git ").slice(1)
requireThat(chunks.length===2,"paper count")
let total=0
for (const chunk of chunks) {
    const parts=chunk.split("\n")
    requireThat(parts.pop()==="","patch newline")
    const [pair,minus,plus,...body]=parts
    const name=minus.slice(6+original.length)
    const path=original+name
    requireThat(Object.hasOwn(expected,name) && pair==="a/"+path+" b/"+path &&
                minus==="--- a/"+path && plus==="+++ b/"+path,name)
    const input=read(path).split("\n")
    const output=[...input]
    let k=0, last=0
    while (k<body.length) {
        const h=/^@@ -(\d+),(\d+) \+(\d+),(\d+) @@$/.exec(body[k++])
        requireThat(h && h[1]===h[3] && h[2]===h[4] && Number(h[1])>last,"hunk")
        let i=Number(h[1])-1, j=i
        last=i+Number(h[2])
        while (k<body.length && !body[k].startsWith("@@")) {
            const line=body[k++], mark=line[0], text=line.slice(1)
            requireThat([" ","-","+"].includes(mark),"diff marker")
            if (mark!=="+") requireThat(input[i++]===text,"context "+i)
            if (mark!=="-") output[j++]=text
            if (mark==="+") total++
        }
        requireThat(i===last && j===last,"hunk size")
    }
    requireThat(digest(output.join("\n"))===expected[name],"target hash "+name)
    delete expected[name]
}
requireThat(Object.keys(expected).length===0 && total===7,"edit count")
console.log("PASS | editorial.patch | B and C | 7 lines | both target hashes")
