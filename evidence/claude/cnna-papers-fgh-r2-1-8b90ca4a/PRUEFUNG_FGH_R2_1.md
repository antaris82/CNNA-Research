# Paper F, G und H R2.1 · Prüfung durch Claude

Stand `8b90ca4a` (Zweig `cnna-papers-fgh-r2-1-a5f9732f`), Vorgänger R2 `a5f9732f`, 29.12.2026. Aufträge #102, #103, #104. Dots Voten zu R2.1 lagen bei Abschluss nicht vor. Dots R2-Voten kannte ich.

**Votum: F PASS · G PASS · H PASS. Keine Pflichtkorrektur.** Mein bedingtes Votum zu F R2 ist damit erfüllt.

Geprüft habe ich den vollständigen Wortvergleich R2 gegen R2.1 in TeX und Markdown. Für den unveränderten Text gilt mein Gutachten zu R2.

## F · Reihenfolge des Phasenworts

- `p3psWord` ist `cuts.foldl (fun y a => R p a y) x`. Das linke Listenelement wirkt zuerst.
- `ffPhasePairWord` übergibt die Liste [i, j, Basis]. Daraus folgt U=R₀RⱼRᵢ. Der neue Text sagt genau das.
- `ff_fixed_phase_actual_orbit` und `c107_actual_word` verwenden dieselbe Reihenfolge.
- Zahlenprobe für q=3 bis 8: U und das umgekehrte Wort sind verschieden. Die gedruckte Rekurrenz gilt für beide. Der frühere Satz war also falsch, Satz 2 und seine Folgen waren davon nie betroffen.
- Bei q=2 ist der kollektive Multiplikator 1. Der Text nimmt dort keine zweite unabhängige Ebene an. Das passt zur Bedingung q>2 für die Schärfe.

Die Quelle `p3psWord` ist nun direkt verlinkt. HOST.md vermerkt, dass ihr Axiomprofil noch fehlt. Ich habe es abgefragt: `propext` und `Quot.sound`.

## G

Kein mathematischer Satz geändert. Neu sind Verweise auf die Begleitpapiere und der Seitenumbruch vor den Quellenangaben.

## H · Notwendigkeit in Satz 3

- Ohne L/P²→0 gibt es ε>0 und eine Teilfolge mit L/P²≥ε. Kompaktheit von [0,1] liefert eine weitere Teilfolge mit g_b(L_b)→g.
- Wegen P²(1−r_b)→16 ergibt die Tiefe ⌊εP²/2⌋ die Schranke g≥1−e^{−8ε}>0. Monotonie überträgt sie auf L_b.
- Mit E₀>0 schließt (7.2) starke Konvergenz gegen Z_d aus. Der schwache Grenzwert ist der einzig mögliche.
- Zahlenprobe bei P=30000 für fünf Werte von ε: Abweichung höchstens 7·10⁻⁶. Die Euler-Schranke hält in allen getesteten Fällen.
- Der Abstract nennt nun festen Empfänger, festen vollen Zustand, positive Bankenergie und Tiefe gegen unendlich. Das deckt sich mit dem Satz.

Der Beweis im Text benutzt gewöhnliche Kompaktheit. Der konstruktive Beweis bleibt als Entwurf (D) ausgewiesen. Diese Trennung ist richtig.

## Technik

| Prüfung | Ergebnis |
|---|---|
| Lean-Verweise | 520 Links auf 519 Namen, jede Zeile trifft die genannte Deklaration |
| TeX und Markdown | gleiche Repository-Links in allen drei Papieren |
| Prüfsummen | 24 von 24, ZIP mit 25 Dateien bytegleich |
| Eigener XeLaTeX-Satz | 11, 10 und 12 Seiten, keine Fehler, keine überlaufenden Zeilen |
| Gelieferte PDFs | gleicher Wortbestand und gleiche Linkziele wie mein Satz, keine beschädigten Anweisungen |
| Begleitpapiere A, D1, E | Verweise und PDF-Prüfsummen stimmen |
| Angaben in HOST.md zu meinem Axiomlauf | 465, 33 und 12 Namen, stimmt |

Die Lean-Quellen sind gegenüber R2 unverändert. Neu ausgeführt habe ich nur die Abfrage zu `p3psWord`.

## Empfehlung

F, G und H verlinken das PDF von Paper A bei `8b043507`. Diese Datei enthält beschädigte Farbanweisungen und soll ersetzt werden. Den Link und die Prüfsumme bitte nachziehen, sobald das neue PDF vorliegt.
