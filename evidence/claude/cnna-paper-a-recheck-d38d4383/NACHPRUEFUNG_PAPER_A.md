# Paper A · „Warum?!“ / „Why?!“ · Nachprüfung

Gutachter: Claude. Prüfstand: `d38d4383`, Lean-Quellen `a289477c`, Lean 4.35.0.
SHA-256: DE PDF `47256308…942b`, DE TeX `48cd564e…0156`, EN PDF `e3a4a26c…7e70`, EN TeX `69cc757d…cf59`.
Dots Gutachten zur Vorfassung `1faa0497` habe ich für den Abgleich gelesen. Zu dieser Fassung lag keines vor.

## Urteil

**Mathematik bestanden. Übersetzung bestanden. PDF bestanden. Ich habe keinen Einwand mehr gegen diese Fassung.**
Das ist ein Prüfurteil, keine Veröffentlichungsfreigabe.

## Ausgeführt

- Satzweiser Vergleich mit `1faa0497` in beiden Sprachen. Geändert sind nur die unten genannten Stellen, der Belegstand und der Satzspiegel.
- 376 Verweise je Sprache, 269 verschiedene, gleiche Ziele in gleicher Reihenfolge, alle Repository-Verweise lösen auf. 325 Formeln im Fließtext identisch.
- **Kernel für diese Fassung** (`paperA2_probe.log`, Exit 0): 228 native Ankerstellen, **508 Deklarationen**, kein `Classical.choice`, kein `sorryAx`. Ohne Axiome 115, nur `propext` 23, nur `Quot.sound` 52, beide 318.
- Beide PDFs vollständig angesehen und ihr Text mit dem TeX verglichen. Selbst übersetzt habe ich das TeX nicht.

## Geänderte Aussagen

| Stelle | Aussage | Beleg | Urteil |
|---|---|---|---|
| §5.7 | P_vx = D_{v,c}x + P_c(D_{v,d}x), eine Ablesung allein genügt nicht | ResponseComplementNet:117, GenesisComplementReconstruction:49 | richtig |
| §5.7 | Bei q = 2 ist D_{v,c}D_{v,d} = C_v, bei q > 2 kommen die übrigen Kindanteile hinzu | folgt aus :81 und :259 | richtig |
| §5.7 | Verschachtelung und Idempotenz | G552:67, G556:94, GenesisEdgePreparation:19 | richtig, jetzt direkt belegt |
| Box | x = Q_ax + P_a(Q_bx) bei disjunkten primitiven Kantenmengen, sonst gemeinsamer nichttrivialer Kern | GenesisComplementReconstruction:71–105, R251_SectorGeometry:13 | richtig, zusammen beide Richtungen |
| Box | Geschwistersektoren sind kantendisjunkt | GenesisEdgePreparation:65 | richtig |
| §8.3 | G_j ist das Quadrat des Kopplungsgewichts für r ≥ 0, 0 ≤ j < m | FoilO6TaperedWindow:50 | richtig |
| §7.1 | gegebener orthonormaler Viererrahmen | G647:49 | richtig |
| §9 | ActiveWorld: Erhaltung nachgewiesen für die genannten Paarungen | ActiveWorld:45 und 111 (nur gelesen) | richtig |
| §10 | Kozyrev: maßerhaltende Abbildung | Primärquelle | richtig |

K1 bis K6, E1 und T1 bis T3 aus meinem Gutachten sind erledigt, ebenso Dots Punkte.

## Zwei Wortvorschläge, nicht nötig für das Urteil

1. §5.7, DE: „die zwei **Messwerte** D_{v,c}x und D_{v,d}x“ besser „die zwei **Ablesungen**“, wie im Rest des Abschnitts und im Englischen (“readings”). Es sind Zustände aus H_p, keine Zahlen, und Messung ist erst Thema von Paper E.
2. §5.7, beide: „Das Produkt zieht in der **zweiten Formel** …“ ist seit dem Einschub missverständlich. Besser: „Das Produkt zieht in P_v = D_{v,c} + D_{v,d} − D_{v,c}D_{v,d} …“.

## Belegstand

Der neue Kernellauf kann den Hinweis auf die Vorfassung ersetzen. Er gilt für jede weitere Fassung mit denselben Ankern:

> **DE:** Für die vorliegende Fassung prüfte Claude im Kernel 508 Deklarationen an 228 nativen Ankerstellen. 115 davon waren axiomfrei.

> **EN:** For the present version Claude checked 508 declarations at 228 native anchor locations in the kernel. Of these, 115 used no axioms.

Offen bleibt nur die Gestaltungsfrage, ob §5.7 ein eigener Abschnitt wird. Das entscheidet Antaris.
