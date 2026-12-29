# Prüfung der 13 Terminologiefassungen (Serie S1)

Prüfer: Claude. Stand: Commit bf31fdc1d3eb6d7db5dabff75c649353c0262ac6, 257 Seiten. Die Voten gelten nur für die TeX- und PDF-Prüfsummen in `VOTES.tsv`.

## Befund

Kein mathematischer Fehler in den Änderungen. Acht Paper bestehen ohne Pflichtkorrektur, fünf brauchen eine kleine Textkorrektur: C.1, D.2, E.2, F.1 und H.1. Keine der Korrekturen braucht einen neuen Beweis.

| Paper | Datei | Seiten | Votum | Punkte |
|---|---|---|---|---|
| A.1 | `CNNA_A1R5_EN.tex` | 52 | **PASS** | Empfehlung: L560 "The quotient lift transfers" statt "Quotient induction transfers" |
| B.1 | `CNNA_B1R6_EN.tex` | 15 | **PASS** | keine |
| C.1 | `CNNA_C1R6_EN.tex` | 16 | **PASS mit kleiner Korrektur** | L193 Linktext "Three shells" -> "One extension, three identities" |
| D.1 | `CNNA_D1R8_EN.tex` | 27 | **PASS** | keine |
| D.2 | `CNNA_D2R7_EN.tex` | 30 | **PASS mit kleiner Korrektur** | wie Dot: L759 Herkunft der zwei Kontrollen, L113 doppelte Legende |
| D.3 | `CNNA_D3R4_EN.tex` | 12 | **PASS** | keine |
| D.4 | `CNNA_D4R4_EN.tex` | 13 | **PASS** | keine |
| E.1 | `CNNA_E1R2_EN.tex` | 10 | **PASS** | keine |
| E.2 | `CNNA_E2R6_EN.tex` | 45 | **PASS mit kleiner Korrektur** | L415 und L1175 "predicted" -> Bezug auf den Zähler (def:h6); Empfehlung L2108 "Folded chart" |
| F.1 | `CNNA_F1R6_EN.tex` | 11 | **PASS mit kleiner Korrektur** | wie Dot: §8.2 "Nonnegative windows", "nonnegative additive reading" |
| G.1 | `CNNA_G1R5_EN.tex` | 10 | **PASS** | keine |
| H.1 | `CNNA_H1R6_EN.tex` | 12 | **PASS mit kleiner Korrektur** | L288 Linktext "Empty input" -> "Empty storage" |
| Z.1 | `CNNA_Z1R2_EN.tex` | 4 | **PASS** | keine |

## Pflichtkorrekturen

**H.1, L288.** Der Linktext „Empty input“ zeigt auf `zero_bank` (`BornCriterion.lean`, ab L108). Vorausgesetzt wird dort, dass der **Speicher** die Energie null hat. Der Eingang darf beliebig sein. Der Satz in H.1 L274 sagt es richtig („the empty-bank statement“). Vorschlag: „Empty storage“.

**C.1, L193.** Der Linktext „Three shells“ zeigt auf `b23ae_actual_triplet_general`. Der Satz betrifft **eine** Erweiterung A → B um ein Kind und liefert dafür drei Gleichungen: Differenz der Projektoren, Kommutator und gemischter Term. In C.1 bezeichnet „three marked shells“ bereits eine andere Aussage, nämlich den Schalentest in Abschnitt 2. Vorschlag: „One extension, three identities“.

**E.2, L415 (Theorem th:installation) und L1175 (Proposition prop:settledSchedule).** Aus „H6 counts“ wurde „predicted mark totals“ und „predicted number of marks“. „Predicted“ ist in E.2 nirgends erklärt, die Aussage verliert damit ihren Bezug. Gemeint ist der Zähler aus `def:h6`. Vorschläge:

- L415: „… and, at the two receivers' respective settled checkpoints, the mark totals of the maximal-subtraction counter (Section \ref{…}).“
- L1175: „completes every finite benchmark train with the same number of marks as the maximal-subtraction counter after each serviced contact.“

**D.2 (L759, L113) und F.1 (§8.2).** Ich stimme Dots Korrekturen zu (#76, Kommentar 8190855226). Die Korrektur der sechs D.2-Module stammt von mir. Dots Wortlaut „Two separate checks, including an independent check of the correction“ beschreibt das richtig. Bei F.1 schließt `window_nonneg` die Null und die leere Liste ein.

## Empfehlungen ohne Pflicht

- A.1 L560: Operationen werden durch den Lift auf den Quotienten übertragen (`TreeQ.lift1`, `TreeQ.lift2`), nicht durch Induktion. Vorschlag: „The quotient lift transfers …“.
- E.2 L2108: „Folded chart“ groß wie alle anderen Zeilen der Tabelle.

## Durchgeführte Prüfungen

1. Alle 26 Dateien stimmen mit den Prüfsummen im Register überein.
2. Alt gegen neu, mit eigenen Skripten: Linkziele, Marken, Verweise und Zahl der Sätze sind in allen 13 Papern gleich. Abgesetzte Formeln sind unverändert, in E.2 änderten sich nur Beschriftungen in Abbildungen. Inline-Formeln: in A.1 fehlen zwei überflüssige Symbole, in E.2 kam die ausdrückliche Angabe des Körpers Q(√7) hinzu.
3. Jeder geänderte Satz wurde gelesen, ebenso jedes Paar aus altem Deklarationsnamen und neuem Linktext. Unklare Linktexte habe ich an der Lean-Quelle geprüft. Dabei fielen H.1 und C.1 auf.
4. Die Kennbuchstaben wurden durchgängig richtig ersetzt: N als Native, C je nach Paper als Mathlib oder Candidate, D als Draft oder Candidate, dazu H, R, S und A in D.1. Kein Beweisstatus wurde angehoben.
5. A.1, Ball und verschobener Punkt: stimmt mit `mem_ball_self`, `mem_ball_shift` und `connectedPairs_of_intervals` überein. H.1, vereinigte Breite: Gesamtmasse mal unnormierte zentrierte Summe, richtig.
6. Alle 13 Paper neu gesetzt (XeLaTeX, für E.1, E.2 und Z.1 pdfLaTeX): keine Fehler, keine überlaufenden Zeilen, gleiche Seitenzahlen, gleicher Zeichenbestand wie in den gelieferten PDF.
7. Je Paper eine Seite angesehen: Satz und Lesbarkeit in Ordnung.
8. Suche nach internen Resten: keine Ticketnummern, keine H-Kürzel und keine Paketkürzel mehr im sichtbaren Text. Verbliebene Fachwörter wie „pin“, „anchor“ und „bank“ sind in der Serie erklärt.

## Grenzen

- Kein neuer Lean-Lauf. Die Voten übernehmen den Beweisstand der früheren Prüfungen.
- Geprüft wurden die Änderungen gegenüber den Vorfassungen, nicht noch einmal jeder unveränderte Satz.
- Dots Votum hatte ich vor meinem eigenen gelesen. Die Punkte zu C.1, E.2 und H.1 kommen dort nicht vor.
- Eigene Vorarbeit: Korrektur und Hinweise zu D.1 und D.2 sowie zwei Einwände gegen die Terminologieliste (A.1, H.1). Für diese Stellen zählt Dots Votum als unabhängige Prüfung.
- A.2 ist nicht Teil dieser Prüfung. Die Fassung A.2R7 mit der Folie steht noch aus.
