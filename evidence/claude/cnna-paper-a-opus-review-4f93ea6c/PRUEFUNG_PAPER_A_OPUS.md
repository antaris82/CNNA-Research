# Paper A · Prüffassung `4f93ea6c` und die Brücken F0 → A → E

Gutachter: Claude. Prüfstand: `4f93ea6cf157eae459100e2489c6cd4b7f483655`, Lean-Quellen `a289477c`, Lean 4.35.0.
SHA-256: DE PDF `ef0a5ec8…00e4`, DE TeX `33e9141a…d588`, EN PDF `f6effb3f…06c2`, EN TeX `619a518d…0063`.
Zu dieser Fassung lag kein Gutachten von Dot vor.

## Urteil

**Bestanden, kein inhaltlicher Einwand.** Meine früheren Punkte V1 bis V4 sind behoben, V5 bis auf den Belegstand (B1). Prüfurteil, keine Veröffentlichungsfreigabe.
**Die Brücke A → E stimmt und ist jetzt als ein Satz in Lean geprüft.** Sie gehört in beide Papers. Zusätzlich empfehle ich, die schon bewiesene Klassifikation der Drehordnung aufzunehmen (E2).

## Antworten auf die Prüffragen

**1. Satz 5 und §6.4.** Richtig.

| Aussage im Text | Lean | Befund |
|---|---|---|
| Eigenstufen 0, λ, 1 von A = PQP | `r249C_path_decomposition`, R249C:363 | stimmt |
| Drei Lagen eines Haar-Blocks | `r249C_block_below`, `_ancestor`, `_disjoint` | stimmt |
| m_π = Σ q^{i−k}E_i | `r249Eta`, R249_AncestorInvariance:25 | stimmt, auch die Einheitsnorm von E_i (nachgerechnet) |
| Rang-eins-Formel auf im P | `r249C_path_rank_one` | stimmt |
| Winkelformel für alle k | `r249C_lambda_closed` | stimmt. Mit meiner Formel und der Widerstandsrekursion verträglich |
| C² = −λ(1−λ) auf V | `r252_C_from_J`, `r252_J_square` | richtige Folgerung |

**2. §9.2.** Richtig. Definition von Γ_n, Vorzeichen σ, Grenzwert und Positivität entsprechen `corr`, `rate`, `Law` und `denom_positive`. Die Grenzdichte habe ich an zwölf Parameterpaaren je Vorzeichen numerisch bestätigt. t ist nur Normierung, die Verwechslung mit der Dichte ist beseitigt.

**3. DE/EN.** 422 Verweise, 496 Formeln und 16 Querverweise in gleicher Reihenfolge identisch. Alle neuen Sätze habe ich in beiden Sprachen verglichen, keine Abweichung bei Voraussetzungen, Quantoren oder Beweisstatus. Der unveränderte Text war schon geprüft.

**4. Kernellauf über alle Anker (stand noch aus).** `PaperA7Probe.lean`, Exit 0: **268 native Ankerbereiche, 582 Deklarationen**, kein `Classical.choice`, kein `sorryAx`. Ohne Axiome 118, nur `propext` 23, nur `Quot.sound` 58, beide 383. Dass die Zahl 118 gleich bleibt, ist in Ordnung: Alle 48 gegenüber der E1-Probe hinzugekommenen Deklarationen benutzen `Quot.sound`, 42 davon auch `propext`. Keine ist weggefallen, kein Profil hat sich geändert. Das ist ein Axiomlauf auf dem gebauten Bestand, kein neuer Vollbau.

## Zu ändern vor einer Veröffentlichung

- **B1 · Belegstand in §12:** 559/259 durch den Lauf der vorliegenden Fassung ersetzen (582/268).
- **B2 · Titelzeile:** „Opus-Prüffassung“ / „Opus Review Draft“ entfernen.
- **B3 · Satz, optional:** DE S. 11/12: Der Seitenumbruch trennt „Dann gilt auf H_p“ von der Formel in Satz 5.

## Brücke A → E

Das externe Gutachten vermutet: Die in Paper E gesetzte Drehung mit c = −3/4, s = √7/4 folgt aus Satz 5 für (q,r,k) = (2,3,1). **Das stimmt.** Mein Prüflemma `bridge_A_to_E` (`BridgeAE.lean`, Exit 0, nur `propext` und `Quot.sound`) sagt genau:

> Für die beiden Sektoren aus Satz 5 mit q = 2, r = 3 und einem Kindschritt wirkt das n-fache Produkt der Spiegelungen (2P−I)(2Q−I) auf der Bildebene von [P,Q] genau als die Zählerphase aus Paper E.

Die Bausteine lagen schon im Bestand: `ff_foil_adjacent_actual_iterate` und `phase_power`, dazu `phase_actual_read` für die Auslesung. Im Text von E steht der Zusammenhang nicht, dort heißt es „a specified rotation“.

Vorschlag für Paper A, Ende von §6.4:

> Das Produkt der Spiegelungen \((2P-I)(2Q-I)\) dreht \(V\) um einen Winkel mit Kosinus \(2\lambda_\pi-1\) und Sinusbetrag \(2\sqrt{\lambda_\pi(1-\lambda_\pi)}\). Für \((2,3,1)\) sind das \(-3/4\) und \(\sqrt7/4\). Mit dieser Drehung arbeitet der Zähler in Paper E.

> The product of the reflections \((2P-I)(2Q-I)\) rotates \(V\) by an angle with cosine \(2\lambda_\pi-1\) and absolute sine \(2\sqrt{\lambda_\pi(1-\lambda_\pi)}\). For \((2,3,1)\) these are \(-3/4\) and \(\sqrt7/4\). The counter in Paper E uses this rotation.

Vorschlag für Paper E bei (2.2):

> This is the product of two sector reflections on Ω with widths two and three, one child step apart (Paper A, Theorem 5).

**Reichweite:** Damit ist die Drehung kein freier Parameter mehr. Komplementäre Dosen, Preise, Startwerte und die maximale Subtraktion bleiben Modellannahmen von E. „Genau eine Marke“ folgt aus diesen Annahmen und der Arithmetik. Ω liefert, dass später kein Gleichstand auftritt, und die Reihenfolge der Marken.

## Ordnung der Drehung: im Bestand schon vollständig klassifiziert

Das externe Gutachten bemerkt: Für k = 1 hat die Drehung immer unendliche Ordnung, für (2,6,2) die Ordnung 3. **Beides stimmt, und Lean weiß mehr.** `r251_ordered_cross_cases` (R251_SectorPeriods:136) sagt für alle gekreuzten Sektorpaare: Entweder liegt der Ausnahmefall q = 2, r = 6, k = 2 vor, oder das Produkt der beiden Spiegelungen hat auf H_p keine positive Periode. Im Ausnahmefall ist die genaue Periode auf ganz H_p sechs. Auf der Bildebene sind es drei Schritte (`r240_senary_depth_two_three_steps`), die übrigen Richtungen mit Vorzeichenwechsel verdoppeln sie.

Ein eigener exakter Suchlauf (q < 60, r < 400, k < 9) findet ebenfalls nur (2,6,2). **E2, empfohlen:** Dieser Satz gehört nach Satz 5. Er gilt für alle Reduktionen und ist genau ein Gesetz der zweiten Stufe der Leitthese.

> Das Produkt der beiden Spiegelungen hat für alle zulässigen \((q,r,k)\) auf \(H_p\) keine endliche Periode, mit genau einer Ausnahme: \((2,6,2)\). Dort ist die Periode sechs.

> For all admissible \((q,r,k)\), the product of the two reflections has no finite period on \(H_p\), with exactly one exception: \((2,6,2)\). There the period is six.

## F0 → A

- **Inhaltlich richtig:** Nullsummenvektoren bleiben beim Auffüllen mit null verträglich, gleichverteilte nicht. Das ist der Grund für den Winkel in Satz 5. Als ein bis zwei erklärende Sätze lohnend.
- **Gleiche Arithmetik, der geforderte Nachweis:** F0 (`402f8eb9`) nennt Lean 4.28.0, A nutzt 4.35.0. Von 57 Lean-Dateien unter `Foundation` im CNNA-Stand sind 44 bytegleich mit F0. 5 sind geändert: vier nur durch Zusätze, bei einer (`OmegaFiniteSupport`) wurde ein Beweis umgeschrieben. 8 sind im CNNA-Stand zusätzlich oder liegen dort unter anderem Pfad. Das ist ein Dateivergleich, kein Neubau von F0.

## Zur Leitthese

Die Dreiteilung (ohne Wahl der Breite, für alle Reduktionen, für eine bestimmte Auswahl) steht jetzt in §1. Ich halte sie für richtig und für den besten Schutz gegen die Frage, was von Ω kommt und was von der Auswahl. Das Paper sollte zusammenbleiben.

## Offenlegung

Das externe Gutachten stammt von einer Claude-Instanz ohne Repository-Zugriff, also aus derselben Modellfamilie. Die Idee der Brücke A → E stammt von dort, das Prüflemma und die Textvorschläge sind von mir. Beides braucht Dots Prüfung.
