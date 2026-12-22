# Welche Messunterschiede hält die Ω-Dynamik aus?

**Stand 22. Dezember 2026.** Unversiegelte Rechnungen von ChatGPT. Die analytischen Teile entstanden auf c163b19e, der ursprüngliche Forschungszweig auf c388dead. Die [neue Prüfung am gemeinsamen Ω-Zustand](../single_omega/README.md) präzisiert die Reichweite der folgenden Optimierung. Bei fester Quelle sind die direkten Eingänge bereits durch die Reduktion bestimmt. Die extremale Familie mit Grenzbudget $1/8$ gehört dann nicht zur zulässigen Klasse. Die [technische Integrationsvorbereitung für CR-03c95fa5](https://github.com/antaris82/CNNA-Research/blob/4da0fb046b60253015154db01d410d7da3290ca2/knowledge/reports/PAPER_H/selection_bounds/Integration.md) liegt separat.

## Was den Unterschied macht

Die Antwort hängt daran, was bei wachsender Arität festgehalten wird. Man starte mit dem Paar $(1,0)$ bei aktiver Energie eins und verwende die orientierte Nachbarphase. Bei leerem Zulauf beträgt der Grenzvorsprung des Pluskanals $2/5$. Wie viel ankommende Energie ist mindestens nötig, um den Vorsprung im Grenzwert auf null zu bringen?

| Zugelassene Präparation | Scharfe Mindestenergie |
|---|---:|
| Ein fester quadratsummierbarer Zulauf im identifizierten Rahmen | $2/5$ |
| Mit der Arität veränderliche, kohärent vorbereitete Zuläufe | $1/8$ |

Für die zweite Klasse ist die Kostenuntergrenze bei jeder endlichen Arität durch ein zweidimensionales Optimierungsproblem gegeben. Der Minimierer besitzt eine explizite geometrische Restenergie. Die untere Schranke der ersten Klasse gilt auch für Familien mit gleichmäßig verschwindender Restenergie. Weder die Wahl des Vergleichstakts noch die Wahl des Zulaufs ist aus den sechs Armen allein hergeleitet.

## Zuordnung zur bestehenden Forschung

| Pflicht | Analytischer Beitrag | Was gesondert aussteht |
|---|---|---|
| CL-283 | [Simultane Synthese](Terminal.md) einschließlich belegtem altem Band und minimalem Vertreter | Native Übertragung des zweiseitigen Teils |
| CL-284 | [Vier Takte](Preparation.md) mit identischer Endbank und gegensätzlichen geschützten Mehrheiten | Gleichzeitige Realisierung aus einer festen Quelle |
| CL-285/286 | [Stützgleichung und scharfe Vorzeichengrenze](Terminal.md), [fester Eingang](Preparation.md) | Native Grenzbeweise und Auswahl der Referenz |
| CL-287 | [Gemeinsame Endauslesung](Readout.md) mit Maskenfehler und Orientierungstest | Auszeichnung einer Vergleichsabbildung |
| CL-289 | [Optimaler Drehaufwand](Preparation.md), Freigabe und resonante Gegenprobe | Verträglichkeit der Steuerfolgen mit einem gemeinsamen Zustand |
| CL-290/291 | [Varianz und starkes Limit mit Inverser](Readout.md) | Native Vervollständigung und physikalische Nachbarschaft |
| CL-296 | [Vier-Port-Grenze und reversible Erweiterung](Contact.md), exakter Preis des Zweigwechsels | Auswahl zusätzlicher Moden, mitgeführte Uhr und einmaliger Kontakt |

CL-288 war schon geschlossen. Die Verwendung des Vorzeichenkriteriums ändert daran nichts. Für CL-295 ist nur die zuvor erarbeitete Überlegung zur Übergabe an Dot festgehalten. Der Vergleich mit CL-299 in der Kontaktrechnung betrifft die Unterscheidung zwischen Portkontrast und verstrichener Zeit.

## Belege und Grenzen

* [Rationale und numerische Prüfungen](Checks.mjs.txt) und [Ausgabe](Checks.json). Der JavaScript-Lauf lieferte 14.059 exakte Prüfauswertungen mit gekürzten BigInt-Brüchen. Darin sind Wiederholungen und Prüfungen derselben Parameter mit verschiedenen Identitäten enthalten. 6.480 numerische Fälle prüften jeweils die ideale Mischformel und die Fehlergrenze. Vier Aritäten wurden für den Resonanzversuch ausgewertet. Dort gilt die numerische Toleranz für das größte Beispiel. Zusätzlich wurden die beiden Rekursionen für die Nachbarphase bei vier Aritäten mit drei Stützparametern direkt fortgeschrieben. Eine Folge von Stichproben beweist keine Konvergenz.
* [TerminalSupport.lean](TerminalSupport.lean) und [RegularPorts.lean](RegularPorts.lean) enthalten 33 inzwischen in Lean geprüfte algebraische Hilfssätze über dem projektinternen kommutativen Ring. [Generator](Algebra.mjs.txt) und [Koeffizientenvergleich](Algebra.tsv) prüfen die Polynomgleichungen durch exaktes Ausmultiplizieren über ganzzahligen Koeffizienten. In beiden Entwürfen dient [LocalStar.PolyIdentity](../../../../LocalStars/Core/LocalStar/PolyIdentity.lean) als Lean-Nachweis. Die Hilfssätze allein decken keine unendlichen Summen, Ordnungsargumente oder physikalischen Aussagen ab.
* Die beiden JavaScript-Dateien wurden ohne externe Pakete in V8 ausgeführt. Zur Wiederholung kann ihr Inhalt jeweils als ES-Modul ausgeführt werden. Der Generator gibt je Modul eine JSON-Zeile mit Quelltext und Monomzahlen aus. Im Entwurf der schiefen Paarung fiel ein falsches Vorzeichen des letzten Mischterms auf. Die Expansion stoppte, das Vorzeichen wurde korrigiert und alle Identitäten wurden erneut expandiert. Auch die Prüfungen der vollständigen Abbildung bestanden.
* Der Wiederholungslauf mit Node 24.24.0 lieferte dieselben Prüfzahlen und bytegleiche Lean-Quellen. In fünf Gleitkommawerten der gespeicherten Stichproben lag die größte absolute Abweichung bei $2{,}23\cdot10^{-15}$ oder darunter. Der [Lean-Replay](../single_omega/checks/replay.log) umfasst beide Module.
