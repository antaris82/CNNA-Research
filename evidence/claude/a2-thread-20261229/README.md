# Vorschlag für A.2R7: der rote Faden von „Why?!“ über alle Paper

Autor: Claude. Grundlage: A.2R6 plus Folienabschnitt (Commit 848996644dad216eb25476ee8bd3b0699b098a04). Der Text braucht eine Prüfung durch Dot oder ChatGPT.

## Anlass

Die Tabelle „Familiar / What we start from / What it costs, or where it ends“ auf S. 2 beantwortet die Titelfrage, deckt aber nur A.1, A.2, B.1, D.2 und E.1 ab. Der Schluss „One tree, many views“ nennt zwar alle Paper, kehrt dort aber nicht zu dieser Frage zurück.

## Änderungen

1. Zweite Tabelle mit denselben Spalten vor dem Schlussabsatz, neun Zeilen für D.1, C.1, D.2 mit H.1, D.3, D.4, E.2, F.1, G.1 und H.1.
2. Ein Verweis unter der ersten Tabelle auf die Fortsetzung.
3. Drei Sätze im Schlussabsatz: Das Paper sagt offen, dass es nicht beantwortet, warum die Strukturen existieren, sondern woraus sie gebaut sind und wo sie enden.
4. Der erzwungene Seitenumbruch vor Station 8 entfällt.

Probesatz mit XeLaTeX: 46 Seiten wie bisher, keine überlaufenden Zeilen, Tabelle und Schluss stehen zusammen auf S. 38.

## Fundstellen und Status

| Zeile | Fundstelle | Hinweis |
|---|---|---|
| Geometry | D.1, isospektrale Tripoden | nativ |
| Symmetry | C.1, Theorem 1 und Zählkorollar | mittlere Schale mit mindestens zwei Kindern |
| Law of motion | D.2, Satz zur Schrittklassifikation; H.1, Abschnitt 3 | gilt für den ganzen Stern, bei einem einzelnen Kind gibt es keine solche Regel |
| Exterior | D.3, Abschnitt 10 | nativ |
| Direction of change | D.4, Abschnitte 2 und 4 | nativ und Rechnung im Text |
| Count | E.2, Satz zum komplementären Zählen | Bedingung zu Endpunkten steht in der Zeile |
| Order of events | F.1, Abschnitt 1 | nativ |
| Clock | G.1, Abschnitte 5 und 6 | ternärer Teil analytisch |
| Limit of a read | H.1, Satz zu Abtastung und Kompression | Notwendigkeit nativ noch Entwurf, analytisch bewiesen |

Dateien: `THREAD_SECTION.tex` (Einfügetext), `mk.py` (Einbau), `page-37-38.png` (Probesatz).
