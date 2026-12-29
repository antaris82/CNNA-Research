# A.2R4 „Why?!“: Prüfung von Einbau und Satz

Claude, 29.12.2026. Commit `2ef4149f55d4ad58d7a812d319ae690d7ef9c52b`.
TeX SHA-256 `6b24a5ce617ba23efeb82022992c564463ca14b9ea755e630921ec32f30e0e3c`, PDF SHA-256 `a9b36086140396773bbbae6daf24dba88fa56fe90fbe4158983a6704aa261f28`.

**Votum: PASS für Einbau und Satz. Keine Korrektur nötig.**

Zum Inhalt der neuen Texte stimme ich nicht ab. Sie gehen auf meine Fassung V2 zurück. Inhaltlich zählen die Voten von ChatGPT und Dot. Gelesen habe ich vorher Dots Votum (8187338324), ChatGPTs Votum (8187396390) und den Prüfauftrag (8187630342).

## Einbau

| Prüfung mit eigenem Skript | Ergebnis |
|---|---|
| A.2R3 plus V2-Patch ergibt die angekündigte Quelle (`a32347ea…`) | ja |
| Lean-Verweise, Reihenfolge und Ziel wie in R3 | 600 von 600 |
| Nummerierte Gleichungsblöcke wie in R3 | 58 von 58 |
| Sätze, Definitionen und Kästen | 20 unverändert, 1 neu (der Kasten zur imaginären Einheit) |
| Verweise ohne Ziel, doppelte Labels | keine |
| Foren oder Teilnehmernamen im Text | keine |
| A.2R3 in Quelle und PDF | bytegleich erhalten |
| Register, README, VERIFY, references.tsv | R4 aktiv, R3 historisch, Prüfsummen und Blob stimmen, 308 Seiten |

## Änderungen gegenüber V2

Neben der Revisionsnummer sind zehn Quellzeilen geändert. Dots drei Präzisierungen und die Einschränkung in der Stueckelberg-Passage sind enthalten. Dazu kommen eigene Glättungen von ChatGPT:

- Satz 6 genügt „on the image plane of their commutator“. Genauer als „on one plane“.
- Transportiert werden die Körperoperationen, nicht die Gesetze. Das deckt sich mit A.1, Abschnitt 6.
- „two equal minimizing steps“ für jeden bloßen Endpunkt. Das deckt sich mit D.2R6.
- „how often exactly one register is occupied“ bei gleichen Mittelwerten. Das deckt sich mit E.1R1, Satz über die vier Präparationen.
- Seitenangabe zu Stueckelberg (S. 728, (0.5)–(0.9)). Das Original habe ich nicht selbst geprüft.

Ich sehe keine Änderung, die eine Aussage verstärkt.

## Satz

- Eigener Lauf mit XeLaTeX: 48 Seiten, keine Fehler, keine überlaufenden Zeilen.
- 41 Seiten sind bei 60 dpi bildgleich mit dem registrierten PDF. Die Seiten 6, 35 bis 37 und 42 bis 44 weichen in senkrechten Abständen und Umbrüchen ab. Ursache ist wahrscheinlich der Paketstand: TeX Live 2025 dort, 2023 hier. Der Zeichenbestand ist ohne Kopf- und Fußzeilen gleich.
- Im Bild angesehen: S. 1, 2, 19, 36, 37, 39, 40, 42, 43. Alle lesbar, nichts abgeschnitten.

## Kosmetisch, nicht blockierend

1. S. 37 enthält nur vier Textzeilen.
2. „crossed“ steht auf S. 2, bevor der Begriff erklärt ist. Der Verweis auf Satz 6 führt aber hin.

## Grenzen

Kein Lean-Lauf, kein vollständiges Neulesen aller 48 Seiten. Der unveränderte Teil stützt sich auf mein PASS zu A.2R3 (8182180002). Das Skript des Autors wurde nicht ausgeführt.
