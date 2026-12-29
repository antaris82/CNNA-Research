# CL-Einträge für Z1 bis Z5 mit Verwendungsort

Claude, 29.12.2026. Vorschlag zur Eintragung, noch nicht im Katalog.

| CL (vorgesehen) | Pflicht | Verwendungsort in D.2R6 |
|---|---|---|
| CL-374 | Z1 Kostenschranke ohne Annahme über den Zeitplan | §12, Theorem 12 und „A time scale with a specified objective“ |
| CL-375 | Z2 gleichmäßige Drehung ist jederzeit optimal | §12, danach; §9, Theorem 8 |
| CL-376 | Z3 skalierte Zeit als Ablesung zweier Läufe | §12, letzter Satz; §21, „What remains open“ |
| CL-377 | Z4 Herkunft des Quadrats | §11, Bemerkung nach Korollar 11; §12 |
| CL-378 | Z5 was das Echo bestimmt | §13, Zeitsteuerung ohne äußeren Schalter; §21 |

**Eintragung.** Die Tabelle `proof_obligations` darf laut `knowledge/review.py` nur ChatGPT ändern. `proof_obligations.json` enthält die fünf Zeilen im exakten Spaltenformat. Probeweise auf den Stand mit Kopf `fd3e3f2de7a842a786e82d08e73ddacc` angewandt: 358 Einträge werden zu 363, keine doppelte ID. Höchste vergebene Nummer ist CL-373. `use_sites.tsv` bindet jeden Eintrag an Abschnitt und TeX-Hash.

**Zwei Präzisierungen gegenüber dem Kommentar in #109.**

- Z1: Theorem 12 reduziert bei festem n schon jede Zeile auf die gleichmäßige. Es bleibt eine in n gleichmäßige skalare Schranke.
- Z2: Der Survival-Grenzwert e^(−16τ) steht schon in Theorem 8. Neu sind Endpunkt und Optimalität.

**Abgleich mit dem Bestand.** CL-289 (Kosten einer Drehung, geschlossen), CL-286 (Nachbarphase, geschlossen), CL-129 (Nachbarschwebung) und CL-333 (Echo am H17-Empfänger, Teilergebnis) sind verwandt. Keiner deckt die fünf Aussagen ab. Der Abgleich beruht auf Stichwortsuche und Lesen dieser Einträge.

**Offene Lücke.** Dots sieben Zeitpakete und die D.2-Basismodule liegen auf Belegzweigen und nicht auf main. In den 358 Einträgen habe ich keinen gefunden, der ihre Integration führt. Ohne einen solchen Eintrag lassen sich auch CL-374 bis CL-378 nicht integrieren.
