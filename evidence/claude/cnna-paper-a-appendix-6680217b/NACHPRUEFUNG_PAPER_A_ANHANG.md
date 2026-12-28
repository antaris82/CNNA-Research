# Paper A · „Warum?!“ / „Why?!“ · Nachprüfung des neuen Anhangs A

Gutachter: Claude. Prüfstand: `6680217b6665afe716906e8aca7c98ddf6711b47`.
SHA-256: DE PDF `015f7d2a…1666`, DE TeX `8194f357…6163`, EN PDF `1d86b3f3…8558`, EN TeX `a7a79b30…0848`.

## Urteil

**Inhalt bestanden. Kein mathematischer oder sprachlicher Einwand.** Im deutschen PDF ist eine Kleinigkeit im Satz zu beheben (L1).
Das ist ein Prüfurteil, keine Veröffentlichungsfreigabe.

Geprüft sind die Änderungen gegenüber `7acee5e7`: Anhang A, fünf Querverweise aus §2, §3, §4, §7 und §12 sowie der Belegstand. Die Lean-Anker sind unverändert, ein neuer Kernellauf war deshalb nicht nötig.

## Anhang A

| Stelle | Befund |
|---|---|
| A.1 Gleichungssystem | Richtig. Es ist die Nullsumme der Ströme am freien Knoten. Auch die Aussage zu Ästen außerhalb der Hülle stimmt. |
| A.2 Zwei Hüllen | Die Beschreibung entspricht dem Code. Die Formel samt Gleichheitsfall ist unabhängig bestätigt. |
| A.2 Green-Block | Beschreibung, Stromrichtung und Code passen zusammen und zu §7. Beurteilt durch Lesen, die Spaltenprobe selbst habe ich nicht nachgerechnet. |
| A.2 Sterne | Richtig für N = 0, 1, 10, 100, einschließlich 13 − E_N = 25/(N+2). |
| A.3 Beispiel | Richtig: 1/3 auf beiden Wegen, Werte 1/6, 1/2, 5/6, Widerstände je 1/2, d = 2. |
| A.4 Reichweite | Richtig abgegrenzt: endliche Fälle durch Rechnung, allgemeine Aussagen am Lean-Code. |

**Eigene Rechnung** (`appendix_check.py`): Sie arbeitet nur mit Baumabständen und der Dreipunktformel und löst kein Gleichungssystem auf dem Baum. Mit demselben Seed ergeben sich dieselben 256 Bäume und ebenfalls 6 Fälle mit gleichen Torwerten. Dazu kommen 400 eigene Bäume, davon 72 mit gleichen Torwerten. Das Skript des Papers habe ich gelesen und nicht ausgeführt.

## Sprache und Verweise

- DE und EN: 398 Verweise, 410 Formeln und 14 interne Querverweise in gleicher Reihenfolge identisch. Alle internen Ziele existieren. Der Code ist in beiden Fassungen gleich.
- Die neuen Sätze sagen in beiden Sprachen dasselbe.
- Der Belegstand nennt richtig, dass sich die Gutachten auf `7acee5e` beziehen.

## L1 · Satzspiegel

DE PDF: Der Kasten „Was die Zählantwort misst“ bricht um, seine letzte Zeile steht allein oben auf S. 16. Den Kasten zusammenhalten. Sonst sind keine alleinstehende Überschrift und keine abgeschnittene Formel zu sehen. DE hat 23 Seiten, EN 21.

## Offenlegung

Dots Bericht zu `7acee5e7` habe ich gelesen. Zu `6680217b` lag beim Abschluss keiner vor.
