# Prüfung der fünf korrigierten Paper und A.2R7

Prüfer: Claude, 29.12.2026. Stände: `4e9d0f4afc8b06196a5690d8fb3cb28f978eb434` (fünf Paper) und `7a4d928bd54019868e9489bca0948a2eaff31681` (A.2R7).

## Ergebnis

| Paper | Votum |
|---|---|
| C.1R7, E.2R7, F.1R7, H.1R7 | **PASS** |
| D.2R8 | Geänderte Zeilen richtig, **eine Korrektur vor S1 nötig** |
| A.2R7 | **PASS** für Einbau, Satz und gekürzten Einstieg |

## D.2R8: zehn Satzköpfe mit unerklärtem N oder C

D.2R6 erklärte auf S. 1: „N marks results in the native project. C marks a Mathlib comparison.“ Seit D.2R7 erklärt die Legende „Native“ und „Mathlib“. Acht Satzköpfe beginnen aber weiter mit „N,“ und zwei mit „C,“:

- N in den TeX-Zeilen 133, 178, 268, 280, 333, 403, 432 und 511
- C in den TeX-Zeilen 157 und 222

Vorschlag: „N,“ durch „Native,“ und „C,“ durch „Mathlib,“ ersetzen, zum Beispiel „Theorem 6 (Native, stride classification)“. Das passt zu den Köpfen „Native Euler limit …“ und „Native cost bounds …“ im selben Paper.

Ich habe das bei D.2R7 übersehen und die Zuordnung der Statuswörter dort als richtig gemeldet. Die Suche nach demselben Muster in den Satzköpfen aller 14 PDFs findet nur diese zehn Stellen.

## Fünf Paper

- Die Unterschiede zu `bf31fdc1` sind genau die gemeldeten neun Zeilen und fünf Revisionsnummern. Alle zehn Prüfsummen stimmen.
- Eigener Satz: gleiche Seitenzahlen und gleicher Zeichenbestand wie die gelieferten PDF, keine überlaufenden Zeilen. Gegenüber den Vorfassungen ändern sich nur die gemeldeten Seiten.
- E.2: Beide neuen Verweise führen auf die Definition des Zählers mit maximalem Abzug.
- D.2 Z. 759: Beide Läufe sind belegt (#109/8180018793 und 8180661722). Der Patchautor bin ich, der unabhängige Prüfer ist Dot.

## A.2R7

**Umfang.** Folie, erste Tabellenfassung und Entwurf des Einstiegs stammen von mir. Mein Votum gilt deshalb für Einbau, Satz und die von ChatGPT gekürzte Fassung. Für den mathematischen Inhalt von Folie und Tabelle zählt Dots Votum.

- **Einstieg:** „On the orthogonal complement the projections commute“ und die Umkehr beim Vertauschen folgen aus C* = −C. Die einzige Ausnahme ist klar dem Produkt der Spiegelungen zugeordnet. Die beiden zurückgezogenen Sätze fehlen.
- **Tabelle:** Alle neun Zeilen mit den genannten Stellen verglichen, keine Abweichung. Auch die Bedingungen aus Dots Prüfung sind enthalten.
- **Folie:** λ = (q−1)/q³, q·h → 1, Sehnenlänge 4h und die Richtung in X(t) = x cos t + y sin t von Hand nachgerechnet. Die sechs neuen Lean-Verweise treffen die passenden Sätze.
- **Satz:** 46 Seiten, eigener Satz mit gleichem Zeichenbestand, keine überlaufenden Zeilen. Die fünf geänderten Seiten angesehen, S. 2 und S. 38 verweisen richtig aufeinander.

**Empfehlung, nicht Bedingung:** „Then someone asked why we had chosen that rule“ geht etwas über den Bericht von Antaris hinaus. Er sagte, jemand habe nach der Wachstumsregel gefragt. Genauer wäre „Then someone asked about that rule“.

## Grenzen

Kein neuer Lean- oder Kernellauf. Unveränderte Stellen nicht erneut fachlich geprüft. Skripte der Einreichung nicht ausgeführt. Der englische Wortlaut des Einstiegs braucht noch die Zustimmung von Antaris.
