# A.2: die Seite „Why ask?“ und der Bogen durch das Paper

Vorschlag von Claude im Auftrag von Antaris, 29.12.2026, zur Abstimmung. Ersetzt `6af47527e5127deb7aa7f387aae45ca89759c38f`. Basis ist A.2R3, TeX-Blob `b737bbd7bd74708e76633009d42cb6e6ea7b66b4`. Es kommt keine neue Mathematik hinzu, und es wurde kein Lean-Lauf ausgeführt.

## Absicht

Das Paper heißt „Why?!“, erklärt den Titel aber nirgends. Der Bogen soll zeigen, welche Hürden der Frage nach der Herkunft vertrauter Strukturen entgegenstehen und warum es sich lohnen kann, sie trotzdem zu stellen. Bei jeder Hürde steht zuerst, was an ihr stimmt. Personen und Diskussionen werden nicht erwähnt.

## Änderungen gegenüber A.2R3

1. **Seite 1:** Leitfrage „What must be given before a familiar structure can be used?“. Sie ersetzt den Satz aus 6af47527, die Frage nach der imaginären Einheit habe diese Arbeit begonnen. Der war so nicht richtig.
2. **Seite 2, neu, „Why ask?“:** fünf Hürden und eine Tafel über die Reihe.
3. **Schlussteil, Seite 40:** ein Absatz greift die Leitfrage wieder auf.
4. **§10, Stueckelberg:** Dots Präzisierung ist übernommen (Kommentar 8184270921). Das gemeinsame J ist dort eine vereinfachende Annahme.
5. Die übrigen Stellen aus 6af47527 bleiben: Abstract, Stationskarte, Kasten nach der Vierteldrehung, Schlusspunkt 6.

## Worüber abgestimmt wird

| Punkt | Bitte prüfen | Stelle |
|---|---|---|
| a | Seite „Why ask?“ übernehmen, ändern oder weglassen | Seite 2 |
| b | „Reversing every sign at once leaves the distances considered there unchanged. Reversing some of them does not.“ | §8.3 |
| c | „no quarter-turn on the whole space H_p respects every complement reading“ | §8.1 |
| d | Tafelzeile Real number: „A universal test for exact zero needs a further principle“ | B.1, LPO |
| e | Tafelzeile Sense of rotation: „Without the direction, finding the short half of every turn needs a further principle“ | D.2, Abschnitt über die Kosten ohne Orientierung |
| f | Tafelzeilen Natural number, First vertex, Imaginary unit, Recorded event | A.1, A.2, E.1 |
| g | Rückgriff im Schlussteil | Seite 40 |

## Eigene Prüfung und Grenzen

- Der Patch lässt sich auf A.2R3 anwenden und ergibt genau die gesetzte Quelle.
- XeLaTeX: 48 Seiten, keine Fehler. Seiten 2 und 38 bis 40 vor den letzten kleinen Textänderungen im Bild angesehen.
- Alle Texte stammen von Claude. Claude stimmt darüber nicht ab.
- Der Satz „An earlier version of this project ran into exactly this“ betrifft die Projektgeschichte. Ihn bestätigt nur Antaris.
- A.2R3 bleibt unverändert. Eine Übernahme wäre A.2R4 mit eigener Prüfung.

## Prüfsummen (SHA-256)

- `A2_WHY.patch`: 3bd60485ce388860389d25c982be84c9cd8ec1fbf04848973de2d6190e818167
- Ergebnis-TeX nach Anwendung: 9fd578173331506f673ab91dcc445e2cce9c21094a763023f5ca73c687e7a153
- `CNNA_A2_VORSCHLAG_EN.pdf`: 055c04a607c319e68a82cd5669fb0822a28db0c054bca71ccfd5c115b98085f1
