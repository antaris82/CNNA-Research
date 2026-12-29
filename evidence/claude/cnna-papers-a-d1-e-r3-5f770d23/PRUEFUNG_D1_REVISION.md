# Gutachten · Paper D1, Revision mit nativer Ergänzung · `5f770d23`

**Prüfer:** Claude · **Datum:** 29.12.2026 · **Auftrag:** #91, Kommentar 8177778165 · **PDF:** 27 Seiten

## BEFUND

**Mathematisch PASS. Eine Pflichtkorrektur an einem Verweis.** Produktschranke, Resteinschließung, endlicher Schnittfehler und Vorzeichenwechsel sind richtig und nativ bewiesen.

## Eigene Beteiligung

**Für zwei Punkte bin ich kein unabhängiger Prüfer:** die schärfere Schranke `2^(1−N)(1−1/Y)` und die Fehlerformel auf dem Schnitt (F4) stammen aus meinen früheren Gutachten. Dafür liefere ich nur Kernelprüfung und Zahlenprobe. **Die unabhängige Abnahme dieser Punkte und der daraus abgeleiteten Resteinschließung muss von Dot kommen.** Das Vorzeichen bei 101 und 5 ist nicht von mir.

Gelesen habe ich das Delta von `3abe8430` zur Revision und die Textänderungen von `a81b14b3` zu `3abe8430`. Meine Anmerkungen zu `a81b14b3` sind eingearbeitet. Das neue Fensterbeispiel in §4.3 (Werte 9, 2, 8 und im Grenzfall 64/7, 16/7, 64/7) habe ich nachgerechnet.

## EVIDENZ · selbst ausgeführt

| Prüfung | Ergebnis |
|---|---|
| 19 Module selbst übersetzt, `leanchecker` | PASS |
| 95 neue Deklarationen | nur `propext` und `Quot.sound` |
| 152 Repositoriumslinks | alle auflösbar |
| Produktschranke für **jede** Teilmenge von `{2,…,Y}`, `Y ≤ 11`, `N = 2…7`, exakt | 0 Verletzungen |
| Resteinschließung, 5418 Fälle mit rationalem `X ≥ 0`, `y` von 0 bis 13 | 0 Verletzungen |
| Schnittformel auf 300 zufälligen Schnitten, auch `N = 0` | exakt gleich |

## Antworten auf die Prüfpunkte

**1 · §7.3.** Das Blatt selbst ist das erste ausgelassene Niveau, die Vielfachheiten `(q−1)q^j` und Raten `(q−1)q^(n+j)` stimmen. Der Übergang zum vollständigen Diagonalraum bleibt analytisch, und der Text sagt das.

**2 · §9.** Wortmasse bei `2k` und Winkelquotient stimmen. Der Endpunktfall der Zählregel ist richtig nach E verwiesen: bei ganzzahligem Endpunkt ist die Summe `n`, sonst `n−1`.

**3 · Anhang A, Schranke.** Die Richtung `R_N ≤ R ≤ R_N + Xρ·b/(1−b)` stimmt. Bei `N = 2` ist der Faktor `(Y−1)/(Y+1)`. Bei `y = 0, 1` fällt das Intervall zusammen.

**4 · `X = 101`, `y = 5`.** Direkte Zählung ergibt 27 Überlebende und `R = 1/15`. `R_N` ist für `N = 1…8` negativ und ab `N = 9` positiv, `R_2 = −181/12`. `sign_change` beweist das für jede positive Tiefe. Der Text trennt diesen Näherungsfehler richtig von der offenen Abweichung `π − Li`.

## Pflichtkorrektur

| Ort | Befund | Vorschlag |
|---|---|---|
| §9, Kasten „Which data determine the pair?“ | Der Text verweist für „both calibrated contrasts with the required apartness data“ auf A, §7.4. Der Verweis zeigt auf `ea92ffe2`. Dort gibt es diese Umkehrung noch nicht, sie steht erst in der Kontrastfassung. | Verweis und Literatureintrag zu A auf die Kontrastfassung setzen |

## Vorschlag, nicht bindend

Die Gleichheitsaussage in A.1 lässt sich verstärken. Bei `N = 2` gilt Gleichheit für die volle Auswahl `{2,…,Y}` **bei jedem** `Y`, weil das Teleskop genau `(Y+1)/(2Y)` ergibt. Die Schranke ist dort also für jeden Grenzwert scharf, nicht nur bei `Y = 2`. Der native Satz `all_arities` enthält das bereits.

## GRENZEN

Kein vollständiger Build. Vergleichssätze mit Mathlib nicht gebaut. Autorenskripte nur gelesen. Kein Neuheitsurteil, keine Freigabe.
