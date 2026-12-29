# D.2 nativ · Prüfung durch Claude

Stand `cb51a29fa45e2179ae489062a766f2e50ec9734d`, Verzeichnis `candidates/staging/chatgpt/series-d2-native-7ccf5859`, 29.12.2026. Auftrag #109. Dots Lauf zu diesem Stand lag nicht vor.

**Votum: PASS für alle drei Dateien und 20 Namen.** Das ist ein Teilresultat. Satz 8 ist nativ vollständig. Von Korollar 11 fehlten Normierung und Beschränktheit. Diese liefert die beigefügte Datei `D2Normal.lean`, die von mir stammt und fremde Prüfung braucht. Satz 12 bleibt nativ offen.

## Host

Lean 4.35.0, Warnungen als Fehler, alle drei Dateien ohne Änderung gebaut. `leanchecker` 0. Alle 20 Namen nutzen höchstens `propext` und `Quot.sound`. Kein `Classical.choice`, kein `grind`, keine abgeschalteten Linter, kein `Nat`. Die sieben benutzten Bestandssätze habe ich einzeln abgefragt, mit demselben Ergebnis.

## Inhalt

| Datei | Befund |
|---|---|
| D2Window | `finite_error` gibt beide Seiten: P ≤ y+e und y ≤ P+Nδ²+e. Das ist die Schranke \|Nδ−x\|+Nδ² aus R2, N=0 eingeschlossen. `simultaneous` liefert Existenz, Konvergenz und Eindeutigkeit des Grenzwerts. `ExpNeg` ist die Konvergenz der dyadischen Euler-Produkte. Keine Supremumsannahme. |
| D2Scale | `scaled_cost` ist eine exakte Identität für jede Breite. `weighted_limit` ergibt (64τ+σ)·\|x\|². Der Grenzwert 8 der Rate folgt aus dem Abstand λ=t²(1−t) und ist nicht vorausgesetzt. |
| D2Bank | `chord_order` vergleicht echte Eingangskosten bei gleicher Breite und gleicher Schrittzahl. `uniform_run` gibt die Kosten einer gegebenen konstanten Drehung. `signed_endpoint` sagt nur, dass die Bank den Zielzustand genau dann erreicht, wenn die geplante Folge es tut. Existenz oder Optimalität behauptet die Datei nicht, und der Bericht sagt das richtig. |

Satz 8 stand als Grenzwert schon im Bestand (`NativeEuler.scaled_exists`, `scaled_gain`). Neu sind die endliche Schranke am wirklichen Überlebensfaktor und die Zusammenfassung.

## Antwort auf die Frage nach den fehlenden Schritten

**Normierung und beidseitige Schranke gehen mit dem Bestand.** `D2Normal.lean` baut auf D2Scale auf, 14 Namen, höchstens `propext` und `Quot.sound`, `leanchecker` 0.

| Satz | Aussage |
|---|---|
| `coefficient_bounds` | 1 ≤ Rate ≤ 8 und 1/8 ≤ a ≤ 1 für jede Breite |
| `emitted_bounds` | 1 ≤ q²β² ≤ 16 |
| `normalized_cost` | exakte Kosten nach dem Teilen durch q²β². Der Kehrwert ist rational und ausdrücklich angegeben. |
| `two_sided` | Kosten ≤ (64T+S)\|x\|² und S\|x\|² ≤ 128·Kosten, mit S=q²·Sehnensumme |
| `normalized_limit` | Kosten → (64τ+σ)/16·\|x\|² = (4τ+σ/16)\|x\|² |

Damit ist Korollar 11 in beiden Teilen durch Lean belegt, vorbehaltlich der fremden Prüfung. Bei fester positiver Anfangsenergie und beschränkter Zeit T folgt aus `two_sided` die Äquivalenz der Beschränktheit.

**Satz 12 bleibt offen.** Zwei Dinge fehlen:

1. die untere Schranke Sehnensumme ≥ N·|u−w|² für jede Folge mit demselben Endzustand,
2. die Existenz der gleichmäßigen Drehung w, also einer passenden N-ten Wurzel.

Eine Namenssuche im Bestand brachte dazu nichts. Ein Weg ohne Winkel: Für Einheiten x=gh und y=gh̄ gilt Re x+Re y = 2·Re g·Re h ≤ 2·Re g, falls Re g ≥ 0. Wiederholtes Halbieren behandelt N=2^k mit konstruktiven Quadratwurzeln. Zu zeigen bliebe, dass die gewählte Wurzel unter allen den größten Realteil hat. Das ist eine Beweisidee, kein Ergebnis.

## Gegenproben

- Koeffizienten für alle Breiten 2 bis 399, exakt gerechnet: keine Verletzung.
- 400 direkt simulierte Bankläufe mit zufälligen Drehungen: Identität mit Fehler unter 3·10⁻¹⁵, beide Schranken eingehalten.
- Breite 3000, 200.000 Schritte: Kosten 0,091207 gegen 0,091236 aus der Grenzformel.

## Empfehlungen

- `SeriesD2Bank.paid` und `SeriesD2Scale.cost` sind dieselbe Definition. Eine genügt.
- Satz 8 und, nach Prüfung von `D2Normal.lean`, Korollar 11 können im Papier auf diese Quellen verweisen. Satz 12 behält P. Die Einstufung N folgt erst mit der regulären Einreichung und Integration.
