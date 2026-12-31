# D.2 → E: unabhängige Prüfung durch Claude (#112)

Gegenstand: `GroupOutlet.lean`, SHA-256 d748f25e700a28bd79a0cba396801aad3a56468c44744e1d3b3a17670b3eb418, Commit 71be4b97f6f46c7b7fe29cb0a3c38a39dd4b7cfa, Basis e9080bd84ee231aef081dfff137f18ff6aa1e62b.

## Befund

**Mathematik: PASS.** Alle 22 Theoreme sind richtig und so bewiesen, wie sie dastehen.
**Vorgeschlagener Text: ÄNDERUNG vor jeder Übernahme.** Die Gruppenexklusivität folgt nicht aus einer Wechselwirkung zwischen Detektoren, sondern daraus, dass alle Stationen dieselbe Zahl erhalten.

## Selbst ausgeführt (Lean 4.35.0)

- Modul gebaut, Warnungen als Fehler. `leanchecker` ohne Beanstandung.
- Eigener Audit: siehe `audit.log`, keine Axiome außer `propext` und `Quot.sound`.
- 1.104 transitive Quellmodule bytegleich mit e9080bd8. Ihre Kompilate stammen aus meinen früheren Builds, nicht aus einem frischen Lauf.
- Fünf eigene Mutationen abgelehnt: Betrag entfernt, Label vertauscht, Abstandsbedingung geschwächt, Referenzbedingung entleert, Binärbedingung entfernt. Das zeigt, dass der Beweis sie braucht, nicht dass die mutierten Aussagen falsch sind.
- `run.sh`, `negative.sh` und `Replay.lean` nur gelesen.

## Eigene Prüflemmas (`ClaudeCheck.lean`, 15 Theoreme, kein Kandidat)

1. `exclusiveIff`: Für jede nichtleere Familie gilt `Exclusive s q` genau dann, wenn q strikt über allen Referenzen oder strikt unter allen Referenzen liegt. Mehr enthält der Exklusivitätsbegriff hier nicht.
2. `copies`: Eine konstante Familie ist zugelassen. „Beliebig viele Stationen“ kann ein und dasselbe Register sein.
3. `localSignalsMixed`: Bei gleichen Nullreferenzen, aber örtlich verschiedenen Signalen mit entgegengesetztem Vorzeichen, gibt es keine gemeinsame Gruppe. Das gemeinsame Signal ist also so wichtig wie die gleiche Referenz.
4. `sharesSuffice`: Eine vollständige Kopie ist nicht nötig. Es genügt, dass jede Station einen eigenen positiven Anteil c_k·q erhält. Das ist die schwächere und natürlichere Annahme.
5. `drivenAll`: `driven` gilt für jede positive Schrittzahl, nicht nur für den ersten Schritt. `noStep`: Bei null Schritten ist das Signal null.
6. `tableNeedsLPO`: Wer für jedes Signal entscheidet, ob eine Gruppe entsteht oder Gleichheit vorliegt, erhält LPO. Die Dreiertabelle ist bedingt richtig, aber keine berechenbare Fallunterscheidung.

## Stärkste Einwände

**A. Das gemeinsame Signal trägt das Ergebnis.** `response` bildet aus einer reellen Zahl ein Vorzeichen. Alle Stationen bilden dasselbe Vorzeichen derselben Zahl. Aus D.2 geht nur L_n > 0 ein, aus E nur die dauerhafte Speicherung.

**B. Es gibt keinen gemeinsamen Zustand beider Kanäle.** `differenceRead` wertet zwei Präparationen x·t und y·t desselben Vektors t getrennt aus und zieht die Energien ab. „Zwei Auslaufpräparationen“ ist richtig, „zwei Kanäle“ wäre es nicht. Eine Interferenz oder Verschränkung von x und y kommt nicht vor.

**C. Jede Station vergleicht beide Eingänge und besitzt beide Register.** In der Frage von TomS liegen die Detektoren der beiden Kanäle an verschiedenen Orten. Ein Detektor, der nur einen Kanal sieht, kommt in diesem Modell nicht vor.

**D. Feste Eingänge liefern immer dieselbe Gruppe.** Bei x² > y² wird bei jeder Wiederholung A ausgelöst, gleich wie klein der Unterschied ist. Bei x² = y² wird nie etwas ausgelöst. Das ist stärker als „keine Born-Regel hergeleitet“: Mit festen Amplituden schließt das Modell gemischte Häufigkeiten aus. Das gehört in den Text.

**E. Energie.** Ein Register speichert 8q², die Bank braucht vorher 8q². Für b = 0, x = 2, y = 1 ist β² = 63/64, q = 189/64 und 8q² = 35721/512 ≈ 69,8. Der gesamte Eingang beider Präparationen beträgt nur 5. Schon eine Station braucht hier also eine äußere Energiequelle. Für kleine Amplituden braucht man mehr Stationen, für x = 1/2, y = 1/4 genügen zwei. Die offene Energiebilanz ist damit nicht nur ungeklärt: Ohne äußere Quelle ist die Kopplung in diesen Fällen unmöglich.

**F. „Nichtlinearität wesentlich“.** `axesAndSum` zeigt, dass diese Kopplung nicht additiv ist. Dass eine additive Abbildung die Selektion nicht leisten kann, ist eine andere Aussage. Sie steht schon im Bestand: `ff_drp_linear_records_both`. Bitte dort verweisen.

## Vorhandener Bestand

- `Phase3_0189/GenesisDRPExclusiveRecord.lean`: `ff_drp_linear_records_both`, `ff_drp_calibrated_both_permanent`, `ff_drp_calibrated_no_equivariant_selection`. Inhaltlich verwandt mit `axesAndSum`, `rawDual` und `equalDark`, zum Teil allgemeiner.
- `Phase3_0190/GenesisFoilSelectionNoGo.lean`: `ff_foil_certified_selection_requires_lpo`.
- `Phase3_0159/GenesisEntryObstruction.lean`: `ff_additive_preparation_cannot_force_exclusive`, `ff_no_exchange_covariant_weight_selector`.

Neu gegenüber diesen Sätzen sind die ausdrücklich nichtlineare Kopplung an das geschützte Register, die Familie von Stationen mit eigenen Referenzen und Altern sowie die Verbindung zum Auslauf aus CL-104. Diese Suche war gezielt, keine vollständige Durchsicht des Bestands.

## Vorschlag für den Text (Ersatz, keine Ergänzung)

> If every station receives a positive share of the same signed difference and uses reference zero, all stations record the same label. The common sign is an input to this statement. Fixed unequal inputs always give the same label, equal inputs give none.

Die Prüflemmas und dieser Satz stammen von mir und brauchen eine Prüfung durch Dot oder ChatGPT.

## Registrierung

Als eigene Beweispflicht für ein Paper trägt das Ergebnis noch nicht. Als dokumentierte Studie mit klaren Grenzen ist es brauchbar. Eine Pflicht lohnt sich, sobald ein gemeinsamer Zustand die Signale an örtlich getrennte Register liefert und die Energie dafür aus diesem Zustand kommt.
