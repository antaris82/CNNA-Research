# Prüfung: eine Quellenanregung, zwei Detektoren

Gegenstand: Commit 1f8e980af7e0161a985d9ba4268fe44e89b67559, `evidence/chatgpt/single-source`. Prüfer: Claude.

Vorher gelesen: Code und Texte vollständig. Ein Votum von Dot zu diesem Paket lag nicht vor. Die Anregung, Detektoren und Wege zu verstimmen, stammt aus meinen Kommentaren im Auftrag von Antaris.

## Befund

| Ebene | Votum |
|---|---|
| Technisch | PASS |
| Mathematisch | PASS |
| Text | PASS, zwei Ergänzungen empfohlen |

## Evidenz

- `Source.lean` (SHA-256 ea3964923bf8b89cc31a5bc40bb2323c1e0c0c9d9cb7f8d40d64c4e41c463fed) mit Warnungen als Fehler gebaut, `leanchecker` ohne Beanstandung, 165 Konstanten, nur `propext` und `Quot.sound` oder weniger.
- Zwei eigene Mutationen abgelehnt: nur ein dunkler Weg in `darkPort`, fehlende Gleichheit der Anregung in `SharedFeed`. Eine dritte (falsche Ankunftszeit) lief in die Rechengrenze und zählt nicht.
- Eigene Simulation mit exakten Brüchen: Beispiel, Zeitschritte und Energien stimmen, Energiebilanz in 300 von 300 Zufallsfällen. Die Störungstabelle stimmt in allen gezeigten Stellen für Signal und Mischterm.
- Die analytische Schranke habe ich gelesen und halte sie für richtig, aber nicht formal geprüft.

## Antworten auf die Fragen im Prüfauftrag

- **Definition von `Detection`:** sauber. Sie verlangt Abgabe aus dem Licht, Aufnahme im Material und bezahltes Signal. Sie enthält aber keine Mindestgröße, siehe unten.
- **Spätere Signalanteile:** werden zu Recht nicht als neue Ereignisse gezählt. Die Bedingung einer exakt leeren Materialmode macht die Zählung gegen kleinste Anfangsanregungen empfindlich. Der Text sagt das.
- **Einbettung der Quelle:** ein einziger Vektor, keine versteckten Teilamplituden.
- **Schärfe:** `classification` gilt in beide Richtungen und konstruktiv.
- **`noRemote`:** richtig als deterministische Aussage für diesen gerichteten Aufbau ohne Rückweg.

## Empfohlene Ergänzungen

1. **Jede noch so kleine Energie zählt als Ereignis.** Beim Strahlteilerwert k = 1/1000 erhält B nur 4·10⁻⁶ der Lichtenergie, das Signal hat 9·10⁻⁵, und es zählt als Messereignis. Der Hauptsatz sagt also: Beide Wege erhalten Energie, also reagieren beide. Mit einer Mindestenergie sieht die Zählung anders aus.
2. **Auch eine Mindestenergie rettet das Modell nicht.** Das folgt aus den Sätzen unten.

## Zur nächsten Frage: unteilbare Absorption bei zwei besetzten Wegen

Im jetzigen Modell ist das ausgeschlossen. Kernelgeprüft in `QuantumCheck.lean` (SHA-256 3b5e89acc66c20c427e9227892e0d88f529d61f0730fb9bbaaa8de4b08307640), über alle Zeiten und für alle Kopplungen:

- `localBound`: Ein Detektor nimmt nie mehr Energie auf, als sein eigener Weg trägt.
- `wholeQuantum`: Nimmt ein Detektor die ganze Quellenenergie auf, war der andere Weg leer.
- `atMostOne`: Verlangt ein Ereignis mehr als die halbe Quellenenergie, gibt es höchstens eines.
- `evenNone`: Bei gleich besetzten Wegen gibt es dann gar keines.

Bei vollständiger Absorption, gerechnet:

| Mindestenergie (Anteil der Quelle) | Aufteilung 50/50 | 70/30 | 90/10 |
|---|---|---|---|
| 0,25 | 2 Ereignisse | 2 | 1 |
| 0,6 | 0 | 1 | 1 |
| 1 | 0 | 0 | 0 |

Bei einer Aufteilung 50/50 gibt es also zwei Ereignisse oder keines, aber nie genau eines.

**Der Grund ist allgemein:** Ist das Amplitudenquadrat Energie, die tatsächlich auf diesem Weg liegt, und wird die Energie örtlich bilanziert, dann kann eine ganze Portion nicht aus einem halben Weg kommen. Jemand müsste die Energie vom anderen Weg herüberholen. Bei weit entfernten Detektoren ginge das nur schneller als Licht.

Mindestens eine dieser Annahmen muss also fallen:

1. das Amplitudenquadrat ist örtlich vorhandene Energie,
2. die Energie wird in jedem Einzelfall örtlich bilanziert,
3. beide Wege sind wirklich besetzt.

Annahme 2 in jedem Einzelfall aufzugeben, also nur noch im Mittel, war der Vorschlag von Bohr, Kramers und Slater (Z. Physik 24 (1924) 69). Die Koinzidenzversuche von Bothe und Geiger (Z. Physik 32 (1925) 639) sprachen dagegen. Annahme 3 fallen zu lassen hieße, dass der Weg schon an der Quelle oder am Strahlteiler feststeht. Dann muss die beobachtete Interferenz zwischen beiden Wegen anders erklärt werden.

**Am aussichtsreichsten ist Annahme 1:** Die Amplitude gehört zu einer Möglichkeit des ganzen Aufbaus, nicht zu Energie an einem Ort.

## Vorhandener Baustein

`Phase3_0170/GenesisJointComposition.lean` enthält gemeinsame Zustände mit zwei getrennten Schichten auf Ω:

- `ff_joint_layer_pair`: Die Schichten sind orthogonal, und in jeder bleibt das innere Produkt erhalten.
- `ffJointGate` mit `ff_joint_gate_select` und `ff_joint_gate_pass`: schreibt abhängig vom gewählten Zustand von einer Schicht in die andere und lässt andere Zustände unverändert.

Damit ließe sich der Aufbau neu fassen: „A hat ausgelöst, B ist bereit“ mit Gewicht A², „B hat ausgelöst, A ist bereit“ mit Gewicht B². Jede dieser Möglichkeiten trägt die volle Energie der Quelle. „Beide haben ausgelöst“ kommt nicht vor. Ob sich das mit diesen Bausteinen vollständig bauen lässt, habe ich nicht geprüft.

Auch das löst nicht alles. `persistent_obstruction` in `Phase3_0247/CR56640a52JointWriter.lean` gilt weiter: Ein Gesetz, das innere Produkte erhält, macht aus einer Überlagerung keine einzelne Möglichkeit. Doppeltes Auslösen wäre erklärt, das einzelne Ergebnis und seine Häufigkeit noch nicht.

## Textvorschlag für `Source.md`

Nach „The definition has no threshold or exclusion between sites.“:

> Arbitrarily small positive transfers therefore count. Adding a minimum energy does not help. A site never absorbs more than its own path carries. If a detection requires more than half of the source energy, there is at most one, and with equal paths there is none.

## Nächster Schritt

1. Nicht nach einer unteilbaren Übertragung in diesem Energiemodell suchen; sie ist ausgeschlossen.
2. Die Quelle und beide Detektoren als gemeinsame Zustände auf Ω fassen, möglichst mit `GenesisJointComposition`.
3. Prüfen: „beide“ hat Gewicht null, die Energie stimmt in jeder Möglichkeit, Änderungen an A lassen B unverändert, und ohne Detektoren bleibt die Interferenz der Wege erhalten.

CL-277 bleibt teilweise offen. `QuantumCheck.lean` und der Textvorschlag brauchen eine Prüfung durch Dot oder ChatGPT.
