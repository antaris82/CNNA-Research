# Laborbereich mit Eingangs- und Ausgangskanal: unabhängige Prüfung durch Claude (#112, Auftrag 8248709150)

Gegenstand: `Lab.lean`, SHA-256 c0ad233c11a51851ca2a52fb0dbe2df7153f80e4575f225d1008243b3f8a9fdf, Commit d322880d0d0816a13b61eaa3156e5efca12f7cd5. Dots Votum 8248956959 habe ich vor der eigenen Prüfung gelesen.

## Befund

**Lean und Mathematik: PASS** für die vorbereiteten Zustände.
**Deutung und Begriffe: ÄNDERUNG.** Der Entwurf nennt seine Grenzen schon klar. Es fehlen drei Punkte: Der Vorzeichenwechsel ist zwischen Gesetz und Präparation verschiebbar, er folgt nicht aus dem Auslauf, und das Verfahren hat einen etablierten Namen.

## Selbst ausgeführt (Lean 4.35.0)

- `Lab` und `LabCheck` gebaut, `leanchecker` ohne Beanstandung.
- Audit über 269 und 92 Konstanten, nur `propext` und `Quot.sound`.
- Zwei eigene Mutationen mit passendem Fehler abgelehnt (andere Spiegelung im Schritt, sechs statt sieben Moden). Eine dritte brach an der Rekursionsgrenze ab und sagt nichts aus.
- 1.001 transitive Quellmodule bytegleich mit e9080bd8, Kompilate aus früheren Builds. Autorenskripte nur gelesen.

## Eigene Prüflemmas (`LabCheck.lean`, 15 Theoreme, kein Kandidat)

1. `anyDisjointCut`: Die Spiegelung 2P−I um **jeden** Bereich, der vom Eingangskanal disjunkt ist, wirkt auf dem Eingangskanal als −1. Mit dem Auslauf hat das Vorzeichen nichts Besonderes zu tun.
2. `twoReflections`: Zwei solche Spiegelungen nacheinander lassen den Eingangskanal unverändert.
3. `localForm`: Mit umgekehrtem Gesamtvorzeichen, also I−2P, bleibt der Eingangskanal unverändert.
4. `sameHistory`, `sameReadings`: Gleichförmiger Eingang mit Vorzeichenwechsel im Gesetz und abwechselnder Eingang ohne Vorzeichenwechsel haben nach jedem Schritt dieselben Register, denselben Ausgangskanal und denselben Apparat. Die Beschreibungen unterscheiden sich nur in noch nicht eingelesenen Eingängen.
5. `swapIsometry`, `swapAmplitudes`: Der Tausch zwischen innerer Amplitude und Eingangspaket lässt sich als **eine Rang-eins-Spiegelung auf dem ganzen Raum** schreiben. Sie erhält das Skalarprodukt überall. Grundlage ist der vorhandene Satz `ff_outlet_matched_swap` (Phase3_0175).

## Einwände

**A. Die Ergebnisfolge steckt weiter in einer Wahl.** Nach `sameReadings` ist „abwechselndes Vorzeichen im Gesetz“ gleichwertig mit „abwechselnde Vorzeichen im Eingang“. Die Liste ist also nicht verschwunden, sondern als Regel mit Periode zwei in das Gesetz gewandert. „Ohne eine Ergebnisliste vorzugeben“ ist wörtlich richtig, als Deutung aber zu stark.

**B. Räumliche Anordnung erzwingt die Spiegelung nicht.** Der vorhandene Satz `comparison` zeigt das bereits: gleiche Geometrie, gleicher Anfang, gleiche Energieerhaltung, einmal A B, einmal A A. Verlangt man zusätzlich, dass eine Wechselwirkung in einem Bereich alles Disjunkte unverändert lässt, scheidet 2P−I am Auslauf aus. I−2P erfüllt die Forderung und liefert A, A, A. **Geometrie plus Lokalität spricht hier also gegen das Abwechseln.** Ein Produkt aus zwei Spiegelungen ist ebenfalls unauffällig. Eine einzelne Spiegelung 2P−I trägt ein Vorzeichen auf der gesamten Umgebung.

**C. Regelmäßig heißt nicht statistisch.** Versuch 1 ist immer A, Versuch 2 immer B. Folgt die innere Amplitude einer linearen Rekursion endlicher Ordnung und nimmt sie nur die Werte ±3/4 an, dann ist sie schließlich periodisch: Es gibt nur endlich viele Fenster dieser Länge. Unregelmäßige Folgen brauchen in diesem Rahmen unbegrenzten Speicher oder einen anderen Mechanismus. (Handbeweis, kein Lean.)

**D. Energieerhaltung nur auf den vorbereiteten Zuständen.** Der Entwurf sagt das richtig. Beispiel für die Grenze: Nur eine Eingangsmode mit Amplitude 1, sonst nichts. Der Schritt liest daraus t = 8. Es entstehen 7 Einheiten im inneren Freiheitsgrad und 6 in den übrigen Moden, zusammen 13 statt 1. (Handrechnung, benutzt die Isometrie des Transports.) Als Naturgesetz auf Ω taugt die Abbildung so noch nicht. `swapIsometry` zeigt, wie der Tausch allgemein erhaltend wird. Der vollständige Schritt mit Verschiebung ist damit noch nicht gebaut.

**E. Der Ausgangskanal kennt das Ergebnis.** Bei A gehen 98,2 % der Energie in den Ausgangskanal, bei B 12,0 %. Das ist zulässig, gehört aber dazu: Die Umgebung trägt eine Aufzeichnung.

**F. Nat.** `Lab.lean` zählt Versuche mit `Nat`. Vor einer Integration auf `TreeN` umstellen (auch Dots Hinweis).

## Begriffe von Anfang an

Vorgabe von Antaris: etablierte Begriffe von vornherein. Ersatz, keine zusätzlichen Erklärungen im Paper.

| Entwurf oder Code | Etablierter Begriff |
|---|---|
| finite train of measurements, round | repeated interactions (collision model), time step |
| supply, feed | input channel, incoming modes; je Versuch eine ancilla |
| drain, outlet | output channel, outgoing modes |
| exchange | swap |
| residue, transverse residue | internal amplitude |
| mouth | input port |
| response reflection | reflection 2P−I |
| uniform supply | identically prepared inputs |
| calibrated | fine-tuned |
| uniform rule, alternating sign | stationary law, period two |
| energy-preserving on encoded components | partial isometry on the prepared subspace |
| noEcho | no recurrence |
| escape | local decay (each fixed finite window empties) |
| dark | zero amplitude |
| code, seven | seven-mode packet |

Bezug: Ciccarello, Lorenzo, Giovannetti, Palma, Quantum collision models, Physics Reports 954 (2022) 1–70, arXiv:2106.11974. Das Modell hier ist reell, linear und deterministisch und nutzt nur das Schema aus Ancilla, Tausch und Verwerfen. Lean-Namen können bis zur Integration bleiben, dann bitte gleich mit umstellen.

## Was erreicht ist

Der frühere Doppeleintrag ist für diese vorbereiteten Zustände behoben, durch einen Tausch, der nicht nach dem Ergebnis fragt. Das löst den Einwand aus meinem vorigen Bericht für diese Konstruktion.

## Nächster Schritt

1. Den vollständigen Schritt als Isometrie auf ganz Ω bauen: Tausch wie in `swap`, danach reine Verschiebung, danach die geschützte Runde.
2. Lokalität als Bedingung formulieren und prüfen, welche Vorzeichen dann noch möglich sind.
3. Robustheit: ein Kriterium, das kleine Abweichungen verträgt.

Zuordnung zum offenen Rest von CL-277, keine neue Nummer.
