# Autonome Detektorphase: unabhängige Prüfung durch Claude (#112, Auftrag 8247866055)

Gegenstand: `AutoPhase.lean`, SHA-256 7a31fa30ded952acf8f90944db804ae8c5053e3cc0f99d014e9bcb4436100a24, Commit 48dff0f9863552664a561445ca7ab96cf2804226.

## Befund

**Lean und Mathematik: PASS.** Die Sätze gelten so, wie sie dastehen. Auch die Zahlen der dritten Runde stimmen.
**Text und Deutung: ÄNDERUNG.** Das Beispiel ist echt und interessant. Es ist aber viel enger, als „die autonome Dynamik kann unterschiedliche Ergebnisse erzeugen“ klingt.

## Selbst ausgeführt (Lean 4.35.0)

- `AutoPhase` und `PhaseCheck` gebaut, Warnungen als Fehler, `leanchecker` ohne Beanstandung.
- Audit über 98 und 72 Konstanten: nur `propext` und `Quot.sound`.
- Drei eigene Mutationen abgelehnt: Vorzeichen vertauscht, `minus` verändert, Binärbedingung entleert.
- 997 transitive Quellmodule bytegleich mit e9080bd8, Kompilate aus meinen früheren Builds.
- Zahlen mit eigenem Programm in exakten Brüchen. Autorenskripte nur gelesen.

## Eigene Prüflemmas (`PhaseCheck.lean`, 23 Theoreme, kein Kandidat)

1. `onlyA`, `onlyB`, `bothOtherwise`: Bei den gewählten sichtbaren Eingängen bleibt A genau für t = 3/4 dunkel und B genau für t = −3/4. Jeder andere rationale Wert trägt in **beide** Register ein. Die zwei Versuche sind also genau die zwei Ausnahmen.
2. `gap`, `noCommonState`: Gleiche weitere Eingänge verkleinern den inneren Unterschied je Schritt nur um den Faktor −3/4. Er verschwindet nie.
3. `drainUnique`: Leert sich die Zelle bei gleichen Eingängen in beiden Versuchen vollständig, waren die inneren Startwerte gleich. Mit dieser Zelle allein ist „sichtbar gleich, Ergebnis verschieden, danach beide leer“ also unmöglich.
4. `noCommonReturn`: Nach mindestens einem gemeinsamen Schritt können nicht beide Versuche wieder bei ±3/4 stehen. **Eine Wiederpräparation der Zelle allein durch gleiche Eingänge ist damit widerlegt.**
5. `idleRatio`: Ohne neuen Eingang ist jede zweite Emission das (−3/4)-Fache der ersten. Jedes spätere Paar teilt seine Energie im Verhältnis 1 : 49 auf A und B auf, in beiden Versuchen.

Reichweite: Der Satzteil „gleiche Eingänge“ meint dieselbe Liste sichtbarer Eingangsamplituden an die Zelle. Die Aussagen gelten für den rationalen inneren Freiheitsgrad dieser Zelle. Zusätzliche Kopplungen, die ihn austauschen, sind nicht ausgeschlossen.

## Stärkste Einwände

**A. Auf lange Sicht landet in beiden Versuchen fast alles in B.** Exakte Rechnung im reduzierten Modell, ohne weiteren Eingang:

| | Versuch 1: A | Versuch 1: B | Versuch 2: A | Versuch 2: B |
|---|---:|---:|---:|---:|
| nach Runde 2 | 1,80 % | 0 % | 0 % | 88,01 % |
| nach Runde 3 | 3,14 % | 65,79 % | 0,16 % | 96,04 % |
| Grenzwert | 3,76 % | 96,24 % | 0,24 % | 99,76 % |

Angaben in Prozent der Anfangsenergie 49105/262144. „Nur A“ in Runde 2 enthält weniger als 2 % der Energie. Schon eine Runde später steht in B rund das 21-Fache von A.

**B. Der innere Freiheitsgrad ist nicht klein.** Er trägt 63/1024, das sind 32,8 % der Anfangsenergie. Die Energie des Differenzvektors beider Zustände beträgt 63/256 und ist größer als die Energie eines Zustands. „Makroskopisch gleich“ heißt hier: gleich für drei ausgewählte Ablesungen. Eine Ablesung im Nachbarbereich könnte die Zustände unterscheiden.

**C. Reelles Vorzeichen, keine Phase.** Bewiesen ist eine Auswahl zwischen + und −. Der Begriff „optische Phase“ passt nur als offene Frage.

**D. Auswahl.** Das Ergebnis steht im Anfangszustand. Das Paper sagt das richtig. Die Überschrift „erzeugen“ sollte „übertragen“ heißen.

## Vorhandener Bestand

- `Phase3_0185/GenesisDRPPhasePreparation.lean` (Hinweis von Dot, 8248199755): `ff_drp_phase_preparation_autonomous` und `ff_drp_binary_ternary_fuel_generated` erzeugen bereits beide Vorzeichen aus Eingangspulsen. Die Herkunft des Vorzeichens ist im Bestand also teilweise geklärt: Es kommt aus dem Vorzeichen der Ladepulse, und die Abstrahlung im Auslauf trägt dieses Vorzeichen weiter. Die Vorgeschichten sind dann nicht gleich.
- `Phase3_0248/CR3ae22482AutonomousWrites.lean`: `unforced`, `finish`, `autonomous_opposites`. Jede endliche Liste von Einträgen lässt sich vorab laden und wird autonom geschrieben, am Ende ohne Rest. Dort unterscheiden sich aber die Präparationen selbst.
- `Phase3_0185/GenesisDRPReservoirPhase.lean`: `ff_drp_fuel_phase_equal_preparation` für gleiche sichtbare Zelle und Energie bei ±t, `ff_drp_undriven_transverse_has_no_dark_nonzero`.

Neu ist die Verbindung: gleiche Ablesungen am Einlass und an der sichtbaren Zelle, gleiche Gesamtenergie, leere Register und trotzdem entgegengesetzte erste Einträge.

## Konstruktiver Weg

Der innere Wert wird nur innerhalb der ersten Runde gebraucht. Danach stört er. Ein fester Austausch nach dieser Runde könnte ihn in eine Ablaufspur legen und zugleich den nächsten Wert aus einer Zulaufspur holen. Der Austausch fragt nicht nach dem Ergebnis. Er umgeht `noCommonReturn`, weil er den alten Wert vollständig aus der Zelle nimmt.

Im reduzierten Modell habe ich alle 64 Vorzeichenfolgen der Länge 6 exakt gerechnet: Jeder Versuch trägt nur in ein Register ein, die Energie stimmt, und nichts kommt zurück. **Das ist eine Rechnung im reduzierten Modell, kein Beweis auf Ω.** Der geschützte Spendertausch aus E.2, §5.3 ist der naheliegende Baustein.

Zwei Grenzen bleiben auch dann:
1. Die Folge der Ergebnisse steht vorab in der Zulaufspur. Erklärt würde die Wiederholung, nicht die Herkunft.
2. Jeder Versuch kostet 49105/262144 Energie. Ein Zustand endlicher Energie reicht nur für endlich viele gleich starke Versuche.

## Reihenfolge

Zuerst den Austausch als feste Isometrie auf Ω formulieren und die Verträglichkeit mit `ffDRPProtectedRound` beweisen. Danach die gemeinsame Laborregion. Register, Einlass, Auslass und innerer Anteil liegen nach den vorhandenen Disjunktheitsbeweisen unter Kindern desselben Knotens. Eine gemeinsame Laborregion wirkt deshalb erreichbar, ist aber nicht bewiesen. Das Ganze gehört zum offenen Rest von CL-277, nicht in eine neue Nummer.
