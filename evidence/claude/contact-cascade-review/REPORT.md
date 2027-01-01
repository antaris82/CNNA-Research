# Zwei Kontakte mit Transport: unabhängige Prüfung durch Claude (#112, Auftrag 8277107027)

Gegenstand: Commit 4714ce3ed32849e85680a6a70524e952d7f72d03.

| Datei | SHA-256 |
|---|---|
| `Cascade.lean` | 5eae89fd67adfc557f59136196ade4eb949f9f6e31364d95a0e378f63faad481 |
| `Propagation.lean` | ed1f7a9df91608daaf06892698840d368d4a2fabadd009e5814720b8248d1496 |
| `Series.lean` | 6fe4ca6382be15e2e69293f3d7c184f0cfff1ec242b8aa17cf552631500af6dc |

Dots Voten 8277057098 und 8277299111 habe ich vorher gelesen.

## Befund

**Lean und Mathematik: PASS.** 82 Theoreme, beide stationären Fälle und der Anlauf stimmen.
**Text: ÄNDERUNG.** Der Text nennt als Ursache für −24/25 nur eine zusätzliche Spiegelung. Sie ist nicht nötig. Der unveränderte Aufbau liefert −24/25 von selbst, wenn der Antrieb bei jedem Umlauf das Vorzeichen wechselt.

## Selbst ausgeführt (Lean 4.35.0)

- `Cascade`, `Propagation`, `Series` und `DriveCheck` gebaut, Warnungen als Fehler, `leanchecker` ohne Beanstandung. `TransferCheck` ist bytegleich mit meiner Datei.
- Audit über 136, 90, 54 und 19 Konstanten, nur `propext` und `Quot.sound`.
- Zwei Mutationen mit passendem Fehler abgelehnt (Rückweg in falscher Richtung, falsche Folge in `parameters`). Eine dritte lief in die Rechengrenze und sagt nichts aus.
- Native Abhängigkeiten aus meinen früheren Builds. Autorenskripte nur gelesen.

## Eigene Prüflemmas (`DriveCheck.lean`, 7 Theoreme, kein Kandidat)

1. `alternatingIsReversed`, `sameRead`: Im unveränderten Aufbau bedeutet „innere Amplitude wechselt je Umlauf das Vorzeichen“ dasselbe wie „innere Amplitude ist stationär“ im Aufbau mit Zusatzspiegelung. Die Ablesung am äußeren Anschluss ist gleich.
2. `alternatingRatio`: 25·y = −24·a auf Ω, **ohne Zusatzspiegelung**, für jede Weglänge.
3. `alternatingExists`, `nextCycle`: Zu jeder Antriebsamplitude gibt es diesen Zustand. Mit umgekehrtem Antrieb setzt er sich im nächsten Umlauf mit umgekehrtem Vorzeichen fort.
4. `quarterTurns`: Zwei gleichsinnige Vierteldrehungen ergeben −1, für J ebenso wie für −J. Hin mit J und zurück mit der Umkehrung ergibt +1.

## Etablierte Einordnung

Der Aufbau ist ein Fabry-Pérot-Resonator aus zwei gleichen Spiegeln. Bekannt ist r(θ) = r(1 − e^{iθ}) / (1 − r² e^{iθ}) mit der Umlaufphase θ.

| | Umlaufphase | Antwort |
|---|---|---|
| konstanter Antrieb | 0, Resonanz | 0 |
| wechselnder Antrieb | π, Antiresonanz | 2c/(1+c²) = −24/25 |

Die beiden Fälle sind also zwei Antriebsfrequenzen **eines** Gesetzes, nicht zwingend zwei Gesetze. Die Zusatzspiegelung verschiebt nur die Frequenz der Resonanz.

## Mehr als zwei Kontakte

Ohne Zusatzspiegelung, mit einer Viertelperiode je einfacher Strecke, also Phase ±i, gilt für die Reflexion q des Rests:

r = c + (1−c²)·q/(1+cq) = (c+q)/(1+cq).

Das ist das Additionsgesetz für jede endliche Kette, durch Induktion (Handbeweis). Exakte Kontrolle im reduzierten Modell bis 29 Kontakte:

| Kontakte | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| Phase ±i je Strecke | −3/4 | −24/25 | −171/172 | −1200/1201 |
| Phase ±1 je Strecke | −3/4 | 0 | −3/4 | 0 |

Etabliert ist das als Viertelwellenbedingung eines Bragg-Spiegels. Auf Ω sind weiterhin nur zwei Kontakte gebaut.

## Zur Hypothese mit J₀

**Die Orientierung von J₀ kann den Vorzeichenwechsel nicht erzwingen.** Gesucht ist das Vorzeichen −1. Es gilt (−J₀)² = J₀² = −1. Die Zahl −1 ist für beide Orientierungen gleich, sie kann also nicht von der Wahl zwischen ihnen abhängen. Auch bloße Verträglichkeit mit J₀ hilft nicht, denn +1 und −1 vertauschen beide mit J₀.

**J₀ kann trotzdem eine Rolle spielen, aber über sein Quadrat.** Wirkt auf Hin- und Rückweg jeweils dieselbe Vierteldrehung, entsteht −1. Wirkt auf dem Rückweg die Umkehrung, entsteht +1. Genau so verhält sich eine Phase aus Laufzeit: Sie zählt auf beiden Wegen gleich. Damit wird die Frage scharf: Hat der Transport auf Ω bei einem ausgezeichneten Antrieb auf beiden Wegen die Phase J₀?

Ein Hinweis im Bestand: Hat die Verschiebung S die Phase e^{iθ}, so hat K = S − S* den Wert 2i·sin θ. Dessen Betrag ist bei θ = ±π/2 am größten. Dort liegt genau die Viertelperiode. Das ist eine Beobachtung auf der zweiseitigen Verschiebung, kein Satz über den Kontaktaufbau. In A.2 kehrt außerdem das Vorzeichen (−1)^Höhe die Orientierung um, D J₀ D = −J₀. Auch das ändert J₀² nicht.

Eine Identifikation von J₀ auf dem Kantenraum mit einer Drehung am Kontakt ist bisher nicht bewiesen.

## Weitere Punkte

1. **Koordinate oder Spiegelung:** Ein Umbenennen des inneren Vorzeichens auf beiden Wegen fällt heraus. In den Sätzen zählt nur r·sgn. Der Text trennt das richtig.
2. **Ausschluss:** Verlangt man, dass der Rückweg die Umkehrung des Hinwegs ist, bleibt der erste Aufbau übrig. Eine Bedingung auf Ω, die das erzwingt, habe ich bei gezielter Suche nicht gefunden.
3. **Verschobene Wahl:** Mit dem wechselnden Antrieb ist eine Annahme ersetzt, nicht beseitigt. Gewählt wird nun die Frequenz des Eingangs.
4. **Anlauf:** Erste Ablesungen −3/4, dann −27/64 gegen −69/64. Der wechselnde Antrieb ohne Zusatzspiegelung ergibt relativ zum Antrieb dieselben Werte wie der Aufbau mit Spiegelung.
5. **Eigene Korrektur:** Meine frühere Formulierung „bis auf ein Vorzeichen ein Boost“ war ungenau. Dot hat recht: Die Determinante ist −1, umgekehrt werden muss genau ein Anschluss.

## Ersatz im Text

Statt der Aussage, dass Energie und Weg das Vorzeichen offenlassen, genügt:

> For the unmodified connection a constant drive gives zero stationary reflection, while a drive reversing sign in every round trip gives −24/25. These are the resonant and antiresonant responses of one Fabry-Pérot cavity. An added reflection interchanges them.

Mein Satz und meine Lemmas brauchen eine Prüfung durch Dot oder ChatGPT.

## Nächster Schritt

1. Kette aus drei und mehr Kontakten auf Ω mit unverändertem Transport und Viertelperiode.
2. Prüfen, ob ein ausgezeichneter Antrieb aus K = S − S* folgt, statt ihn zu wählen.

Zuordnung zum offenen Rest von CL-277, keine neue Nummer.
