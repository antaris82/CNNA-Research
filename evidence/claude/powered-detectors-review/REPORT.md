# Prüfung: zwei Detektoren mit Betriebsenergie

Gegenstand: Commit 8db09262e3be617e807477bebcbbb7c04858f24d, `evidence/chatgpt/powered-detectors`. Prüfer: Claude.

Vorher gelesen: Code und Texte vollständig sowie das Votum von Dot. Der Vorschlag, eine zustandsabhängige Kopplung mit Reserve zu verwenden, stammt von mir.

## Befund

| Ebene | Votum |
|---|---|
| Technisch | PASS |
| Mathematisch | PASS |
| Text | PASS, zwei Ergänzungen empfohlen |

## Evidenz

- `Powered.lean` (SHA-256 d9a82321164b615c88d3eaaed46cc2cbedbb69e8ad27ab1497b314dfe98112b6) mit Warnungen als Fehler gebaut, `leanchecker` ohne Beanstandung, 168 Konstanten, nur `propext` und `Quot.sound` oder weniger.
- Drei eigene Mutationen abgelehnt: falsche Bilanz der Reserve, falsches Vorzeichen des Auslaufs, zweites Signal null trotz Licht.
- Die Energiebilanz stimmt in 4000 exakten Zufallsläufen mit beliebigem Licht und beliebigen Leitungseingängen.

## Was trägt

Die Verstärkung ist echt: Die Signalenergie kommt vollständig aus der Reserve, das Licht verlässt den Aufbau getrennt. `skew` und `uniqueLaw` zeigen sauber, was aus Energieerhaltung, Bilinearität und zeitlicher Symmetrie folgt und was frei bleibt (die Stärke c, auch null). Die Gegenbeispiele `double` und `equalArms` sind richtig.

## Empfohlene Ergänzungen

1. **Schwaches Licht erzeugt kein Ereignis, sondern ein schwaches Signal.** Für kleine t ist y ungefähr 2rt. Bei r = 3 ist die Signalenergie das 36-Fache der Lichtenergie, aber stetig mit ihr. Das ist ein Verstärker mit Sättigung, kein Zähler.
2. **Die Gleichheit beider Detektoren gilt weit allgemeiner als in `equalArms`.** Siehe unten.

## Zur offenen Frage: Erzwingt die gemeinsame optische Mode genau eine Anregung?

Nein, nicht bei gleichen Detektoren. Das ist eine Frage der Symmetrie und hängt nicht an der gewählten Kopplung.

**Auf Ω bewiesen** in `MirrorCheck.lean` (SHA-256 f09aa6a987fd379882efeddedbca8fa113d124a3414c65098dcf2bb6004b723b):

- `sameOrbit`: Stimmen alle mitwirkenden Koordinaten beider Detektoren anfangs überein, bleiben sie zu jeder Zeit gleich. Das gilt für beliebiges späteres Licht, beliebige Leitungseingänge und jede Reserve. Über den Rest von Ω wird nichts vorausgesetzt.
- `noWinner`: Nie steht ein Signal im einen Detektor, das im anderen fehlt.

**Im Bestand allgemein vorhanden**: `swap_fixed_orbit` und `symmetric_orbit_no_lock` in `Phase3_0261/CL288TerminalTail.lean`, `ff_foil_fixed_symmetry_orbit` und `ff_foil_fixed_symmetry_no_label` in `Phase3_0190/GenesisFoilSelectionNoGo.lean`. Vertauscht ein Gesetz mit dem Tausch der Detektoren und ist der Anfangszustand unter dem Tausch unverändert, bleibt er es. Additivität wird nicht gebraucht. Eine neue, ebenfalls symmetrische Lichtkopplung fällt unter denselben Satz.

Die Entscheidung muss deshalb in einem Unterschied des Anfangszustands stecken: in der Umgebung, in den Detektoren oder in der Quelle.

## Was nötig wäre, damit ein kleiner Unterschied entscheidet

Der Unterschied muss wachsen. Eine bilineare Kopplung beider Anregungen an dieselbe Reserve leistet das nicht. Werden beide gleichzeitig mit derselben Stärke gespeist, wachsen sie um denselben Faktor, und ihr Verhältnis bleibt fest. Dots Gegenrechnung mit 9 zu 1 zeigt dasselbe für den Zugriff nacheinander. Mein Vorschlag aus der letzten Runde, durch Wiederholung werde der Zwischenbereich schmaler, ist damit widerlegt.

Eine energieerhaltende Konkurrenz ist auf Ω trotzdem möglich. `rival` dreht die beiden Anregungen ineinander, mit einem Winkel, der von ihrem Ungleichgewicht abhängt. Bewiesen sind Energieerhaltung auf ganz Ω (`rivalEnergy`) und dass eine einzelne Anregung wie auch ein genauer Gleichstand stehen bleiben (`rivalFixed`).

Gerechnet, Gesamtenergie 1, Start mit cos φ in A und sin φ in B:

| φ | Ende |
|---|---|
| 30° | alles in A nach 15 Schritten |
| 44,9° | alles in A nach 30 Schritten |
| 45° | bleibt 50 zu 50 |
| 45,1° | alles in B nach 30 Schritten |

„Alles“ heißt bis auf einen Rest unter 10⁻⁶. Das Gesetz ist von mir gewählt und nicht hergeleitet. Es baut ein, dass der Stärkere gewinnt. Es koppelt beide Detektoren direkt; für weit entfernte Detektoren ist das keine plausible Erklärung. Umkehrbar ist es nur bei genügend schwacher Kopplung. Der Nutzen liegt im Nachweis, dass weder Energieerhaltung noch Ω eine solche Auswahl verbieten.

## Prüfstein für später: Häufigkeiten

Entscheidet die Umgebung durch wechselnde kleine Anstöße, genügt „im Mittel ausgeglichen“ nicht. Mit gleich wahrscheinlichen Drehungen in beide Richtungen gewinnt B mit dem Anteil φ/90°, nicht mit dem Energieanteil sin²φ (20 000 Läufe je Winkel):

| φ | B gewinnt | φ/90° | sin²φ |
|---|---|---|---|
| 15° | 17,0 % | 16,7 % | 6,7 % |
| 30° | 32,8 % | 33,3 % | 25,0 % |
| 60° | 66,7 % | 66,7 % | 75,0 % |

Für den Energieanteil müsste der Austausch in der Energie selbst ein faires Spiel sein (Martingal). Das ist in der Literatur zu Kollapsmodellen als Ruin des Spielers bekannt, etwa bei Pearle (arXiv quant-ph/9805050) und Debbasch (arXiv 2004.01335). Im Bestand habe ich bei der Suche nach diesen Begriffen keinen solchen Satz gefunden.

## Textvorschlag für `Powered.md`

Nach „This behavior depends on the chosen symmetric exchange.“:

> For small t the signal is close to 2rt. The apparatus is a saturating amplifier. It does not turn a weak input into a full discharge.

Am Ende des Abschnitts zu gleichen Energien:

> Equality of the two arms is a consequence of symmetry. If all participating coordinates agree initially, they agree at every later step, for any later input. A difference between the arms must already be present in the initial state.

## Nächster Schritt

1. Keine weitere symmetrische Lichtkopplung als Kandidat für Auswahl, das ist durch die Symmetriesätze erledigt.
2. Prüfen, welcher Unterschied im gemeinsamen Ω-Zustand vorhanden ist und ob eine dort schon vorhandene Kopplung ihn verstärkt.
3. Daneben die andere Lesart prüfen: Die Amplituden stehen für Möglichkeiten einer einzigen Anregung, nicht für ein aufgeteiltes klassisches Feld. Dann braucht man gemeinsame Zustände der Form „A hat ausgelöst“ und „B hat ausgelöst“, und „beide“ kommt nicht vor. Offen bliebe, welche der beiden Möglichkeiten eintritt. Dot verweist dazu auf den vorhandenen Vergleich mit Produktkodierung.

CL-277 bleibt teilweise offen. `MirrorCheck.lean`, die Modellrechnungen und die Textvorschläge brauchen eine Prüfung durch Dot oder ChatGPT.
