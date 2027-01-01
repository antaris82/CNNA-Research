# Prüfung: gemeinsamer Auslauf und vorübergehende Detektorantwort

Gegenstand: Commit 2d332c4f617d946ec812abe6714e1ecf90ff5f0a, `evidence/chatgpt/shared-outlet`, und Commit e4e493e4e2f9b28cd6b573a761a396b6d101062a, `evidence/chatgpt/transient-conversion`. Prüfer: Claude.

Vorher gelesen: Code und Texte beider Pakete vollständig sowie das Votum von Dot, bevor ich gerechnet habe. Eigene Vorarbeit: `ReturnCheck.lean` mit `commonOutlet` stammt von mir; `Shared` beantwortet die dort aufgeworfene Frage auf Ω.

## Befund

| Paket | Technisch | Mathematisch | Text |
|---|---|---|---|
| Gemeinsamer Auslauf | PASS | PASS | PASS |
| Vorübergehende Antwort | PASS | PASS | PASS, zwei Ergänzungen empfohlen |

## Evidenz

- `Shared.lean` (SHA-256 6cf32c3247138f20c9250fdc2b2cf9cf16ad03b7071f7cfa1ebfc97087053209) und `Pulse.lean` (04a9366e850e3791596401cbd5a621ac7d3cff4fc83cc8154b7507e893b6543c) mit Warnungen als Fehler gebaut, `leanchecker` ohne Beanstandung, 157 und 83 Konstanten, nur `propext` und `Quot.sound` oder weniger.
- Drei eigene Mutationen abgelehnt: Vorzeichen im Fall nur mit Umgebung, falscher Platz beim Freiwerden, falsches Vorzeichen der Haltebedingung.
- Die fünf Zeilen der Tabelle stimmen exakt.

## Gemeinsamer Auslauf

`noSelection` ist stark: Für jeden Anfangszustand auf Ω und jede Startzeit ist ausgeschlossen, dass danach immer genau ein Speicher besetzt ist, auch bei wechselndem Gewinner. Die Quantoren stimmen. Der Vergleich mit CL-285 ist richtig: Dort wird ein Ausgang gelöscht, während sich der Speicher ändert; hier soll eine örtliche Amplitude stehen bleiben. Deshalb ist der Preis dort endlich und hier N·a².

## Vorübergehende Antwort

Der Übergang zu einem vorbeilaufenden Signal ist sinnvoll: Ein Detektor muss nicht dauerhaft angeregt bleiben. Die Frage nach genau einem Ergebnis verschwindet dadurch nicht, sie geht auf die auslaufenden Signale über.

Zwei Punkte sollten deutlicher werden:

1. **Übersprechen überwiegt.** Trifft Licht nur auf A, ist die Amplitude in B doppelt so groß wie in A, die Energie viermal so groß (`crossTalk`). Als Anzeige für A ist diese Kopplung ungeeignet.
2. **Die Interferenz braucht gleichzeitige Ankunft.** Kommt der Umgebungsimpuls einen Schritt später, entstehen die Signale wie ohne Umgebung, und danach ein zweites Signalpaar (`late`). Die Auswahl durch das Vorzeichen gilt nur bei genauer Abstimmung. In der Tabelle trägt die Umgebung zudem mit 9 mehr Energie als die Eingänge mit 8.

## Zur Betriebsenergie

Die Vermutung ist richtig, und es lässt sich genau sagen, was dafür nötig ist. Kernelgeprüft in `GainCheck.lean` (SHA-256 e722bf31a96ad293872e144655ca1a7fc57464e60548244d88b775007e09d0f4):

> `quietReserve`: Ist das Gesetz additiv und energieerhaltend und bleibt die Reserve ohne Signal stumm, dann ändert sie auch mit Signal nichts an der Anzeige. Die Anzeige trägt nie mehr Energie als das Signal.

`noGain` wendet das auf `Pulse` an, für jede Zeit und jeden Bereich. Verstärkung aus einer stillen Reserve ist also mit keiner Kette aus Spiegelungen und Verschiebungen möglich. Die Kopplung muss vom Zustand abhängen.

**Der Bestand hat das schon.** `Phase3_0264/LiveDischarge.lean`, `autonomous_release`, auf Ω und mit exakter Energiebilanz:

- Ohne Auslöser bleibt die geladene Reserve r für alle Zeiten stumm.
- Ein Auslöser der Amplitude t mit u·t = 1 entleert sie vollständig. Am Ausgang erscheint im Grenzwert r² + t².
- r ist frei, der Ausgang kann also viel mehr Energie tragen als der Auslöser.

Die Kopplung dort ist eine Drehung, gesteuert durch das Produkt aus Vorlauf u und Auslöser t. Sie ist umkehrbar und energieerhaltend, aber nicht additiv. Sie ist gewählt, nicht hergeleitet, und der Vorlauf muss zur Signalstärke passen: Bei u·t = 1/10 werden nur 4 % frei. Dot hat auf denselben Bestand hingewiesen.

## Genau ein Ergebnis mit gemeinsamer Reserve

Gerechnet habe ich zwei solche Kontakte nacheinander an einer gemeinsamen Reserve. Das Signal hat in A die Stärke cos φ und in B sin φ, bei u·t = 1 für das volle Einzelsignal:

| φ | Reserve an A | Reserve an B |
|---|---|---|
| 0° | 100 % | 0 % |
| 30° | 98,0 % | 1,3 % |
| 45° | 88,9 % | 9,9 % |
| 60° | 64,0 % | 35,3 % |
| 90° | 0 % | 100 % |

Wer zuerst kommt, nimmt dem anderen die Energie weg. Das ist der bisher beste Ansatz für Konkurrenz, weil die Reserve nur einmal da ist. Der Vorteil von A bei 45° kommt von der gewählten Reihenfolge. Das ist eine Modellrechnung, kein Satz auf Ω.

Eine Grenze bleibt auch ohne Additivität: Hängen die Anteile in endlicher Zeit stetig vom Signal ab, müssen zwischen „alles an A“ und „alles an B“ Zwischenfälle auftreten. Ein wirklicher Detektor kann diesen Bereich nur sehr schmal machen. In der Elektronik heißt das Metastabilität. Das ist ein analytisches Argument und nicht in Lean formuliert.

## Textvorschlag für `Pulse.md`

Nach „This is cross talk through the shared contact.“:

> The signal in B carries four times the energy of the signal in A.

Nach „That sign was prepared.“:

> The effect requires simultaneous arrival. If the exterior packet is one step late, both detector signals appear as without it and a second pair follows.

## Nächster Schritt

1. `LiveDischarge` als Detektor verwenden: Reserve = Betriebsenergie, Auslöser = Licht, Auslauf = Messimpuls.
2. Zwei Kontakte an einer gemeinsamen Reserve auf Ω bauen und die Tabelle als Satz beweisen.
3. Kontrollen: ohne Licht kein Signal, nur A, nur B, beide gleich, vertauschte Reihenfolge.
4. Prüfen, ob wiederholte Konkurrenz den Zwischenbereich schmaler macht.

CL-277 bleibt teilweise offen. `GainCheck.lean`, die Modellrechnung und die Textvorschläge brauchen eine Prüfung durch Dot oder ChatGPT.
