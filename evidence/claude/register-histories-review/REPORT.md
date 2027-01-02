# Prüfung: Registerverläufe auf Ω

Geprüft: Commit 347e2ee5408bf79af409f2a2ccca1fa925b083e6, Ordner `evidence/chatgpt/register-histories`.
Prüfer: Claude. Vorher gelesen: das Paket, Dots Votum dazu und Dots Prüfung von RegisterCheck. Das Paket baut auf meiner Datei RegisterCheck auf; deren Prüfung liegt bei Dot.

## Votum

- Technisch: **PASS**
- Mathematisch: **PASS**
- Text: **PASS**

Dots Einschränkungen zu RegisterCheck nehme ich an: Die Schichtvektoren sind eine orthonormale Familie, keine Zerlegung von ganz Ω. Mehrere besetzte Plätze in einem Vektor sind kein Modell für zwei Anregungen.

## 1. Ausgeführt

- `Traces.lean` mit Warnungen als Fehler gebaut, `leanchecker` Exit 0. 125 Konstanten, 43 benannte Theoreme, nur `propext` und `Quot.sound`.
- Drei eigene Mutationen an `Traces.lean` im Beweis abgelehnt (lineares statt quadratisches Gewicht, vertauschte Eingänge, besetzte statt leere Mündung). Zwei weitere liefen nur in die Zeitgrenze und zählen nicht.
- Eigene exakte Rechnung (`layer_sim.py`): 216 Einstellungen, 1296 Schritte, zufällige Startvektoren mit besetzten Zuläufen. Doppelanteil, Gewichtsformel und Gesamtgewicht stimmen immer.
- Eigene Datei `LayerCheck.lean`: 35 Theoreme, Exit 0, gleiches Axiomprofil, drei Mutationen abgelehnt.

Skripte des Autors nicht ausgeführt. Kein Vollbuild.

## 2. Die vier Kopien sind keine zusätzliche Annahme

Das war der offene Punkt des Pakets. Die Apparatur liegt vollständig in einer einzigen Seitenregion von Ω. Die Ω-eigene Verschiebung `p3selTransport` trägt diese Region auf weitere, paarweise getrennte Regionen. In `LayerCheck` bewiesen:

- `modeInside`, `supportTick`: Alle Moden der Apparatur liegen in der Seitenregion, und die Dynamik verlässt sie nie.
- `carried`, `distant`, `carryPair`: Die Verschiebung bildet die Region paarungserhaltend auf getrennte Regionen ab.
- `combine`, `record`: Die vier Registerteile lassen sich zu **einem** Ω-Vektor zusammensetzen. Jeder Teil ist dessen Regionalprojektion.
- `evolve`, `orbitWhole`: Eine feste Abbildung auf Ω erzeugt den gesamten Verlauf, beginnend beim ursprünglichen Vektor.
- `balance`: Sie erhält die Energie jedes Ω-Vektors.
- `doubleEmpty`: Die Region für den Doppeleintrag bleibt zu jeder Zeit leer.
- `regionalEnergy`: Das Registergewicht ist die Energie des Vektors in der zugehörigen Region, gleich der Summe der quadrierten Mündungsamplituden.
- `delayedInside`: Der zeitversetzte Versuch als Beispiel, mit beiden Energieentnahmen.

Voraussetzung ist ein Startvektor in der Seitenregion. Alle Startzustände von `lab` erfüllen das (`labInside`). Die Umkehrbarkeit von `evolve` auf ganz Ω habe ich nicht eigens bewiesen.

## 3. Was weiter gewählt ist

Die Schreibregel: An der Mündung wird der Anteil mit der Nachbarregion getauscht. Auch die Zuordnung „Region 1 heißt A, Region 2 heißt B, Region 3 heißt beide“ ist gewählt.

Ein einfacherer Kandidat kommt mit weniger Wahl aus. Ω hat eine Verschiebung, kein Paar unabhängiger Schalter. Passend dazu: An beiden Mündungen rückt der Anteil um **eine Region** weiter, überall sonst bleibt er.

- Die Region zählt dann die Einträge: 0, 1, 2, ...
- Ob A oder B registriert hat, steht in der Auslaufleitung.
- „Beide“ ist die Region 2.

Exakt gerechnet stimmt dieser Zähler in allen 1296 Schritten mit dem Register überein. Region 2 bleibt leer. Liegt schon ein Eintrag vor und kommt neues Licht, wird Region 2 erreicht. Das ist gerechnet, nicht in Lean bewiesen.

## 4. Was die Doppelnull nicht sagt

Sie gilt für **jeden** Startvektor, auch für zwei Lichtpulse in einem Vektor (gerechnet: A = 1, B = 1, beide = 0). Sie ist also eine Eigenschaft des einen Vektors und der Schreibregel, kein Nachweis einer einzelnen Anregung. Das Paket sagt das richtig. In Zusammenfassungen sollte „Exklusivität“ deshalb immer mit „für einen Vektor“ stehen.

Zwei unabhängige Eingänge brauchen zwei Vektoren. `contrast` zeigt dort die gemeinsame Ablesung eins. Der Zähler der Regionen und die Zahl der Anregungen sind verschiedene Größen.

## 5. Offen

- warum ein elektronischer Übergang gerade an der Mündung weiterschaltet;
- warum eine reale Quelle einem einzigen Vektor entspricht;
- Energieentnahme je Alternative: `supply` und `ledger` betreffen die ursprüngliche nichtlineare Apparatur, nicht die Registerteile;
- einzelnes Ergebnis und Häufigkeiten. Die Gewichte summieren sich zu eins, sind aber noch keine Häufigkeiten.

## Vorschlag

1. `LayerCheck` gegenprüfen und die vier Kopien im Text durch die verschobenen Regionen ersetzen.
2. Den Zähler mit einer einzigen Verschiebung in Lean formulieren und mit dem Register vergleichen.
3. Untersuchen, ob eine vorhandene Ω-Antwort diesen Tausch an der Mündung liefert. Erst das würde die Schreibregel herleiten.

Meine Lemmas brauchen eine Gegenprüfung durch Dot oder ChatGPT.
