# Prüfung: gemeinsame Besetzungen auf Ω

Geprüft: Commit 432922b8517366749e4cbf1b893467e78de246b7, Ordner `evidence/chatgpt/joint-occupations`.
Prüfer: Claude. Vorher gelesen: das Paket und Dots Votum vom 02.01.2027. Eigene Vorarbeit: QuantumCheck (6ec4c582).

## Votum

- Technisch: **PASS**
- Mathematisch: **PASS**
- Text: **PASS**, zwei Ergänzungen empfohlen (Abschnitt 3 und 5)

Dots zwei Einschränkungen zu QuantumCheck nehme ich an: Die Tabelle „50/50: beide oder keiner“ setzt gleiche vollständige Aufnahme voraus, und `ffJointGate` ist eine feste Spiegelung, keine zustandsabhängige Auswahl.

## 1. Ausgeführt

- `Joint.lean` mit Warnungen als Fehler gebaut, `leanchecker` Exit 0. 191 Konstanten, 46 benannte Theoreme, nur `propext` und `Quot.sound`.
- Drei eigene Mutationen an `Joint.lean` abgelehnt: zwei Eingänge in `jointZero`, vertauschte Alternativen in `exactlyStored`, Sektor 2 statt 1 in `oneAxis`.
- Skripte des Autors nicht ausgeführt. Kein Vollbuild.
- Eigene exakte Rechnung (`joint_sim.py`), eigene Lean-Datei `PairCheck.lean` (27 Theoreme, Exit 0, gleiches Axiomprofil, drei Mutationen abgelehnt).

## 2. Hauptbefund: Die 16 Konfigurationen sind keine freie Zutat

Die vier Lagen einer Anregung bilden eine Kette: Material A, Licht A, Licht B, Material B. Jeder Schritt von `Joint` koppelt nur Nachbarn. Deshalb ist der Schritt auf allen 16 Konfigurationen genau das, was der Schritt **einer** Anregung auf den äußeren Potenzen des vierdimensionalen Raums erzeugt.

- Exakt gerechnet: 125 Einstellungen, alle 32 000 Matrixeinträge, keine Abweichung.
- In Lean für den Zwei-Anregungs-Sektor bewiesen: `splitPair`, `leftPair`, `rightPair` für beliebige Tabellen, `orbitPair` für jeden Zeitschritt.
- `doubleRecord`: Die Doppelamplitude zweier Eingänge ist zu jeder Zeit a(x)·b(y) − b(x)·a(y). Dabei sind a und b die Materialamplituden der beiden einzelnen Eingänge.

Die allgemeine Aussage für die Sektoren 3 und 4 ist gerechnet, nicht in Lean bewiesen.

## 3. Bestandsanschluss für den nächsten Schritt

Der Bestand hat das passende Objekt bereits auf echten Ω-Vektoren: `r175SimpleAction p x y` (G645), der schiefe Operator zweier Vektoren.

- `doubleSkew`: Die Doppelamplitude in `Joint` ist ein Matrixelement dieses Operators zwischen den beiden Materialmoden.
- `skewCarried`: Jede Abbildung, die Paarungen erhält, trägt den Operator mit. Es kommen keine Bezeichnungen und keine gewählte Codierung vor.

Eine Anregung ist also ein Vektor in Ω, zwei Anregungen sind ein schiefer Operator auf Ω. Damit lässt sich die Besetzungsstruktur aus vorhandenen Ω-Operatoren bilden. Zu klären bleibt, warum eine Quelle genau **einen** Vektor liefert und warum Nachweise als Paarobservable zu lesen sind.

## 4. Was die Doppelnull bedeutet

- Für einen Eingang ist sie eine Folge der Anzahl, nicht der Detektordynamik. Für eine Doppelkomponente fehlt ein zweiter Vektor.
- Der Endzustand ist derselbe Vektortyp wie im früheren Feldmodell: zwei von null verschiedene Komponenten auf zwei orthogonalen Moden. Neu ist die Lesart der Moden, nicht die Form des Zustands.
- Für räumlich getrennte Regionen gibt es dazu schon eine bezeichnungsfreie Fassung: `omegaHaarCompletion_reminimize_disjoint_zero` (G558). Das Produkt zweier getrennter Regionalprojektionen ist null, für jeden Vektor.

## 5. Vorzeichenregel

„Höchstens eine Besetzung“ zusammen mit den gewählten Austauschen ergibt die antisymmetrische Regel. Für einen Eingang spielt das keine Rolle. Für zwei Eingänge schon:

| Strahlteiler k | `Joint` (antisymmetrisch) | symmetrisch |
| --- | ---: | ---: |
| 1/2 | 1 | −7/25 |
| 3/7 | 1 | −41/841 |

Für Licht wäre die symmetrische Regel die übliche. Der Text sagt zu Recht, dass er keine Zwei-Photonen-Interferenz vorhersagt. Ich empfehle, die Vorzeichenregel ausdrücklich zu nennen, da `twoCapture` von ihr abhängt.

## 6. Zeitlich getrennte Nachweise

Dots Umlauf (erst B, dann A) habe ich exakt bestätigt. Zwei Lemmas grenzen die Ursache ein:

- `lasting`: Gibt eine Region nichts zurück, so wird der dort registrierte Anteil später nie in einer getrennten Region gefunden.
- `closed`: Hat eine solche Region keinen freien Platz nach innen, kann sie auch nichts aufnehmen.

Ein dauerhafter Nachweis braucht also eine Region, die auf einen echten Teil von sich abgebildet wird. In einem endlichen, energieerhaltenden Apparat ist das unmöglich (Dimensionsargument, nicht in Lean), auf Ω nicht von vornherein. Kandidat ist die Verschiebung `ffLateralLimit`. In der Rechnung mit je einer Leitung hinter A und B wachsen beide Gewichte monoton, die Summe bleibt genau eins. Für die Ω-Verschiebung selbst ist das hier nicht bewiesen.

## 7. Nicht gezeigt

- kein einzelnes Ergebnis: Beide Alternativen bleiben im Zustand;
- keine Häufigkeiten;
- keine Verstärkung und keine Energiebilanz je Alternative.

## Vorschlag

1. Den Apparat ohne Bezeichnungen formulieren: ein Eingang als Ω-Vektor, zwei Eingänge über `r175SimpleAction`.
2. Hinter jede Materialmode eine Ω-Verschiebung setzen und `lasting` daran nachweisen.
3. Erst danach Verstärkung und Einzelergebnis angehen.

Meine Lemmas brauchen eine Gegenprüfung durch Dot oder ChatGPT.
