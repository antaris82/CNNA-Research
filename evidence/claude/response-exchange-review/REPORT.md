# Prüfung: Energieaustausch aus dem Antwortoperator und frische Vorratseinheiten

Geprüft: Commit e5c1d79fd591a708e7170a6865f5224cfd01f69e, Ordner `evidence/chatgpt/response-exchange`.
Prüfer: Claude. Vorher gelesen: das Paket und Dots Hinweise zu den Originalarbeiten (Kommentar 8302519142). Das Paket baut auf meiner Datei GapCheck auf; deren Prüfung liegt bei ChatGPT und Dot. Dots Votum zu diesem Paket (8302835045) habe ich erst nach meinen Beweisen und Rechnungen gelesen. Er kommt unabhängig auf dieselbe Schwingung.

## Votum

- Technisch: **PASS**
- Mathematisch: **PASS**
- Text: **PASS**, zwei Ergänzungen empfohlen (Abschnitte 2 und 3)

## 1. Ausgeführt

- `Resonant.lean` und `Fresh.lean` mit Warnungen als Fehler gebaut, `leanchecker` Exit 0. 119 und 77 Konstanten, 45 und 19 benannte Theoreme, nur `propext` und `Quot.sound`.
- Drei eigene Mutationen im Beweis abgelehnt (Anteil im ersten Schritt, Anteil im zweiten Schritt, alter Signalplatz). Eine weitere lief in die Zeitgrenze und zählt nicht.
- Eigene exakte Rechnung (`drain_sim.py`): 7/16 und 63/64 bestätigt, beide Randmoden dunkel, Energiebilanz in jedem Schritt erfüllt.
- Eigene Datei `DrainCheck.lean`: 9 Theoreme, Exit 0, gleiches Axiomprofil, drei Mutationen abgelehnt.

Skripte des Autors nicht ausgeführt. Kein Vollbuild.

## 2. Der Austausch ist eine Schwingung, keine Aufnahme

Der übertragene Anteil nach n Schritten ist sin²(nφ) mit cos φ = 2l − 1. Für l = 1/8:

| Schritt | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Anteil im Materiekanal | 43,75 % | 98,44 % | 68,36 % | 6,15 % | 20,68 % | 86,52 % |

Die 98,44 % sind also kein Endzustand. Die Anregung kehrt fast ganz ins Licht zurück. Nach Dots Rechnung wird der Anteil nach dem Start nie wieder genau null oder eins; er verweist dafür auf `R235_ResponseNonperiodic` im Bestand.

Das erklärt auch die dunklen Randmoden: Bei l = 0 und l = 1 ist W nur −1 oder +1, es gibt keine Drehung. Maßgeblich ist der Drehwinkel, nicht die Höhe des Energiewerts.

## 3. Die Regionenwahl ist ein Parameter

Der Wert 7/16 folgt ohne einstellbare Zahl, **sobald** ein Regionenpaar gewählt ist. Der Bestand hat unendlich viele Paare (`r249C_lambda_closed`):

| Regionen | Tiefe | l | erster Anteil |
| --- | ---: | ---: | ---: |
| 2 und 3 | 1 | 1/8 | 7/16 |
| 2 und 3 | 2 | 5/32 | 135/256 |
| 2 und 4 | 1 | 1/6 | 5/9 |
| 3 und 4 | 1 | 2/27 | 200/729 |

Der erste und dritte Wert für l sind in `pairs` kernelgeprüft, die anderen gerechnet. Für eine Aussage über Detektoren braucht es einen Grund, warum gerade dieses Paar vorliegt.

Zur Mehrdeutigkeit der Energieform: E₊ und E₋ sind nur zwei Beispiele. Auch jedes nichtnegative Polynom in W + W⁻¹ gibt eine erhaltene Form. Die Erhaltung allein zeichnet keine Energie aus.

## 4. Zur nächsten Frage: Rückwirkung

Was geschieht, wenn die Materieanregung beim Auslesen abfließt? Dazu in `DrainCheck` bewiesen:

- `budget`: Für jede Apparatur der `Wave`-Reihe bleibt die Summe aller quadrierten Einträge an einer Station unter dem Anfangsgewicht. Mit Abfluss ist das Gesamtsignalgewicht begrenzt. Ohne Abfluss ist es das nicht: Im jetzigen Modell summieren sich die Ablesungen schon nach 5 Schritten auf das 2,37-Fache.
- `waiting`: Ohne Strahlteiler bilden die quadrierten Einträge eine geometrische Folge, also ein exaktes Zerfallsgesetz.
- `drained`: Nimmt man bei der mittleren Ω-Mode den Materieanteil nach jedem Schritt heraus, ist der nächste Anteil genau 9/16 des vorigen. Die Folge ist 7/16, 63/256, 567/4096, ... mit Summe eins.

Aber:

- `twoEntries`: Bei teilweisem Abfluss ist auch der **zweite** Eintrag von null verschieden. Abfluss allein verhindert keine zweite Signalbildung, solange der Verstärker auf die Amplitude reagiert.

Die Ausschließlichkeit entsteht erst mit dem Register. `countAgrees` zeigt, dass kein Anteil zweimal gezählt wird, wenn nichts zurückkommt. „Eintrag in Schritt 1“ und „Eintrag in Schritt 2“ sind dann getrennte Alternativen mit den Gewichten 7/16 und 63/256. Beide Bausteine werden gebraucht.

In `drained` ist das Herausnehmen durch einen neuen Startzustand beschrieben. Ein echter Ω-Auslauf für den Materiekanal ist noch zu bauen.

## 5. Offen

- Licht und Materie sind Summe und Differenz zweier gegenläufiger Kopien. Ein räumlicher Ort der beiden Kanäle in Ω fehlt.
- Der Austausch läuft innerhalb eines Werts. Ein Übergang zwischen verschiedenen Werten fehlt. Auch bei Nakazato und Pascazio ist die Lücke vorgegeben, wie Dot anmerkt.
- einzelnes Ergebnis und Häufigkeiten.

## Vorschlag

1. An den Materiekanal einen Ω-Auslauf anschließen und die Folge 7/16 · (9/16)ⁿ dort beweisen.
2. Den Verstärker an das Register statt an die Amplitude koppeln, mit einer Vorratseinheit je Eintrag.
3. Ein Auswahlprinzip für das Regionenpaar suchen, bevor Zahlen gedeutet werden.

Meine Lemmas brauchen eine Gegenprüfung durch Dot oder ChatGPT.
