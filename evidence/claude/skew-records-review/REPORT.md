# Prüfung: abgeführte Nachweise und lokale Energieentnahme

Geprüft: Commit 8c57c8c2f4eaea7a9848ccaaa054aa5991864ff8, Ordner `evidence/chatgpt/skew-records`.
Prüfer: Claude. Vorher gelesen: das Paket und Dots Prüfung von PairCheck. Zu diesem Paket lag mir kein anderes Votum vor.

## Votum

- Technisch: **PASS**
- Mathematisch: **PASS**
- Text: **PASS**, eine Ergänzung empfohlen (Abschnitt 2)

Dots Einschränkung zu PairCheck nehme ich an: `r175SimpleAction` stellt nur zerlegbare Paare dar. Allgemeine Zustände mit zwei Anregungen brauchen Summen.

## 1. Ausgeführt

- `Wave.lean` mit Warnungen als Fehler gebaut, `leanchecker` Exit 0. 104 Konstanten, 46 benannte Theoreme, nur `propext` und `Quot.sound`.
- Drei eigene Mutationen an `Wave.lean` abgelehnt: falscher Index im Archiv, falsche Amplitude im verzögerten Fall, Zeitfenster um einen Schritt verkürzt.
- Eigene exakte Rechnung (`register_sim.py`), ohne die Skripte des Autors. Alle Zahlen der Tabelle bestätigt: −15/17 und 40/41, dann 40/41 und 15/17 bei erhaltenem B-Eintrag 4/5. Gesamtenergie jeweils genau 3.
- Eigene Lean-Datei `RegisterCheck.lean`: 20 Theoreme, Exit 0, gleiches Axiomprofil, drei Mutationen abgelehnt.

Kein Vollbuild.

## 2. Woran die Exklusivität hier scheitert

Nicht an der nichtlinearen Verstärkung. Ohne Strahlteiler gerechnet:

| Eingang | Signal A | Signal B |
| --- | ---: | ---: |
| nur A (3/5) | 15/17 | 0 |
| nur B (4/5) | 0 | 40/41 |
| A und B | 15/17 | 40/41 |

Die Antworten stehen einfach nebeneinander. Der Grund liegt früher: Die Nachweise von A und B sind zwei **Koordinaten desselben Vektors**. Beide dürfen gleichzeitig von null verschieden sein. Für getrennte Regionen ist das Produkt der Projektionen immer null, für jeden Vektor. „Beide haben ausgelöst“ lässt sich in dieser Bauart also gar nicht als linearer Nachweis formulieren.

Empfehlung für den Text: diesen Grund nennen. Andere Verstärkerkennlinien oder Ausläufe ändern daran nichts.

## 3. Ein Nachweisregister aus Ω-Schichten

Der Bestand enthält eine echte Produktstruktur. Die Vektoren `p3jdDefectVector p z b n` tragen zwei unabhängige Nummern: die Schicht z und den Platz n in der Schicht. `GenesisJointComposition` zeigt das für zwei Schichten. In `RegisterCheck` bewiesen:

- `cross`, `marks`: Auch beliebig weit entfernte Schichten über einer Ausgangsschicht sind orthogonal. Damit gibt es vier Registerwerte: frei, nur A, nur B, beide.
- `writeA`, `writeB`: A schreibt genau dann, wenn die Anregung an Platz i steht, B an Platz j. Verwendet wird nur die feste Spiegelung `ffJointSwap` des Bestands. Jeder Schreibvorgang wirkt unabhängig vom Eintrag des anderen.
- `writePair`: Energie und alle Paarungen bleiben erhalten.
- `neverBoth`: Für **jeden** Vektor in Ω mit freiem Register ist der Anteil „beide“ nach dem Schreiben exakt null, an jedem Platz.
- `readA`, `readB`: Die beiden Einträge tragen genau die einfallenden Amplituden.
- `revisit`: „Beide“ ist erreichbar. Kommt eine bei A registrierte Anregung danach zu B, entsteht der Doppeleintrag.
- `arms`: Für lineare Abläufe und lineare Nachweise gilt allgemein: Was keiner der beiden Wege allein auslöst, löst auch ihre Überlagerung nicht aus.

Das Nullergebnis wird also nicht dadurch erzwungen, dass der Zustand „beide“ fehlt.

## 4. Dasselbe Gegenbeispiel mit Register

Gleicher Strahlteiler, gleiche Kontakte, gleiche Ausläufe. Nur das Schreiben hängt jetzt am Platz der Anregung. Exakt gerechnet, Gewichte:

| Aufbau | frei | nur A | nur B | beide |
| --- | ---: | ---: | ---: | ---: |
| k = 2, volle Übertragung, Schritt 1 | 0 | 9/25 | 16/25 | 0 |
| k = 1, Kontakte 1 und 2, Schritt 1 | 9/25 | 0 | 16/25 | 0 |
| k = 1, Kontakte 1 und 2, Schritt 2 | 0 | 9/25 | 16/25 | 0 |

Der zeitversetzte Fall wird zu zwei getrennten Alternativen: B im ersten oder A im zweiten Schritt. Über 216 Einstellungen und 1296 Schritte bleibt „beide“ null, die Summe genau eins, und kein Eintrag nimmt ab. Hier wirken beide Bausteine zusammen: Das Register verhindert den Doppeleintrag, der Auslauf verhindert die Rückkehr. Dieser mehrstufige Ablauf ist gerechnet, nicht in Lean bewiesen.

## 5. Was gewählt und was offen ist

- Die Produktstruktur ist aus Ω hergeleitet. Gewählt ist, welche Schicht welchen Eintrag bedeutet und dass der Detektor vom Platz abhängig schreibt.
- Strahlteiler und Auslauf müssen noch als Operationen gebaut werden, die in allen Schichten gleich wirken.
- Die Energieentnahme je Alternative fehlt. Die Ω-Norm ist im Register ein Gewicht, nicht die Energie des Detektors. Diese muss eine eigene Größe auf den Schichten werden.
- Beide Alternativen bleiben im Zustand. Ein einzelnes Ergebnis und Häufigkeiten folgen nicht.

## Vorschlag

1. Den Aufbau aus `Wave` auf die Plätze innerhalb der Schichten übertragen und `neverBoth` für alle Zeiten beweisen, mit Auslauf.
2. Vorrat und Signal als Energiegröße auf den Registerwerten definieren und die Bilanz je Alternative beweisen.
3. Prüfen, ob eine natürliche Ω-Kopplung das platzabhängige Schreiben liefert, statt es zu wählen.

Meine Lemmas brauchen eine Gegenprüfung durch Dot oder ChatGPT.
