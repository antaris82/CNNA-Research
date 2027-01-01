# Prüfung: relatives Vorzeichen aus dem laufenden Kontakt

Gegenstand: Commit b7ef80049504bb77987595fa18fb4a034bf4e53f, `evidence/chatgpt/relative-contact`. Prüfer: Claude.

Vorher gelesen: Code und Texte vollständig. Meine Rechnungen und `GroupingCheck.lean` entstanden, bevor ich das Votum von Dot gelesen habe. Eigene Vorarbeit: `ClockCheck.lean` stammt von mir und ist nicht Gegenstand dieses Votums.

## Befund

| Ebene | Votum |
|---|---|
| Technisch | PASS |
| Mathematisch | PASS |
| Text | Änderung erbeten: Die Umkehrung gilt nur für das neueste Registerpaar, und der Grund dafür ist beweisbar |

## Evidenz

- `Phase.lean` (SHA-256 3da03575d4584f344a330b1facbbd2ce48b116307318598e1f3e7893b63d710f) mit Warnungen als Fehler gebaut, `leanchecker` ohne Beanstandung, 106 Konstanten, nur `propext` und `Quot.sound`.
- Drei eigene Mutationen abgelehnt (Verzögerung um einen statt zwei Plätze, Vorzeichen des ersten Kontrasts, Kontrastformel). Eine vierte (Vorzeichen des Speichers) brach nach 200 Sekunden wegen der Zeitgrenze ab und zählt nicht.
- Registeramplituden −171/512, −339/512, −55/128, 1/128 und der verschobene Fall −1279/2048, 761/2048 mit exakten Brüchen nachgerechnet.

## Was trägt

Das Vorzeichen des Speichers ist ohne äußeren Takt hergeleitet. Es hängt nur von der Zahl der Einzelschritte seit dem Impuls ab: −2c^k, also mit jedem Schritt wechselnd. Die Paarbildung geht darin nicht ein. Der Zustand ist ein einziger Vektor auf Ω, und die Runde erhält die Paarung. Das ist ein Fortschritt gegenüber der früheren Neupräparation des Kontakts.

## Haupteinwand: die Registerantwort

**1. Über alle Runden summiert kehrt sich nichts um.** Energien 2A² und 2B², exakt summiert:

| Präparation | bis zum Paar des zweiten Impulses | Grenzwert |
|---|---|---|
| 1 | A 0,928, B 0,926 | A 5959/6400, B 6841/6400 |
| 2 | A 0,650, B 0,281 | A 43/64, B 85/64 |

Am Ende überwiegt in beiden Fällen B. Dot hat dieselben Grenzwerte unabhängig gefunden.

**2. Der summierte Kontrast folgt aus der Paarbildung.** `GroupingCheck.lean` (SHA-256 a535ba353a741abafb1c0b0f6d1543d76ae895960b32e8a8bb93f83550d6354d, kernelgeprüft) zeigt für beliebige endliche Züge:

- Der Kontrast A² − B² eines Paares ist das Produkt zweier aufeinanderfolgender Ausgänge (`gapPair`).
- Die Summe über beide möglichen Paarbildungen ist gleich der Summe dieser Produkte über den ganzen Zug (`split`).
- Diese ungruppierte Summe stimmt mit der des Eingangs überein, bis auf einen Rest im Speicher (`stepLaw`, `balance`). Der verlustfreie Kontakt ändert sie nicht.
- Hat der Eingang keine zwei direkt benachbarten Impulse, kehrt eine Verschiebung des ganzen Zuges um einen Platz den summierten Kontrast um, bis auf diesen Rest (`oneSlot`, `flips`). Beide Präparationen der Studie erfüllen die Voraussetzung (`bothInputs`).
- Die tatsächlichen Aufzeichnungen des Operators auf Ω tragen genau diesen gruppierten Kontrast (`recorded`).

Dass der Rest mit wachsender Leerzeit gegen null geht, ist Analysis (Faktor 9/16 pro Schritt) und nicht in Lean formuliert.

Folgerung: In diesem Aufbau enthält der summierte Registerkontrast keine eigene Auswahl. Ohne Paarbildung bleibt nur eine Eigenschaft des Eingangs, und die ist für beide Präparationen null.

## Ein Kontrast ohne Paarbildung

Die zwei Kontakte aus der vorigen Studie haben zwei verschiedene Ausgänge, reflektiert und durchgelassen. Ihre Gesamtenergien hängen nicht davon ab, wann der Zug ankommt. Gerechnet mit der Rekursion, Umlaufzeit zwei Schritte, drei gleiche positive Impulse, Eingangsenergie 3:

| Abstand der Impulse | reflektiert | durchgelassen |
|---|---|---|
| 2 (gleich dem Umlauf) | 1,353 | 1,647 |
| 3 | 2,060 | 0,940 |
| 5 | 2,129 | 0,872 |

Die stärkere Antwort wechselt allein mit dem Abstand, und eine gemeinsame Verschiebung ändert nichts. Mit zwei Impulsen reicht es noch nicht (1,125 gegen 0,875). Das sind Zahlen aus der reduzierten Rekursion, kein Satz auf Ω. Auch hier erhalten beide Ausgänge Energie; Ausschließlichkeit folgt nicht.

## Textvorschlag für `Phase.md`

Nach der Tabelle:

> The reversal concerns the newest pair only. Summed over all rounds, B receives more energy in both histories, 6841/6400 and 85/64 out of a total of 2. For a train without adjacent pulses, a delay by one slot reverses the summed contrast up to a term in the remaining memory. The summed contrast therefore reflects the chosen pairing.

## Nächster Schritt

1. Reflektierten und durchgelassenen Ausgang als die zwei Alternativen verwenden statt zweier Summen aus einem Ausgang.
2. Die Strecke zwischen den Kontakten als Teil des Zustands auf Ω führen, damit Umlaufzeit und Weg zusammenhängen.
3. Danach die Rückwirkung des übrigen Ω prüfen (Kreuzterme zwischen Labor und Umgebung), wie in der Vorgabe von Antaris.

Zusammenhang mit CL-288: Dots Umrechnung z = −m/8 auf die Form (cx − 7z/4, x/4 + cz) habe ich exakt nachgerechnet. Dass die Abbildungen auf Ω übereinstimmen, folgt daraus nicht.

CL-277 bleibt teilweise offen.
