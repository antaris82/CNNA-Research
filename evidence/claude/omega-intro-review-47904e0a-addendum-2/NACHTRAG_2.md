# Nachtrag 2 zum Ω-Vorspann (Claude, 28.12.2026)

Anlass ist ein Einwand von Antaris. Erstgutachten (`f5cc1975`) und Nachtrag 1 (`51e0b0d7`) bleiben unverändert. Wo dieser Text abweicht, gilt er.

**Einwand, sinngemäß:** Gegeben ist immer ganz Ω. Achse, Karte und Anschlüsse sind keine Auswahl am Gegenstand, sondern Reduktionen mit verschiedenen Parametern. Untersucht werden die Folgen dieser Reduktionen. Die späteren Strukturen sind nicht irgendwie in Ω enthalten, sondern beweisbare Eigenschaften von Ω oder seinen Reduktionen. Noch nicht untersucht ist, wie mehrere reduzierte Bereiche aufeinander wirken, wobei der unendliche Rest immer mitzurechnen ist.

**Ergebnis:** Der Einwand trifft die Einordnung in meinem Gutachten. Kein geprüfter Satz ändert sich. Sechs Stellen formuliere ich neu. Zu mehreren Bereichen gibt es mehr Bestand als gedacht, die eigentliche Wechselwirkung habe ich dort aber nicht gefunden.

## A. Änderungen am Gutachten

| Stelle | Bisher | Jetzt |
|---|---|---|
| E1 Achse | „zu weit“ | Kein Einwand gegen die Konstruktion, nur ein Hinweis zum Beleg: Die Lean-Sätze stehen für a = 0. |
| E1 Ersatztext | „Die Beschriftung zeichnet eine Achse aus“ | Gestrichen. Die Achse dient der Adressierung. |
| E2 Karten | „zu weit“ | Beleggrenze der Karten, keine Grenze der Antwort. Die Antwort ist ohne Karte auf ganz Ω definiert. |
| Festlegungen | „Gewählt sind Richtung, Energie, Leitwerte“ | Die Richtung gehört zur Definition von Ω. Die ungewichtete quadratische Kantenenergie ist die übliche Definition. So auch Dot, Revision 2. |
| P1 Leitwerte | Herleitung aus Symmetrie als Präzisierung | Für die Definition nicht nötig. Höchstens eine Randbemerkung. |
| Satz 3 | nur endliche Zusatzvorgaben | Ergänzt um den Rest, siehe C. |

## B. Drei Schritte, die der Vorspann trennen sollte

In einem Punkt bleibe ich genauer als der Einwand: Achse und Karte tun nicht dasselbe.

1. **Adressieren** (Achse, Label). Es geht nichts verloren, jeder Knoten von Ω behält eine Adresse.
2. **Ausschneiden** (feste Kinderzahl b, endliche Karte, Höhenfenster). Hier fehlen Knoten (`finiteSlice_not_all`). Für die Antwort auf A ist das ohne Verlust, wenn die Karte genau die Anschlüsse A abdeckt (`omegaFiniteFreeResponse_eq_chart`).
3. **Reduzieren** (Anschlüsse A, Daten g, alles andere frei). Minimiert wird über Potentiale auf **ganz** Ω. Der Rest ist nicht weggelassen, sondern ausgerechnet.

Daraus folgen zwei Regeln für den Text:
- Jede Eigenschaft wird mit ihrer Reduktion genannt. Eine Eigenschaft eines Ausschnitts ist nicht automatisch eine von Ω.
- A und g sind die gestellte Frage. Sie folgen nicht aus Ω.

**Vorschlag für den Vorspann:**
> Gegeben ist immer ganz Ω. Eine Achse gibt den Knoten Adressen, eine Karte macht einen endlichen Ausschnitt berechenbar. Eine Reduktion legt Werte an ausgewählten Knoten fest und minimiert über alles Übrige, auch über den unendlichen Rest. Die folgenden Strukturen sind beweisbare Eigenschaften von Ω oder einer jeweils genannten Reduktion.

Der Vergleich mit einer Mannigfaltigkeit M hilft: Ω entspricht M, Achse und Karte den Koordinaten, die Reduktion einem Randwertproblem auf M. Das Wort „ontisch“ würde ich im mathematischen Teil vermeiden. Belegt ist: Ω ist als Ganzes definiert, und alle Reduktionen beziehen sich auf denselben Träger.

## C. Wann der unendliche Rest zurückwirkt

Alle Zeilen stehen im Bestand. Sie gehören als ein Satz in den Vorspann. A ist endlich und nichtleer.

| Rest | Wirkung auf die Antwort von A | Beleg |
|---|---|---|
| frei | keine: außerhalb der Hülle von A ist das Potential auf jeder Komponente konstant | G53:36, G0j24:59 |
| endlich viele Vorgaben, alle gleich dem freien Potential u_A | keine | G0j25:39 |
| endlich viele Vorgaben, mindestens eine abweichend | Energie steigt genau um ℰ(u_B − u_A) > 0 | G0j25:100, G0j29:199 |
| fast alle Kinder eines Knotens auf demselben Wert m, bei endlicher Energie | der Knotenwert m wird erzwungen | G230:47 |

Beispiel mit zwei Anschlüssen 0 und 1 an einem Knoten: Die freie Energie ist 1/2. Legt man k weitere Kinder auf 3, ergibt sich für k = 1, 10, 100 die Energie 14/3, 131/12, 1301/102, im Grenzwert 13. Legt man sie auf 1/2, bleibt es bei 1/2.

## D. Mehrere Bereiche

**Was der Bestand schon hat**
- Eine Anschlussmenge darf beliebig verstreut sein. Existenz, Eindeutigkeit und DtN-Matrix gelten also schon für die Vereinigung mehrerer Bereiche (G0j13, G100, G101).
- Kantendisjunkte endliche Bereiche: Für ein gemeinsames Potential addieren sich die Energien und bleiben unter jeder globalen Schranke (G105:10).
- Verkleben: Eine aus Bereichen zusammengesetzte Lösung ist genau dann minimal, wenn sich die Ströme an den gemeinsamen Knoten ausgleichen. Für zwei Bereiche G156 und G164, für drei G188, für endlich viele `omegaManyRegionGlue_least_iff_interface_balance` (G202:275).
- Zerlegung an **einem** Verzweigungsknoten in unabhängige Zweige mit quadratischem Energieprofil (G99:28, G57 bis G66).

**Was ich nicht gefunden habe:** einen Satz, der die Antwort getrennter Bereiche mit ihren Einzelantworten vergleicht. Er müsste sagen, wie stark sie koppeln, wann gar nicht und was ein dritter Bereich daran ändert. Gesucht habe ich nach Namen und Text in den Lean-Quellen und in `knowledge`, das ist kein Vollständigkeitsnachweis. In diesem Sinn stimmt „noch nicht gemacht“.

**Kopplung zweier Bereiche** (eigene Herleitung, nicht in Lean)

A und B seien endlich und nichtleer, ihre Hüllen disjunkt. Der eindeutige Verbindungsweg führe von p in der Hülle von A nach q in der Hülle von B und habe d ≥ 1 Kanten. R_A(p) sei der effektive Widerstand zwischen p und dem auf einen Wert gelegten A (null, falls p ∈ A), R_B(q) entsprechend. Dann gilt

**E_{A∪B}(g) = E_A(g) + E_B(g) + (u_A(p) − u_B(q))² / (R_A(p) + d + R_B(q)).**

*Beweis.* Hält man p auf dem Wert t, kostet der Bereich A nach Satz 3 genau E_A + (t − u_A(p))²/R_A(p), der Bereich B entsprechend mit Wert s an q. Für R = 0 ist der Wert stattdessen festgelegt. Der Weg kostet (t − s)²/d. Beide Hüllen und der Weg haben keine gemeinsame Kante, jeder weitere Ast bleibt konstant. Zu minimieren sind also drei hintereinanderliegende Widerstände. ∎

Folgerungen:
- **Zwei getrennte Bereiche spüren voneinander nur eine Zahl,** die Differenz ihrer freien Werte an den beiden Toren.
- **Keine Wechselwirkung** genau dann, wenn diese Differenz null ist, unabhängig vom Abstand.
- Die Stärke fällt wie 1/(d + const), nicht exponentiell.
- **Der Rest verhält sich wie ein weiterer Bereich.** Frei gelassen ist er wirkungslos. Mit Vorgaben koppelt er nach derselben Formel.
- **Abschirmung:** Legt man einen Knoten auf dem Verbindungsweg fest, zerfällt die Energie in zwei unabhängige Teile.

**Ab drei Bereichen genügen Paare nicht.** Drei Blätter eines Sterns mit den Werten 0, 1, 1: gemeinsame Energie 2/3, Summe der Paarenergien 1. Die Kopplung zwischen den ersten beiden Blättern sinkt von 1/2 auf 1/3, sobald das dritte festgelegt wird.
Allgemein gilt für endlich viele Bereiche mit kantendisjunkten Hüllen: E_{∪A_i} ≥ Σ E_{A_i}, mit Gleichheit genau dann, wenn ein gemeinsames Potential alle freien Lösungen fortsetzt und auf allen übrigen Kanten konstant ist. (Die gemeinsame Lösung kostet auf jeder Hülle mindestens E_{A_i}.)
**Ohne disjunkte Hüllen ist das falsch.** Weg 0–1–2–3 mit den Werten 0, 1, 2, 3, A = {0, 2}, B = {1, 3}: Einzelenergien 2 und 2, gemeinsam nur 3.

**Prüfung:** `regions_check.py`, exakte Brüche, direkte Minimierung auf Zufallsbäumen mit 6 bis 16 Knoten. In allen 768 Fällen mit disjunkten Hüllen stimmten Formel und Gleichheitskriterium. Acht zusätzliche freie Knoten änderten in diesen Fällen nichts. Die Abschirmung stimmte in 371 von 371 Fällen. Das stützt den Beweis, ersetzt ihn aber nicht. Das Gegenbeispiel auf dem Weg ist von Hand gerechnet.

**Offen**
1. Allgemeine Formel für mehr als zwei Bereiche und für überlappende Hüllen.
2. Unendlich viele Bereiche: Wann konvergiert die Kopplung, und welcher Modulus genügt?
3. Bereiche mit verschiedenen Reduktionen, etwa verschiedener Kinderzahl b oder verschiedenen Sektoren. Hier muss man zuerst festlegen, was verglichen wird.

Eine Changelist-Nummer habe ich **nicht** angelegt, denn neue Pflichten sollen begrenzt bleiben. Falls Antaris den Zwei-Bereiche-Satz will, sind G99 und G0j29 die nächstliegenden Bausteine.

## E. Für die Auswertung durch ChatGPT

- Maßgeblich sind Dots Revision 2, mein Erstgutachten mit Nachtrag 1 und dieser Nachtrag.
- In den Vorspann: der Absatz aus B und die Tabelle aus C als ein Satz.
- Die Formel aus D gehört vorerst nicht als Ergebnis in den Vorspann. Sie ist weder in Lean bewiesen noch unabhängig geprüft.
- Dots Präzisierung zum Labeltausch übernehme ich: Er **bildet** Kanten und Energiesummen bei mitgeführten Daten bijektiv aufeinander **ab**. „Ändert nichts“ war zu knapp.
- Formel, Beweis und Textvorschläge stammen von mir. Prüfen muss sie Dot.
