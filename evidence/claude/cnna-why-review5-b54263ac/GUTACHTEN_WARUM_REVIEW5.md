# Review 5 · „CNNA · Warum?!“ mit Haar und Response (DE/EN)

Gutachter: Claude. Prüfstand: Commit `b54263ac`, Lean-Quellen `a289477c`, Lean 4.35.0.
DE `d30105ac…50f87`, EN `16fa3406…9cd4b4`, je 424 Zeilen.

**Unabhängigkeit.** Dots Gutachten zu dieser Fassung habe ich nicht gelesen. Bekannt waren mir unser beider Reviews zu früheren Fassungen und die KI-Rezension, die Antaris mitgeschickt hat.

## Urteil

| Punkt | Ergebnis |
|---|---|
| Mathematik | **Bestanden mit Korrekturen.** Kein neuer Satz ist falsch. Zwei Stellen sind falsch beschrieben (M1, M2), eine lässt das Entscheidende weg (M3). |
| Übersetzung | **Fünf Korrekturen im Deutschen.** T1 und T2 ändern den Sinn. Das Englische trifft dort die Lean-Aussage. |
| Kernel | **Ausgeführt.** Alle zitierten nativen Deklarationen geprüft, kein `Classical.choice`, kein `sorryAx`. |

## 1. Ausgeführte Prüfungen

- **Verweise:** 327 je Sprache, 227 verschiedene. Alle Repository-Verweise lösen auf, Ziele und Formeln sind zeilenweise gleich.
- **Kernel** (`probe.log`, Exit 0): 195 native Ankerstellen, 409 Deklarationen.

| Axiome | Deklarationen |
|---|---|
| keine | 86 |
| nur `propext` | 20 |
| nur `Quot.sound` | 51 |
| `propext` und `Quot.sound` | 252 |

- **Nicht im Kernel geprüft:** fünf Anker auf die Mathlib-Brücke (Z182, Z262) und der Kandidat ActiveWorld (Z274). Hier habe ich nur den Quelltext gelesen.
- **Eigene exakte Gegenrechnung** (`exact_checks.log`): Haar-Identität (300 Fälle), Faktor 1−1/q am endlichen Baum für q = 2, 3, 4, Vierteldrehung und Spiegelung, Fensterstufe, Cayley-Energie (500), Händigkeitsbedingung (500). Alles stimmt.
- Das Skript im Anhang habe ich nicht ausgeführt. Die Zwei-Hüllen-Formel hatte ich schon früher mit eigenem Code in 768 Fällen bestätigt.

## 2. Mathematik: Was zu ändern ist

**M1 · Z250, beide Sprachen: falscher Träger.**
Text: „Operatoralgebra eines ausgewählten binären Arms“ / “the operator algebra of a selected binary arm”.
Lean (`CL205GGlobalClock:116–149`): Die Uhr wirkt auf `R181ResponseAlgebra p`, also auf die **ganze** Response-Algebra zum Eichknoten p. Nur die Zählantwort gehört zum Arm. Der Satz ist stärker als der Text.
- DE: „Ein weiterer Zeitsatz betrifft die gesamte Response-Operatoralgebra auf $H_p$. Der Kommutator mit der endlichen Zählantwort eines ausgewählten binären Arms stabilisiert für jeden ihrer Operatoren …“
- EN: “A further time theorem concerns the entire response operator algebra on $H_p$. The commutator with the finite counting response of a selected binary arm stabilizes for each of its operators …”

**M2 · Z291, beide Sprachen: nur eine Richtung stimmt.**
Text: „Das Hinzufügen und freie Eliminieren von Anschlüssen sind exakte Gegenoperationen“ / “exact inverse operations”.
Freies Eliminieren macht das Hinzufügen rückgängig. Umgekehrt nicht, denn der hinzugefügte Wert h ist danach verloren. Im Dreierweg führen h = 1/2 (Energie 3/8) und h = 1/4 (Energie 11/32) beide auf 1/3 zurück.
- DE: „Freies Eliminieren macht das Hinzufügen von Anschlüssen auf der Energieebene exakt rückgängig. Die hinzugefügten Werte selbst lassen sich daraus nicht zurückgewinnen.“
- EN: “Free elimination exactly undoes the addition of terminals at the energy level. The added values themselves cannot be recovered from the result.”

**M3 · Z221, beide Sprachen: Das Entscheidende fehlt.**
Text: „Für eine markierte Verschachtelung von Haar-Projektoren …“. Der Leser denkt an immer feinere Ebenen.
Lean (`Arity:80`, `ArityChain:11`): Der markierte Weg bleibt **gleich**. Von Schritt zu Schritt wächst die **Zahl der ausgewählten Kinder** (b, b+1, b+2, …). Die unendliche Folge gibt es nur, weil jeder Knoten von Ω unendlich viele Kinder hat. In einem Baum mit fester endlicher Verzweigung bräche sie ab. Das ist der direkte Weg von der Konstruktion zur komplexen Struktur und gehört in den Text.
- DE: „Halte einen Weg fest und erhöhe Schritt für Schritt die Zahl der ausgewählten Kinder. Jede Stufe liefert einen Haar-Projektor auf demselben Ω. Lean bildet die Differenzen aufeinanderfolgender Stufen und normiert sie. Weil jeder Knoten von Ω unendlich viele Kinder hat, bricht diese Folge nicht ab.“
- EN: “Fix a path and increase the number of selected children step by step. Each stage gives a Haar projector on the same Ω. Lean takes the differences of successive stages and normalizes them. Because every vertex of Ω has infinitely many children, this sequence does not terminate.”
- Dieselbe Klarstellung bei Z260: Die „Auflösung“ $q_j$ ist die Zahl der ausgewählten Kinder am Eichknoten.

**M4 · „angegeben“, aber nirgends angegeben.** An mehreren Stellen verweist der Text auf Daten, die nur im Lean-Quelltext stehen. Ein Satz pro Stelle genügt:

| Zeile | im Text | tatsächlich |
|---|---|---|
| 242 | „angegebene Präparation ohne einlaufenden Beitrag“ | Die einlaufenden Koordinaten sind an allen Kanalplätzen null. |
| 244 | „im angegebenen Fenster“ | Zwei benachbarte Plätze, die beide im Inneren des Pakets liegen. |
| 248 | „angegebene inverse Normierung“ | (1+r)·t = 1 |
| 256 | „angegebene Dämpfung“ | Stufengewicht $G_j = r(j+1)(m-j)/m$. Die Fensterstufe ist $G_j + G_{j-1}$. |
| 260 | „Energieabstandsgröße“ $\delta_j$ | Norm der Differenz zwischen einem Kantenvektor am Eichknoten und seinem Bild unter einem Block. „Energieabstand“ genügt. |
| 260 | „Grenzphase ℓ“ | Realteil der Grenzdrehung zum Parameter x. Klassisch gelesen cos x (meine Lesart, nicht als Lean-Satz geprüft). Damit wird auch das Gegenbeispiel verständlich: 0 gehört zu π/2, −1 zu π. |

**M5 · Z23, Verweis.** „Achsentranslation“ zeigt auf den Satz, dass keine Translation einen Knoten festhält (`GenesisResponseOrder:177`). Die Aussage im Text belegen `G0dPrimitiveTranslation:13` (Kindregel) und `:91` (Bijektion).

**M6 · Z295, Belegstand.** Der Satz, die Kernelläufe gehörten nur zur früheren Fassung, ist mit dem Lauf aus Abschnitt 1 überholt.

## 3. Mathematik: Urteil je neuem tragenden Satz

| Zeile | Aussage | Deklaration | Urteil |
|---|---|---|---|
| 157, 163 | Paarung bleibt bei Verfeinerung erhalten, Zerlegung und Rückgewinnung | G376:45, G398:146 und 185 | richtig |
| 163 | Orthogonalität verschiedener Blöcke, (q−1)qⁿ Richtungen | G444:91, G690:17 | richtig |
| 165 | Rate mal Gewicht = 1−1/q, Konvergenz der Randformen bei ausgeglichenen Amplituden | G444:104, G451:11 und 38, G350:9 | richtig |
| 167 | Energie der Fortsetzung ist das Supremum | G478:128 | richtig, nur für ausgeglichene Daten, steht so da |
| 167 | Normierte Gewichte sind unverträglich | G711:51 | richtig |
| 171–178 | H_p, Paarung als Kantenlimes, bilinear, definit | G542, G546, G550, G554, G557 | richtig |
| 180 | Vollständigkeit bei gegebenen Namen und Modulus | G548:108 | richtig |
| 180 | ChoiceNN ⇒ Klassen-Vollständigkeit ⇒ skalare Vollständigkeit | HaarCompletenessSandwich:273 | richtig, keine Umkehrung behauptet |
| 180 | Exakte Stärke auf dem gepinnten Träger | PinnedCompletionExactStrength:22 | richtig, deutsches Wort falsch (T1) |
| 182 | Energieabstand mindestens eins | G531:19 | richtig |
| 182 | Orthonormale Eigenfamilie | Mathlib-Brücke | Quelltext passt, klassisch bewiesen |
| 221 | Orthonormale Folge, J²=−1, Isometrie, schief, nur gerade Schnitte | Phase3_0006, 0007, 0008, 0019 | richtig, M3 ergänzen |
| 221 | Endliche Response-Operatoren konvergieren gegen J | ResponseComplexClosure:84 | richtig |
| 223–230 | Komplexe Skalare, hermitesche Paarung, Vollständigkeit, KJ=−JK, J_ext²=−P | Phase3_0008 bis 0010, 0054 | richtig |
| 234 | Klassifikation bis auf ein Vorzeichen je Block, projektive Abstände, geordnete Eindeutigkeit | Phase3_0022, 0024, 0045, 0013 | richtig |
| 240 | Vierteldrehung und Spiegelung auf drei Kindern | CR270e0dabHaarScreen:92, 203, 216 | richtig |
| 242 | Nullschirm-Isometrie, Verschränkung, transversale Felder | HaarFlight:108 und 132, PairedRadiation:112 | richtig, M4 |
| 244 | Händigkeit lesbar genau für z₂·det(u,v) ≠ 0 | CR20b40093RealAnalyzer:166 | richtig, M4 |
| 248 | R−h = 2d₋, Gleichheit genau vorwärts | G249:38–106 | richtig |
| 248 | Paketverschiebung, Zeitdichte unter Konjugation | CR53d36368 PhasePackets, TimeDensity | richtig, M4 |
| 250 | Stabilisierte Derivation, stationäres Vakuum | CL205GGlobalClock | richtig bewiesen, Träger falsch beschrieben (M1) |
| 254 | UD=rN genau für w_j²=(j+1)r, DU−UD=r, Vakuum, Fenster, Gegenbeispiel | CL205GCount, CL205GO6Core, CL205GFiniteResponse | richtig |
| 256 | Fensterstufe, Limes (2j+1)r, Cayley-Energie | CL160ArmVacuum, WaveCore:97 | richtig, M4 |
| 260 | Schwacher Grenzoperator, keine Komposition | FixedChordWeak:135, FixedCarrierClockLimit:94 | richtig, M4 |
| 262 | Starke Konvergenz bei fester rationaler Zeit | Mathlib-Brücke | Quelltext passt, klassisch bewiesen |

Der Schluss (Z291 bis 295) gibt diese Sätze bis auf M2 und M6 richtig wieder. Die vier Sätze in Z9 ebenfalls.

## 4. Übersetzung

| Nr. | Deutsch | Englisch | Befund und Korrektur (Deutsch) |
|---|---|---|---|
| **T1** Z180 | „kohärenten **Fortsetzung** der Kantenlimits“ | “coherent **assembly** of the edge limits” | Sinnabweichung. Lean fügt die einzelnen Grenzwerte zu **einem** Gradienten zusammen (`r53CoherentEdgeLimitAssembly`). → „kohärenten **Zusammenfügung** der Kantenlimits“ |
| **T2** Z260 | „eine konkrete Kompositions**schranke**“ | “a concrete **obstruction** to composition” | Sinnabweichung. „Schranke“ heißt im Text sonst obere Grenze. → „ein konkretes **Hindernis** für die Komposition“ |
| T3 Z167 | „Die Energie auf den primitiven Kanten ist in beiden Rechnungen dieselbe.“ | “Both calculations use the same energy …” | Deutsch klingt nach gleichem Zahlenwert. → „Beide Rechnungen verwenden dieselbe Energie auf den primitiven Kanten.“ |
| T4 Z171, 180 | „Energiemodul“, „Modul“, „Moduln“ | “modulus”, “moduli” | „Modul“ meint in Z230 (Modulgesetze) die algebraische Struktur. → durchgehend „Modulus“, „Moduli“ |
| T5 Z182 | „Wirkung der Energie und ihres Inversen“ | “the energy **operator** and its inverse” | → „Wirkung des Energieoperators und seines Inversen“ |

Alles Übrige stimmt in Voraussetzungen, Quantoren, Negationen, Vorzeichen und Richtung überein.

## 5. Das Alleinstellungsmerkmal nach vorn

Antaris’ Ziel: Die Besonderheit der Konstruktion soll selbstbewusst sichtbar sein. **Das ist gedeckt und jetzt mit Zahlen belegbar.** In der jetzigen Fassung steht es nur in Z33, vorsichtig und ohne die Worte „mathlib“ oder „Auswahlaxiom“.

**Vorschlag, direkt nach dem ersten Absatz:**

> **Ein Fundament.** Alles beginnt mit endlichen Listen in der Typentheorie von Lean 4.35.0. Aus ihnen sind die natürlichen, ganzen und rationalen Zahlen dieses Textes gebaut, aus Zahlen und Wörtern der Baum Ω, aus rationalen Folgen die reellen Zahlen. Die nativen Sätze benutzen weder mathlib noch ein Auswahlaxiom. Für alle 409 hier zitierten nativen Deklarationen weist der Lean-Kernel höchstens zwei Grundregeln aus, `propext` und `Quot.sound`, für 86 davon gar keine. Zwei klassische Vergleiche benutzen mathlib. Sie sind gekennzeichnet, und kein nativer Satz hängt von ihnen ab.

> **One foundation.** Everything starts from finite lists in the type theory of Lean 4.35.0. The natural numbers, integers, and rationals of this text are built from them, the tree Ω from numbers and words, and the real numbers from rational sequences. The native theorems use neither mathlib nor an axiom of choice. For all 409 native declarations cited here, the Lean kernel reports at most two basic principles, `propext` and `Quot.sound`, and for 86 of them none. Two classical comparisons use mathlib. They are marked, and no native theorem depends on them.

**Dazu nötig:** Z182 (Eigenfamilie) und Z262 (starke Konvergenz) sichtbar als „klassischer Vergleich mit mathlib“ kennzeichnen. Ohne das wäre „ohne mathlib“ angreifbar.

**Aus den KI-Vorschlägen nicht übernehmen:**

| Vorschlag | Warum nicht |
|---|---|
| „wachsen kohärent“, „entstehen organisch“ | Ω ist statisch. Das Projekt schließt Wachstum und Prozess ausdrücklich aus. |
| „jede Aussage … explizit berechenbar“, „vollständig berechenbar“ | Falsch. Die endlichen Antworten sind berechenbar. Bei Grenzwerten zeigt der Text gerade, wo das endet (LPO). |
| Etablierte Formalisierungen griffen „selbstverständlich auf klassische Auswahlaxiome zurück“ | Zu pauschal. Es gibt konstruktive Formalisierungen reeller Zahlen, etwa [Gilbert 2017](https://doi.org/10.1145/3018610.3018614) (nicht vollständig gelesen). Richtig wäre: „Formalisierungen auf Basis von mathlib“. |
| Diagramm mit Bottom = Grundlagen, Middle = Spektral- und Operatorstruktur, Top = Grenzwerte | Widerspricht der Projektdefinition. Haar, J, die Operatoren und die Vervollständigung liegen alle auf **Bottom**. Middle ist der semiklassische Vergleich. |

Ein Diagramm wäre trotzdem hilfreich, dann mit den Abhängigkeiten als Pfeilen: Listen → Zahlen → Ω → Energie → Randantwort → Haar → H_p → J → (Nullschirm, Oszillator, Grenzsätze).

## 6. Zugänglichkeit

Abschnitte 1 bis 6 sind deutlich besser geworden, vor allem durch die Rechenbeispiele. Die Abschnitte 7 und 8 bleiben für Neulinge schwer: Haar, Nullschirm, Zorn-Algebra, Cayley-Schritt, Vakuum und Derivation kommen ohne Erklärung. Erklärung und Satz sind auch noch nicht getrennt, wie Antaris es mit Infoboxen wollte.

**Box · Woher der Faktor 1−1/q kommt** (nach Z165)
> Auf ein Kind folgt eine Kante, dann q parallele Kanten, dann q² und so weiter. Der Gesamtwiderstand ist 1 + 1/q + 1/q² + … = q/(q−1), der Leitwert also 1−1/q. Sind die Vorgaben ausgeglichen, liegt der gemeinsame Elternknoten auf null, und nach oben fließt nichts. Deshalb hängt der Faktor nicht davon ab, wie tief der Block liegt.

(Exakt nachgerechnet: für q = 2 ergeben die endlichen Stufen 1, 2/3, 4/7, 8/15, mit Grenzwert 1/2.)

**Box · Woher i kommt** (nach Z221)
> Nimm am selben Weg erst b, dann b+1, dann b+2 Kinder hinzu. Jeder Schritt liefert eine neue, zu allen früheren senkrechte Richtung. Je zwei aufeinanderfolgende bilden ein Paar, und in jedem Paar dreht J um 90 Grad. Zweimal gedreht ergibt das Vorzeichen −1. So wird aus reeller Energie eine komplexe Multiplikation.

**Primärliteratur für 7 und 8 fehlt in Abschnitt 10.** Mindestens (Zitate per DOI geprüft, Arbeiten nicht vollständig gelesen):
- Haar-System: [Haar 1910](https://doi.org/10.1007/BF01456326)
- Zorn-Algebra: [Zorn 1931](https://doi.org/10.1007/BF02940993)
- Cayley-Schritt als Zeitverfahren: [Crank, Nicolson 1947](https://doi.org/10.1017/S0305004100023197)

Kigami ist jetzt gut verlinkt. Besser mit DOI: [Kigami 2003](https://doi.org/10.1016/S0022-1236(02)00149-0).

## 7. Reihenfolge der Änderungen

1. M1, M2, T1, T2: sachlich nötig.
2. M3 und der Block „Ein Fundament“: stärken die Aussage am meisten.
3. M4, M5, M6, T3 bis T5.
4. Boxen und Literatur zu 7 und 8.

**Für Dot:** Meine Ersatztexte, die Boxen und die Lesart cos x sind von mir und brauchen Prüfung.
Kein neuer Changelist-Eintrag, kein Vollbau. In den nativen Quellordnern gibt es keinen Mathlib-Import (0 Treffer).
