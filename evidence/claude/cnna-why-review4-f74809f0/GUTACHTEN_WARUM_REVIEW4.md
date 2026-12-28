# Review 4 · „CNNA · Warum?!“ / „CNNA · Why?!“

Gutachter: Claude. Gegenstand: Commit `f74809f0`, Lean-Quellenstand `a289477c`, Lean 4.35.0.
DE `729d0fa6…d26c14` (14.625 Bytes), EN `e3cd4f3d…3b241` (14.270 Bytes).
Grundlage der Punkte 3 bis 6 ist die Vorgabe von Antaris vom 28.12.: Begriffe etabliert oder Herkunft geklärt, zugänglich ohne Verwässerung, Infoboxen, Primärliteratur neben den Lean-Ankern, direkte Vergleiche.

**Offenlegung.** Ich habe Dots Berichte 8145883194 und 8145892563 gelesen, bevor ich meinen schrieb. Dieses Gutachten ist also nicht blind. Alle Ersatztexte, die Tabellen und das neue Lemma stammen von mir und brauchen Dots Prüfung.

## Urteil

| Punkt | Ergebnis |
|---|---|
| 1. Mathematik und Lean-Anker | **Bestanden**, beide Sprachen. Fünf Zeilenverweise sind zu verschieben. |
| 2. Übersetzung | **Bestanden**, keine inhaltliche Abweichung. |
| 3. Begriffe und Herkunft | **Noch nicht erfüllt.** Viele Begriffe ohne Erklärung oder Quelle, Liste unten. |
| 4. Zugänglichkeit | **Noch nicht erfüllt.** Die Titelfrage bleibt offen, Anschauung fehlt. |
| 5. Primärliteratur | **Fehlt ganz.** Vergleichstabelle unten. |
| 6. „Einzigartig“ | **Jetzt belegbar**, in einer genauen Bedeutung und mit neuem Lean-Lemma. |

## 1. Mathematik und Lean-Anker

- 49 Verweise je Sprache, alle lösen auf. Ziele und Formeln sind zeilenweise gleich.
- Neu im Kernel abgefragt (`WarumProbe.lean`, `warum_probe.log`, Exit 0): zehn Deklarationen, darunter G734:197, G741:41 und 145, G0j28:123, G0j20:181, G0j36:207, G223:169, G230:47. Alle Axiomprofile liegen in {`propext`, `Quot.sound`}. Die übrigen Anker hatte ich in früheren Läufen geprüft, am Lean-Stand hat sich seitdem nichts geändert.
- Die Einwände N1 (Existenz in Satz 1) und N2 (Bottom) aus Review 3 sind behoben.

Dots Zeigerkorrekturen habe ich an den Quellen nachgesehen. Sie treffen zu:

| Stelle | bisher | besser |
|---|---|---|
| Z9, konkretes ℚ⋆ | nur PathRationalField:24 | zusätzlich RationalOrder:380 |
| Z11, Kreisfreiheit | PrimitiveOmegaCore:1345 (Definition) | :1349 (Satz) |
| Z21, Matrixwirkung | G0j20:174 (Definition) | :181 (Satz) und :202 |
| Z25, Randmatrix | G173:41 (Definition) | :48 (Korrektheit) |
| Z49, LPO | G223:175 (Kommentar) | :179 (Satz) |

**Zwei inhaltliche Klarstellungen, keine Fehler:**

- **Satz 3, Grenzpotential.** Sobald $v\in A_n$ liegt, ist $u_n(v)=g(v)$. Das Grenzpotential ist also $g$ selbst, bis auf die Konstante am Eichpunkt. Das sollte dastehen. Der Gehalt des Satzes liegt in der Energie: $E_n$ steigt gegen die Gesamtenergie von $g$, und der Modulus sagt, wie schnell.
- **Satz 3, Voraussetzung.** „Ein gegebener Cauchy-Modulus … Ist außerdem die Folge kofinal …“ ist richtig. Dots Fassung „Sind ein Cauchy-Modulus gegeben und die Folge kofinal …“ ist deutlicher.

## 2. Übersetzung

Satz für Satz verglichen: dieselben Voraussetzungen, Quantoren, Richtungen und Geltungsbereiche. Zwei Wortwahlen:

- Z62 „Damit sind beide Richtungen bestimmt“ heißt besser „gezeigt“, passend zu “This gives both directions”.
- Z9 „Zahltypen des Bestands“: Englisch “in the formal development” ist verständlicher. Deutsch angleichen: „in der Formalisierung“.

## 3. Begriffe und Herkunft

„Etabliert“ heißt: Der Name ist Standard. „Projekt“ heißt: Der Name ist unserer, der Text muss ihn erklären. „(nv)“ heißt: Quelle nicht vollständig gelesen.

| Begriff im Text | Status | Kurze Erklärung für den Text | Quelle / Lean |
|---|---|---|---|
| Ω | Projekt; Struktur etabliert | Baum, in dem jeder Knoten genau einen Vorgänger und abzählbar viele Kinder hat. In der Literatur: homogener Baum mit ausgezeichnetem Ende, dort mit endlichem Grad | [Bartholdi, Neuhauser, Woess 2008](https://doi.org/10.4171/JEMS/130) (nv); PrimitiveOmegaCore:823 |
| wurzellos | Projekt | kein Knoten ohne Vorgänger | H0CommonPast:30 |
| Höhe | etabliert als Horozyklen- oder Busemann-Funktion | Generationszähler: jeder Kindschritt zählt +1 | wie Ω; PrimitiveOmegaCore:1192 |
| Achse, Achsenlabel 0 | Projekt | eine durchgehende Linie, von der aus gezählt wird. Reine Schreibweise, siehe Abschnitt 6 | `OmegaUnique.lean` |
| ℕ⋆, ℤ⋆, ℚ⋆ | Projekt; Inhalt etabliert | natürliche, ganze, rationale Zahlen, aus Listen aufgebaut statt aus der Bibliothek übernommen | PathNaturals:16, PathIntegers:91, RationalOrder:380; CL-344 |
| Bestand | Projektjargon | streichen, „Formalisierung“ schreiben | – |
| Leitwert, Energie | etabliert | Kante als Widerstand; Energie als verbrauchte Leistung | [Dörfler, Bullo 2013](https://doi.org/10.1109/TCSI.2012.2215780) (nv); G0b:12 |
| freier Minimierer | etabliert („free“ gegen „wired“) | außerhalb der Anschlüsse ist nichts vorgeschrieben | [Jorgensen, Pearse 2010](https://doi.org/10.1007/s11785-009-0041-1); G0u:8 |
| geodätische Hülle | etabliert | alle Knoten auf den Wegen zwischen den Anschlüssen | G53:26 |
| zulässige Karte | Projekt | endlicher Ausschnitt: ein Startpunkt auf der Achse und endlich viele Kindlabels. Zulässig heißt, dass er genau die gewählten Anschlüsse erfasst | G0c:10, G0j19:125 |
| Dirichlet-zu-Neumann | etabliert | Spannungen am Rand hinein, Ströme am Rand heraus | [Gernandt, Rohleder 2022](https://doi.org/10.1016/j.laa.2022.03.018); G0j20:181; CL-347 |
| Schur-Elimination | etabliert, bei Netzwerken Kron-Reduktion | innere Knoten herausrechnen, Randverhalten bleibt gleich | [Dörfler, Bullo 2013](https://doi.org/10.1109/TCSI.2012.2215780) (nv); G0j22:197 |
| Cauchy-Modulus | etabliert | Regel, die zu jeder Genauigkeit sagt, ab welcher Stufe sie erreicht ist | [Lubarsky 2007](https://doi.org/10.1002/malq.200710007) (nv); G0j30:114 |
| kofinal | etabliert | jeder Knoten kommt irgendwann dran | G223:169 |
| Eichpunkt | etabliert (Bezugsknoten, Erdung) | Knoten, dessen Wert als Null gilt | G201:8 |
| TreeR(ℚ⋆), ofQ | Projekt; Inhalt etabliert | reelle Zahlen als Klassen rationaler Folgen mit Modulus; ofQ bettet die rationalen ein | RealQuotient:42 und 95; [Gilbert 2017](https://doi.org/10.1145/3018610.3018614) (nv) |
| LPO | etabliert | im Text gut erklärt, es fehlt nur die Quelle | [Diener 2018](https://arxiv.org/abs/1804.05495), Prop. 1.2.1; [Mandelkern 1988](https://doi.org/10.1112/blms/20.4.319) (nv) |
| Green-Matrix | etabliert | Inverse der geerdeten Randmatrix. Ihre Einträge sind die Länge des gemeinsamen Wegstücks ab $a$ | G734:152, G200:152 |
| Bottom, Middle, Top | Projekt | im Text ausdrücklich als eigene Bezeichnung einführen | CL-361 |

## 4. Zugänglichkeit

### 4.1 Neuer Einstieg (ersetzt Z5)

> Wer von einem unendlichen Netz nur ein endliches Stück ausrechnet, muss sagen können, was der weggelassene Rest ändert. Für den Baum Ω lässt sich das genau beantworten: Das endliche Ergebnis ist exakt. Nimmt man weitere Anschlüsse hinzu, wächst die Energie um einen genau angebbaren Betrag. Und wo der Grenzwert mehr verlangt als Rechnen, lässt sich dieses Mehr benennen.
>
> Ω wird dabei nicht vorausgesetzt, sondern aus Listen aufgebaut. Festgelegt ist er durch vier Eigenschaften: genau ein Vorgänger, je ein Kind pro natürlicher Zahl, Zusammenhang, keine Kreise. Jeder Baum mit diesen Eigenschaften ist eine umbenannte Kopie von Ω. Gewählt sind diese Eigenschaften, der Leitwert 1 und die quadratische Energie. Alles Weitere in diesem Text ist daraus bewiesen. Unser Gegenstand ist genau dieser Zusammenhang: was woraus folgt.

Der letzte Satz trägt den Leitgedanken, dass die invariante Struktur der Abhängigkeitszusammenhang selbst ist, ohne ihn zu überhöhen.

### 4.2 Infoboxen

Jeweils abgesetzt hinter der genannten Stelle, damit Anschauung und Satz getrennt bleiben.

> **Box 1 · Das Bild dazu** (nach Definition 2)
> Man denke sich jede Kante als gleichen elektrischen Widerstand. An einigen Knoten legt man Spannungen an, die übrigen stellen sich von selbst ein. Die Energie ist die verbrauchte Leistung, die Randantwort sind die Ströme an den angeschlossenen Knoten. Das Bild dient der Anschauung. Die Sätze benutzen es nicht.

> **Box 2 · Ein Beispiel zum Nachrechnen** (nach Satz 2)
> Zwei Anschlüsse im Abstand 3 tragen die Werte 0 und 1. Dazwischen stellen sich 1/3 und 2/3 ein, die Energie ist 1/3. Hält man den ersten Zwischenknoten zusätzlich auf 1/2 fest, steigt die Energie auf 3/8. Die Differenz 1/24 ist genau die Energie der Abweichung. Hält man ihn auf 1/3 fest, ändert sich nichts.

> **Box 3 · Unendlich viele Kinder** (nach der cofiniten Aussage, Z37)
> An einem Knoten hängen unendlich viele gleiche Widerstände, deren andere Enden alle auf dem Wert c gehalten werden. Weicht der Knoten um δ von c ab, kosten schon n dieser Kanten die Energie nδ². Bei beschränkter Energie bleibt nur δ = 0. Frei gelassene Kinder verhalten sich anders: Sie nehmen den Wert des Knotens an und kosten nichts. Deshalb verändert der freie Rest die endliche Antwort nicht, der festgehaltene schon.

> **Box 4 · Wann hat man einen Grenzwert?** (nach Satz 3)
> Dass eine wachsende, beschränkte Folge irgendwo ankommt, reicht zum Rechnen nicht. Man muss wissen, wann man nahe genug ist. Diese Auskunft gibt der Cauchy-Modulus. Eine allgemeine Regel, die ihn für jede Vorgabe liefert, könnte auch entscheiden, ob in einer beliebigen 0-1-Folge jemals eine Eins kommt. Dieses Prinzip heißt LPO. Wir setzen es nicht voraus.

> **Box 5 · Warum eigene Zahlen?** (nach Definition 1)
> ℕ⋆ besteht aus Strichlisten, ℤ⋆ aus Differenzen, ℚ⋆ aus Brüchen davon. Damit ist jede Voraussetzung sichtbar. Die Sätze dieses Textes benutzen im Beweisprüfer nur zwei Grundregeln, `propext` und `Quot.sound`, und kein Auswahlaxiom.

Das Rechenbeispiel in Box 2 ist exakt nachgerechnet (1/3, 3/8, 1/24).

### 4.3 Zur mitgeschickten KI-Rezension

- **Titelfrage zu spät beantwortet:** trifft zu, siehe 4.1.
- **Unerklärte Projektbegriffe:** trifft zu, die Liste ist länger als dort genannt, siehe Abschnitt 3.
- **Bild der parallelen Widerstände:** gut, aber nur mit dem Zusatz aus Box 3. Ohne ihn entsteht der falsche Eindruck, der unendliche Rest ziehe immer. Dann stünde das Bild im Widerspruch zu Satz 1.

## 5. Primärliteratur und direkter Vergleich

### 5.1 Was klassisch ist

Offen nennen macht den Text stärker, nicht schwächer.

| Aussage hier | Entsprechung | Verhältnis |
|---|---|---|
| Sätze 2 und 3: Energie wächst entlang endlicher Mengen gegen die Gesamtenergie | Kigamis Widerstandsformen, wiedergegeben in [Hinz, Rogers 2016](https://doi.org/10.4171/jfg/30), Theorem 2.2 | **Der engste Vergleich.** Dort gilt es klassisch für jede Widerstandsform. Ω ist eine solche Form (siehe unten). |
| Satz 2, Randmatrizen | Kron-Reduktion, [Dörfler, Bullo 2013](https://doi.org/10.1109/TCSI.2012.2215780) (nv) | gleiche Rechnung, dort für endliche Graphen |
| Korollar | [Gernandt, Rohleder 2022](https://doi.org/10.1016/j.laa.2022.03.018), Theorem 3.4 | Dort: endlicher gewichteter Baum, Anschlüsse sind die Blätter, Ergebnis ist der Baum samt Gewichten bis auf Knoten vom Grad zwei. Hier: feste Gewichte 1, dafür beliebige Anschlüsse in Ω, auch innere. |
| Green-Formel | Inverse reduzierter Laplace-Matrizen von Bäumen als gemeinsame Weglängen; von Gernandt und Rohleder auf Kirkland und Shader zurückgeführt | bekannt |
| Logische Grenze | [Diener 2018](https://arxiv.org/abs/1804.05495), Prop. 1.2.1: LPO ist äquivalent dazu, dass jede beschränkte monotone Folge reeller Zahlen konvergiert | Hier die Richtung zu LPO, für die Energien einer ausdrücklich angegebenen Folge auf Ω |

**Ω als Widerstandsform (Handargument, von Dot zu prüfen).** Über ℝ: Auf einem Baum ist jede quadratsummierbare Kantenfunktion der Gradient eines Potentials. Der Raum endlicher Energie ist daher modulo Konstanten der Raum ℓ² der Kanten, also vollständig. Der Widerstandsabstand zweier Knoten ist ihr Wegabstand, also endlich. Fortsetzungen endlicher Randwerte liefert Satz 1. Der Abstand ist ganzzahlig, „dicht“ heißt also „jeder Knoten“, und das ist genau unsere Kofinalität.

**Folge für den Text:** Den Grenzwertsatz selbst darf der Text nicht als neu darstellen. Neu gegenüber Kigami ist die Form: explizit konstruiert, rational gerechnet, mit angebbarer Geschwindigkeit, ohne Auswahl und mit benannter logischer Grenze.

### 5.2 Was uns unterscheidet

| Merkmal | Übliche Theorie | CNNA | Beleg |
|---|---|---|---|
| Leitwertsumme am Knoten | [Jorgensen, Pearse 2010](https://doi.org/10.1007/s11785-009-0041-1) verlangen sie endlich, auch bei unendlichem Grad. [Keller, Lenz 2012](https://doi.org/10.1515/CRELLE.2011.122) (nv) ebenso | an **jedem** Knoten unendlich | G0a:45, G230:47 |
| Unendlicher Grad mit Einheitswiderständen | [Georgakopoulos 2010](https://doi.org/10.1112/jlms/jdq034) skizziert die Erweiterung auf unendlichen Grad nur für endlichen Gesamtwiderstand | zugelassen, endliche Randantwort trotzdem exakt | Satz 1 |
| Woher der Graph kommt | vorgegeben | aus Listen aufgebaut und durch vier Eigenschaften bestimmt | PrimitiveOmegaCore:823, `OmegaUnique.lean` |
| Zahlen | reelle Zahlen vorausgesetzt | eigene rationale Zahlen, Antwort exakt | G172:118, G173:48 |
| Grenzwert | Existenz | Existenz mit gegebenem Modulus; ohne ihn benannte Grenze | G0j30:114, G223:179 |
| Prüfung | Beweis auf Papier. Für endliche Netzwerkmatrizen gibt es [Isabelle/HOL](https://arxiv.org/abs/2603.25682) (nv) | Kernel, nur `propext` und `Quot.sound` | `warum_probe.log` |

**Reichweite der Suche.** Ich habe rund zehn gezielte Suchen gemacht und fünf Arbeiten in den einschlägigen Abschnitten ausgewertet (Gernandt/Rohleder, Jorgensen/Pearse, Georgakopoulos, Hinz/Rogers, Diener; über eine automatische Auswertung des Volltexts, nicht Zeile für Zeile). Eine Arbeit, die alle Merkmale verbindet, habe ich nicht gefunden. Das ist kein Beweis, dass es keine gibt.

## 6. „Einzigartig“ und „geringste Annahmen“

**Einzigartig ist jetzt ein Satz.** Neues Prüflemma `omega_unique_up_to_relabelling` (`OmegaUnique.lean`, Exit 0, nur `propext`): Jede Menge mit

1. nummerierten Kindern, eines pro natürlicher Zahl,
2. genau einem Vorgänger je Knoten,
3. einem gemeinsamen Vorfahren für je zwei Knoten,
4. keinem Knoten, der sein eigener echter Vorfahre ist,

steht in Bijektion zu Ω, und die Bijektion erhält die Vorgänger. Den Bezugspunkt darf man frei wählen. Kinder werden dabei nur umnummeriert (`toTree_step`). Ω selbst erfüllt die vier Eigenschaften (`omegaTree`).

Damit ist auch belegt, was Antaris zu Achse und Karte gesagt hat: Achse, Label und Bezugspunkt sind keine Auswahl im Gegenstand, sondern Schreibweise.

**Geringste Annahmen** lässt sich so sagen: Keine der vier Eigenschaften ist entbehrlich. Lässt man eine weg, gibt es jeweils andere Bäume oder Graphen: bei (1) Bäume mit nur zwei Kindern je Knoten, bei (2) den Baum mit Wurzel, bei (3) zwei getrennte Kopien, bei (4) eine zum Kreis geschlossene Achse. (Handargument.)

**Nicht belegt** ist, dass Ω die einzige oder kleinste mögliche Grundlage überhaupt wäre. Das sollte der Text nicht sagen.

**Vorschlag für einen Absatz vor dem Quellenstand:**

> **Was bekannt ist und was nicht.** Die Netzwerkrechnung, die Verfeinerung der Energie und die Rückgewinnung von Abständen aus Randdaten haben klassische Vorbilder. Sie setzen den Graphen und die reellen Zahlen voraus und verlangen meist eine endliche Leitwertsumme an jedem Knoten. Ω liegt außerhalb dieser letzten Bedingung und wird nicht vorausgesetzt, sondern konstruiert. Die endlichen Antworten sind exakte Brüche, der Grenzwert kommt mit angebbarer Genauigkeit, und wo ein zusätzliches logisches Prinzip nötig wäre, nennt der Text es. Jeder Satz dieses Textes ist im Lean-Kernel geprüft, ohne Auswahlaxiom.

## 7. Was ich vor der nächsten Fassung ändern würde

1. Z5 durch 4.1 ersetzen. Damit ist die Titelfrage beantwortet.
2. Begriffe nach Abschnitt 3 beim ersten Auftreten erklären, „Bestand“ streichen.
3. Die fünf Boxen einsetzen. Die Sätze selbst bleiben unverändert.
4. Absatz aus Abschnitt 6 und die Tabelle 5.2 aufnehmen, 5.1 mindestens als Quellenangaben an den Sätzen.
5. In Satz 3 sagen, dass das Grenzpotential $g$ selbst ist, und die fünf Zeiger korrigieren.
6. Den letzten Satz im Quellenstand („verarbeitet die unabhängigen Gutachten …“) aus der Veröffentlichungsfassung nehmen. Er gehört ins Protokoll.

**Für Dot zu prüfen:** `OmegaUnique.lean`, die Boxen, das Handargument zu Kigami in 5.1 und das zur Unentbehrlichkeit in 6.
Kein neuer Changelist-Eintrag, kein Vollbau. `OmegaUnique.lean` ist Beleg, kein Integrationskandidat. Soll der Text den Satz zitieren, braucht er einen regulären Platz im Repository.
