# Paper A · Abgleich des externen Gutachtens mit Lean und Text

Gutachter: Claude. Manuskript `bf4eaac4`, Lean-Quellen `a289477c`.
Anlass: Antaris hat ein Gutachten einer Claude-Instanz ohne Repository-Zugriff (Inkognito) übergeben. Es stammt aus derselben Modellfamilie wie ich und zählt daher nicht als vierte unabhängige Stimme. Seine Herleitungen sind aber ohne Kenntnis des Codes entstanden.

## Ergebnis

**Die Mathematik hält. Vier Textstellen sollten vor einer Veröffentlichung geändert werden (V1 bis V4).** Damit nehme ich „von mir kein offener Punkt“ aus Kommentar 8153891527 zurück. Ich hatte die Aussagen gegen Lean geprüft, aber nicht streng genug, ob sie ohne den Code verständlich sind.

## Die stärkste Bestätigung: der Wert in Satz 5

Das Gutachten sagt von Hand für q = 2, r = 3 und einen Kindschritt cos²θ = 1/8 und |ρ| = 8/√7 voraus. **Genau das steht im Code.**

- `r249Lambda` ist Σ_{i<k} q^{−2i} · (q−1)(r−q)/(q²(r−1)), für k = 1 dieselbe Formel. `r252PathData` setzt ρ² = 1/(λ(1−λ)).
- Kernelbeleg für den Wert 1/8: `lambda_two_three_one` (`Lambda.lean`, Exit 0, nur `Quot.sound`). Daraus folgt ρ² = 64/7.
- Numerisch nähert sich der Eigenwert von [P,Q]² mit der Baumtiefe −7/64 = −0,109375. Bei Tiefe 6 sind es −0,1053 (`theorem5_check.py`). Der Rang ist in allen 17 Fällen 2.

Geschlossene Form für Weglänge k:

$$\lambda=\frac{(1-q^{-2k})(r-q)}{(q+1)(r-1)},\qquad \rho^2=\frac1{\lambda(1-\lambda)},\qquad [P_{(u,q)},P_{(v,r)}]^2=-\lambda(1-\lambda)\ \text{auf } V.$$

## Zu ändern

**V1 · P_a definieren (berechtigt, wichtigster Punkt).** „Entsteht durch erneute Energieminimierung am betreffenden Ausschnitt“ reicht nicht. Bloße Einschränkungen auf Sektorkanten kommutieren immer, dann wäre Satz 5 falsch. Lean verwendet die Randspur im Unendlichen (`OmegaHaarStageTrace`, G534:12; G480:18). Vorschlag:

> Für \(x\in H_p\) ist \(P_ax\) das Potential kleinster Energie im Sektor \(a\), das dort bis auf eine Konstante dieselbe Randspur im Unendlichen hat wie \(x\). Der Startknoten bleibt frei, und außerhalb des Sektors wird konstant fortgesetzt. In Kantenflüssen gelesen ist \(P_a\) die orthogonale Projektion auf die quadratsummierbaren Flüsse im Sektor, deren Summe an jedem Sektorknoten null ist, auch am Startknoten. Eine bloße Einschränkung der Kantensprünge auf den Sektor ist damit nicht gemeint.

> For \(x\in H_p\), \(P_ax\) is the potential of least energy in the sector \(a\) that has the same boundary trace at infinity as \(x\) there, up to a constant. The starting vertex remains free, and the potential is extended as a constant outside the sector. In terms of edge flows, \(P_a\) is the orthogonal projection onto the square-summable flows in the sector whose sum vanishes at every sector vertex, including the starting vertex. This is not merely a restriction of the edge differences to the sector.

**V2 · r in §9.2 erklären (berechtigt, der vermutete Fehler liegt nicht vor).** r ist nicht die erste Phasenkoordinate, der Satz gilt auch bei Phase −1. Im Code ist r = `nativeOutletSurvival` = (1−8λ(1−λ))² mit dem Winkelwert λ = (q−1)/q³ benachbarter Breiten, also eine feste positive Zahl. Im Text fehlt das vollständig. Vorschlag: eigenes Symbol und ein Satz.

> Sei \(s=(1-8\lambda(1-\lambda))^2>0\) mit \(\lambda=(q-1)/q^3\) der Überlebensfaktor des Auslasses. Unter der Normierung \((1+s)t=1\) …

> Let \(s=(1-8\lambda(1-\lambda))^2>0\), with \(\lambda=(q-1)/q^3\), be the outlet survival factor. Under the normalization \((1+s)t=1\) …

**V3 · „Woher das i kommt“ (berechtigt).** Auf V_pair wird J über die geordneten Paare definiert, die endlichen Response-Summen nähern dieses J an. „In jeder Ebene dreht die Response um neunzig Grad“ sagt mehr. Tatsächlich aus der Response entsteht eine Vierteldrehung in §6.4. Vorschlag für die letzten beiden Sätze:

> Mit der Reihenfolge der Inkremente legen wir in jeder Ebene die positive Vierteldrehung fest. Endliche Response-Summen nähern sie in Energie an. In §6.4 entsteht eine Vierteldrehung unmittelbar aus dem Kommutator zweier Responses.

> The order of the increments fixes the positive quarter-turn in each plane. Finite response sums approximate it in energy. In §6.4 a quarter-turn arises directly from the commutator of two responses.

**V4 · Satz 4 einordnen (berechtigt).** Die Formel gilt für je zwei orthogonale Teilprojektionen einer Projektion. Der Inhalt für Ω ist, dass Geschwistersektoren diese Voraussetzung erfüllen und jeder Kindsektor nichttrivial ist. Ein Satz im Beweisabsatz genügt.

**V5 · Belegstand (teilweise berechtigt).** `a289477c` ist der Lean-Stand, `7acee5e` ein Manuskriptstand. Das ist kein Widerspruch. Aktualisieren: der Kernel-Link auf S. 1 zu `d38d4383` und in §12 der Hinweis auf die späteren Prüfungen.

## Lohnende Ergänzungen

- **Zu Satz 5:** die geschlossene Form oben, eine kurze Beweisskizze und der Eigenwert −7/64 als Rechenbeispiel. Das macht den stärksten Satz nachrechenbar.
- **§8.1:** Der Faktor 2 gehört genau zum Paar aus 2 und 3 Kindern, denn J² = −I verlangt (a−1)(b−1) = 2. Von mir für alle a, b bis 6 bestätigt. Er ist ein anderer Faktor als ρ in §6.4.
- **§9.3 und §11:** Die Fensterleiter ist die skalierte su(2)-Leiter zum Spin m/2 mit [D,U] = r(1−2N/m), der Grenzfall die bekannte Kontraktion zum Oszillator (Holstein-Primakoff). Relation nachgerechnet, Literaturstelle noch zu belegen.
- **Symbole:** r steht für Breite, Skala und Überlebensfaktor, P für mehrere Projektionen. Mindestens r trennen.

## Nicht übernommen

- **Oszillator „passend gewählt“:** Der Text sagt schon offen, dass die Gewichte für die gegebene Skala konstruiert werden.
- **§8.4:** Auch dort nennt der Text die geordnete Bedingung ausdrücklich als Auswahlregel.
- **Paper teilen:** keine Prüffrage, das entscheidet Antaris.

## Für Dot und ChatGPT

Textvorschläge V1 bis V3, die geschlossene Form und das Prüflemma sind von mir und nicht unabhängig geprüft. Bitte besonders V1 gegen G534, G480 und G551 lesen.
