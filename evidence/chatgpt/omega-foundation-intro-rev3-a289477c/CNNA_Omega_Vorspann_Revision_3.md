# CNNA – Konstruktion, Response und mathematische Abhängigkeiten

Revision 3 · 28. Dezember 2026 · Entwurf für den gemeinsamen Vorspann

## Gemeinsamer Vorspann

Wir konstruieren einen gerichteten Baum aus Zahlen und endlichen Wörtern. Auf ihm wählen wir die ungewichtete Kantenenergie. Die Reduktionen verändern die Randfrage auf diesem Träger. An ihnen lässt sich prüfen, welche Strukturen aus den gewählten Daten folgen, was beim Übergang erhalten bleibt und welche Voraussetzung für eine Folgerung gebraucht wird.

**Definition 1 (Träger).** In der Typentheorie von Lean verwenden wir endliche Wörter, die daraus konstruierten natürlichen Zahlen $\mathbb N_\star$ und die ganzen Zahlen $\mathbb Z_\star$ in Normalform. Für das Achsenlabel $0$ ist

$$
\Omega=\mathbb Z_\star\;\sqcup\;
\bigl(\mathbb Z_\star\times(\mathbb N_\star\setminus\{0\})
                         \times\mathrm{List}(\mathbb N_\star)\bigr).
$$

Am Achsenknoten $z$ führt Kind $0$ zu $z+1$. Jedes andere Kind beginnt einen Seitenast. Im Seitenast setzt der Kindschritt einen Buchstaben vor die gespeicherte Liste. Der Vorgänger nimmt den letzten Schritt zurück. Die Höhe erhöht sich bei jedem Kindschritt um eins und läuft auf der Achse über $\mathbb Z_\star$. Das Abschälen der Wörter führt zur Achse und zeigt den Zusammenhang. Ein endlicher ungerichteter Kreis hätte an einem Knoten maximaler Höhe zwei Vorgänger. Daher ist der Graph ein Baum. Jeder Knoten hat einen Vorgänger und die durch $\mathbb N_\star$ indizierten Kinder. Die Wurzellosigkeit und die Unendlichkeit in beiden Höhenrichtungen folgen daraus. [Induktiver Träger und Kanten](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L823) · [Höhe](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L848) · [Zusammenhang](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L1177) · [Kreisfreiheit](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L1349) · [Wurzellosigkeit](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/Ends/Rootless_Ends/H0CommonPast.lean#L30)

**Definition 2 (Energie und Response).** Für eine duplikatfreie endliche Menge primitiver Kanten $F$ und $u:\Omega\to\mathbb Q_\star$ setzen wir

$$
\mathcal E_F(u)=\sum_{\{x,y\}\in F}(u(x)-u(y))^2.
$$

Wir wählen den Leitwert $1$ an jeder Kante. Zu einer nichtleeren endlichen Anschlussmenge $A\subset\Omega$ und $g:A\to\mathbb Q_\star$ sei $E_A(g)$ das Minimum der rationalen $M$, für die eine globale Fortsetzung $u|_A=g$ mit $\mathcal E_F(u)\le M$ für alle $F$ existiert. Der Randstrom des Minimierers ist die Dirichlet-zu-Neumann-Antwort $\Lambda_Ag$. [Energie und Schranke](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G0bEnergyDomain.lean#L12) · [Variationsproblem](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G0uPrimitiveResponse.lean#L8) · [Randinströme und Matrixwirkung](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j20IntrinsicDtNMatrixAction.lean#L202)

**Satz 1 (Endliche Rechnung).** Für die tatsächlichen Anschlüsse $A\subset\Omega$ aus Definition 2 sind $u_A$ und $E_A(g)$ eindeutig bestimmt. Der Gradient von $u_A$ wird von der minimalen geodätischen Hülle von $A$ getragen. Wählt man einen Anschluss in $A$, erhält man diese Hülle als Vereinigung der Wege von ihm zu den übrigen Anschlüssen. Die konstante Fortsetzung auf jeden Außenast kostet null. Auf der Hülle ist die Energieform auf Variationen mit Nullspur positiv definit. Das zugehörige lineare System hat daher eine eindeutige rationale Lösung. Der Solver und $\Lambda_A$ sind exakt. Jede zulässige Achsenkarte, die dieselben tatsächlichen Anschlüsse darstellt, liefert dieselben Matrixeinträge. [Existenz und Eindeutigkeit](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j13IntrinsicEnergyResponse.lean#L43) · [Hülle und Außengradient](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G53PrimitiveFiniteHullVariationalEquivalence.lean#L26) · [Solver](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G172ConstructiveFiniteOmegaSolver.lean#L118) · [Randmatrix](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G173ExecutableFiniteDtN.lean#L48) · [Kartenunabhängigkeit](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j19IntrinsicDtNEntries.lean#L125)

**Satz 2 (Exakte Verfeinerung).** Seien $\varnothing\ne A\subseteq B\subset\Omega$ endlich und $h:B\to\mathbb Q_\star$ mit $h|_A=g$. Für die beiden freien Minimierer gilt

$$
E_B(h)=E_A(g)+\mathcal E(u_B-u_A).
$$

Die Differenzenergie ist eine endliche Summe. Der gemischte Term verschwindet, weil $u_B-u_A$ auf $A$ null ist und $u_A$ dort frei minimiert. Also gilt $E_B(h)=E_A(g)$ genau für $h=u_A|_B$. Insbesondere ist $E_A(g)=\min_{h|_A=g} E_B(h)$. In Matrixform ist dies die Schur-Elimination von $B\setminus A$. [Exakte Differenzenergie](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j29GlobalExactEnergyGap.lean#L217) · [Freie Elimination](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j21IntrinsicTerminalElimination.lean#L131) · [Schur-Brücke](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j22IntrinsicSchurRefinement.lean#L197)

**Satz 3 (Kontrollierte Vervollständigung).** Seien $g:\Omega\to\mathbb Q_\star$ fest und $A_0\subseteq A_1\subseteq\cdots$ nichtleere endliche Anschlussmengen. Der Anschlussanker liegt in $A_0$. Schreibe $E_n=E_{A_n}(g|_{A_n})$ und $u_n=u_{A_n}$. Für $n\le m$ gilt

$$
\mathcal E(u_m-u_n)=E_m-E_n.
$$

Ein gegebener Cauchy-Modulus der $E_n$ kontrolliert daher mit derselben Schranke die Differenzenergie. Ist die Kette zudem kofinal, liegt jeder Knoten schließlich im Anschluss. Im reellen Energieträger hat das Grenzpotential am Eichpunkt $p$ die Werte $\operatorname{ofQ}(g(v)-g(p))$. Der Energiegrenzwert ist in $\mathrm{TreeR}(\mathbb Q_\star)$ die kleinste obere Schranke der per $\operatorname{ofQ}$ eingebetteten endlichen Energiesummen von $g$. Bei festem $g$ liefern zwei kofinale Ketten mit je gegebenem Modulus denselben Energiegrenzwert und bei gleichem Eichpunkt dasselbe Potential. [Kettenidentität](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j30EnergyCauchyCriterion.lean#L19) · [Kontrollierte Spur](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G201CofinalTraceCompletion.lean#L8) · [Identifikation des Potentials](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G201CofinalTraceCompletion.lean#L103) · [Kettenunabhängiges Potential](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G201CofinalTraceCompletion.lean#L125) · [Exakte Energie](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G209CofinalExactEnergy.lean#L8) · [Kettenunabhängige Energie](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G209CofinalExactEnergy.lean#L56)

**Logische Grenze.** Für eine explizit konstruierte kofinale Anschlusskette impliziert die Aussage „für jedes rationale $g$ mit beschränkter Energie existiert ein Cauchy-Modulus der $E_n$“ das Entscheidungsprinzip LPO: Für jede binäre Folge gilt, dass sie überall null ist oder ein Index mit Wert eins existiert. [Kofinale Moduli und LPO](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G223ExplicitCofinalSchedule.lean#L179)

**Korollar (Rückgewinnung der Terminalabstände).** Für eine endliche duplikatfreie Liste von Labels mit entscheidbarer Gleichheit, einem darin enthaltenen Bezugslabel und zwei injektiven Platzierungen in $\Omega$ stimmen die beschrifteten DtN-Matrizen genau dann überein, wenn sämtliche beschrifteten Terminalabstände übereinstimmen. [Rekonstruktionssatz](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G741LabelledDtNReconstruction.lean#L214)

Die endliche Rechnung, die Wirkung weiterer Randvorgaben und die kontrollierte Vervollständigung folgen aus derselben Energie. Die Differenzenergie verbindet ihre Aussagen. Die Rekonstruktion zeigt, welche Geometrie in der Antwort erhalten bleibt. LPO lokalisiert eine Grenze der Verallgemeinerung. Auch der unendliche Rest kann eine Bedingung erzwingen. Fixiert man alle bis auf endlich viele Kinder eines Knotens auf denselben Wert, zwingt jede endliche Energieschranke den Knoten auf diesen Wert. Für diese Fragen genügen die Definitionen, die angegebenen Daten und ihre mathematischen Voraussetzungen. [Cofinite Randvorgabe](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G230CofiniteSiblingPinning.lean#L47)

## Belegteil


### 1. Sparsame Konstruktion

Die Sparsamkeit ist relativ zur verwendeten Typentheorie. Listenbildung, rekursive Definition, Induktion und Quotientenbildung sind Teil des mathematischen Rahmens. $\mathbb Z_\star$ entsteht hier durch Normalformen, $\mathbb Q_\star$ und $\mathrm{TreeR}(\mathbb Q_\star)$ durch verschiedene Quotienten. Für die verwendeten Beweise sind die Axiome ausweisbar. Der formale Abhängigkeitsgraph dokumentiert die konkrete Herleitung. Ein anderer Beweis kann einen anderen Graphen haben. Eine logische Äquivalenz oder ein Hindernis zur Rekonstruktion ist eine Aussage über die Abhängigkeit relativ zur genannten Basis. [Zahlen](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Numbers/TreeNumbers/PathNaturals.lean#L16) · [Normalform](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Numbers/TreeNumbers/PathIntegers.lean#L91) · [Rationale Klassen](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/PathRationals/TreeNumbers/PathRationalField.lean#L25) · [Reelle Klassen](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Completions/TreeAnalysis/RealQuotient.lean#L42) · [Axiome in Lean](https://lean-lang.org/doc/reference/latest/Axioms/) · [Leitgedanke](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8144230504)

An Ω sind drei Operationen zu unterscheiden.

| Operation | Was festliegt und was variiert |
|---|---|
| Adressieren | Die Darstellung $\Omega_a$ verwendet ein Achsenlabel $a$. Der Tausch $a\leftrightarrow b$ bildet $\Omega_a$ und $\Omega_b$ bijektiv aufeinander ab, wenn die Kinderlabels mitgetauscht werden. Ein strikter Erhalt jedes Labels ist bei $a\ne b$ ausgeschlossen. Kanten und Energiesummen werden bei mitgeführten Daten transportiert. |
| Ausschneiden | Positive endliche Arity-Schnitte behalten die ganze Achse und lassen dennoch Knoten aus. Ihre Vereinigung deckt Knoten und Kanten ab. Bei einem endlichen Vorwärtskegel kommen ein Startknoten und eine Tiefengrenze hinzu. |
| Reduzieren | Die Daten $A,g$ legen die Frage fest. Die Fortsetzungen leben auf ganz Ω. Für nichtleeres endliches $A$ gibt es eine Achsenkarte, die genau diese Anschlüsse abdeckt. |

Der Labeltausch ist als Lean-Prüflemma ausgeführt. Der Transport der Energieschranken folgt daraus durch Anwendung auf endliche Kantenmengen. Die gemeinsame rückwärtige Endklasse und ihre Trennung von vorwärtigen Endklassen gehören zum gerichteten Träger. Die Achsen-Null ist ein Koordinatenwert. Keine Stelle ist Fixpunkt aller Achsentranslationen. [Labeltausch](https://github.com/antaris82/CNNA-Research/blob/51e0b0d795548b2b448bdc1a32fb1445f4a9c3d5/evidence/claude/omega-intro-review-47904e0a-addendum/Relabel.lean) · [Strikt labeltreue Abbildungen](https://github.com/antaris82/CNNA-Research/blob/f5cc19758351975e7d03286fad6a78b10b54e1d6/evidence/claude/omega-intro-review-47904e0a/Check.lean#L36) · [Schnitt](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FiniteSlices/Rootless_Global/G0kFiniteOmegaSlices.lean#L11) · [Überdeckung](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L1032) · [Enden](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/Ends/Rootless_Ends/H1e7eDirectionalEndInjection.lean#L6) · [Translation](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0148/GenesisResponseOrder.lean#L177)

Die Einheitsleitwerte sind die parameterfreie Wahl innerhalb der angegebenen kantenlokalen quadratischen Form. Ein gemeinsamer Faktor $c>0$ skaliert Energie und Strom, während der Minimierer gleich bleibt. Nichtuniforme Leitwerte benötigen eine Gewichtungsregel. Das gilt auch für eine Regel ohne frei einstellbare Zahl, etwa „Gewicht 2 an Label 0, sonst 1“. Diese Regel ist mit labeltreuen Symmetrien verträglich. Verlangt man zusätzlich Invarianz unter den richtungstreuen Automorphismen des **unbeschrifteten** Baums, erzwingt deren Kantentransitivität in dieser Formklasse konstante Koeffizienten. Man prüft einen Koeffizienten mit einem Potential, das nur an dieser Kante springt. Dies ist eine bedingte mathematische Begründung, die zur Definition der ungewichteten Energie nicht gebraucht wird. [Energieform](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G0bEnergyDomain.lean#L12) · [Dots Präzisierung](https://github.com/antaris82/CNNA-Research/blob/4fcdab061ef598523c260654cd89dbeb077223d9/evidence/dot/omega-foundation-review-47904e0a/DOT_GUTACHTEN_REV2.md)

Die Richtung liegt in der Vorgängerrelation. Die Energie einer einzelnen Kante ist beim Tausch ihrer Endpunkte invariant. Auch die freie Antwort wird von jedem Automorphismus des unbeschrifteten ungerichteten Baums mittransportiert, wenn man Anschlüsse und Randdaten mitführt. Dazu werden die endlichen Kantenmengen im Variationsproblem bijektiv umbenannt. Wer aus einer reduzierten Antwort auf die Vorgängerrichtung schließen will, muss angeben, welche richtungsabhängige Information die Eingabedaten tragen. [Vorgängerrelation](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L833) · [Kantenenergie](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G0bEnergyDomain.lean#L12)

Die Beweise verwenden Typen, Inzidenz, Randdaten und die gewählte Energieform. Das ist der mathematische Sinn von „ohne ontische Setzung“. Eine physikalische Deutung wäre eine weitere Aufgabe. Die Sparsamkeit bezieht sich auf diese ausdrücklich angegebenen Daten innerhalb der verwendeten Typentheorie.

### 2. Welche Information die endliche Antwort enthält

Der Randstrom fließt mit der Konvention des Bestands vom Anschluss in das Netz. Er nutzt die inzidenten Kanten, auf denen im freien Minimierer ein Gradient verbleibt. Mit der unhalbierten Kantensumme gilt

$$
E_A(g)=\langle g,\Lambda_Ag\rangle.
$$

Auf der Hülle folgt dies aus der diskreten Green-Identität. Der Kartenbezug und die globale Stromrepräsentation transportieren es zur intrinsischen Antwort. Claudes `energy_eq_current_pairing` prüft diese globale Fassung zusätzlich in Lean. Für einen beliebigen Knoten und ein beliebiges Potential wäre eine unendliche Stromsumme eine weitere Definitionsfrage. Der explizite Schichtzeuge des Bestands hat unendlich viele nichtverschwindende Ausgangsflüsse. [Endliche Energieidentität](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/LocalStars/Response/LocalStar/TreeDirichlet.lean#L438) · [Globaler Matrixbezug](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j20IntrinsicDtNMatrixAction.lean#L202) · [Prüflemma](https://github.com/antaris82/CNNA-Research/blob/f5cc19758351975e7d03286fad6a78b10b54e1d6/evidence/claude/omega-intro-review-47904e0a/Quad.lean#L37) · [Schichtzeuge](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G0aFiniteFluxGate.lean#L83)

Die Antwort bestimmt auf einem beschrifteten endlichen Anschlusssatz genau die Terminaldistanzen. Für zwei injektive Platzierungen derselben duplikatfreien Labelliste mit enthaltenem Bezugspunkt beweist der Bestand die Äquivalenz

$$
\text{alle beschrifteten DtN-Einträge stimmen überein}
\quad\Longleftrightarrow\quad
\text{alle beschrifteten Terminaldistanzen stimmen überein}.
$$

Die Green-Matrix in der Eichung $a$ hat Einträge $\frac12(d(a,x)+d(a,y)-d(x,y))$. Sie ist auf dem geerdeten Teil die Inverse der DtN-Matrix. Das ist eine Rekonstruktion von terminaler Geometrie, auch wenn eine einzelne Spur globale Potentiale nur teilweise erfasst. [Zweipunktproblem](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G46ComputedTwoTerminalResponse.lean#L27) · [Dreipunktformel](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G200GreenThreePoint.lean#L152) · [Geerdete Inverse](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G734GreenOverlapAndDtNInverse.lean#L152) · [Äquivalenz](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G741LabelledDtNReconstruction.lean#L214)

### 3. Wirkung des Rests und Kopplung von Bereichen

Für eine freie endliche Randfrage verschwindet der Gradient außerhalb der tatsächlichen Terminalhülle. Werden weitere Werte vorgeschrieben, misst der Energiesprung exakt die Abweichung vom ursprünglichen Minimierer. Schon am Einheitsstern ist der Unterschied sichtbar: Bei Blattwerten $0,1$ kostet das freie Problem $1/2$. Mit einem dritten Blatt auf $1$ kostet es $2/3$. Der Hauptblock der Dreipunktmatrix entspricht dem Festhalten des dritten Wertes auf null und liefert für $0,1$ ebenfalls $2/3$. Die Schur-Elimination liefert $1/2$. [Sättigung der Hülle](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G53PrimitiveFiniteHullVariationalEquivalence.lean#L26) · [Energielücke](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j29GlobalExactEnergyGap.lean#L217) · [Schur-Brücke](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j22IntrinsicSchurRefinement.lean#L197)

Eine unendliche Zahl gleichlautender Randvorgaben kann eine harte Bedingung erzwingen. Sind bis auf endlich viele Kinder von $v$ alle auf $c$ festgesetzt und gilt die globale Energieschranke $M$, dann wäre bei $u(v)\ne c$ der Ausdruck $N(u(v)-c)^2$ für genügend großes $N$ größer als $M$. Folglich $u(v)=c$. Für den bewiesenen Sternfall mit $m\ge1$ verschiedenen Ausnahmekindern mit Werten $a_i$ und $N$ zusätzlichen Kindern mit Wert $c$ lautet die endliche Energie

$$
\sum_{i=1}^{m}(a_i-c)^2-
 \frac{\left(\sum_{i=1}^{m}(a_i-c)\right)^2}{m+N}.
$$

Die Werte $a_i$ dürfen übereinstimmen. Minimierung über den Zentralwert liefert die Formel. Der subtrahierte Term ist genau die Differenzenergie zwischen diesem freien Minimierer und der cofiniten Lösung. Für die vollständige cofinite Randfrage stehen Existenz und Eindeutigkeit im Bestand. Die analoge Behauptung, eine ganze Vorwärtsschicht bestimme jede endlichenergetische Fortsetzung, ist falsch. Der Code konstruiert für jede Schichttiefe eine nichttriviale Nullspur. Die Nullspur kann gleichwohl ein eindeutiges freies Minimum besitzen. [Erzwungener Wert](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G230CofiniteSiblingPinning.lean#L47) · [Cofinites Minimum](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G233CofiniteSiblingEnergy.lean#L81) · [Exakte Differenzenergie](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G240FiniteTraceCofiniteLimit.lean#L111) · [Grenzabschätzung](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G240FiniteTraceCofiniteLimit.lean#L333) · [Schicht-Gegenbeispiel](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G235FullLayerNonuniqueExtension.lean#L128)

Für endlich viele kompatible Teilgebiete hat der Bestand ein Verklebe- und Bilanzkriterium. Die lokalen Lösungen müssen auf gemeinsamen Endpunkten übereinstimmen, die lokalen Minimalitätsbedingungen erfüllen und die Ströme gegen alle zulässigen Schnittstellentests ausgleichen. Das ist eine Aussage über das vorgelegte endliche Kantenproblem. [Natives Schnittstellenkriterium](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G202ManyRegionGluing.lean#L275)

**Zwei getrennte Hüllen. Analytisch bewiesen und unabhängig gegengeprüft.** Seien $A,B$ nichtleere endliche Anschlussmengen mit knotendisjunkten Hüllen. Ihr Verbindungsweg hat Länge $d$ und die Tore $p\in H_A,\ q\in H_B$. Sei $R_A(p)$ der Widerstand von $p$ gegen das gemeinsam geerdete $A$, gleich null für $p\in A$. Definiere $R_B(q)$ entsprechend. Bei denselben vorgegebenen rationalen Werten gilt

$$
E_{A\cup B}
=E_A+E_B+
 \frac{(u_A(p)-u_B(q))^2}{R_A(p)+d+R_B(q)} .
$$

Für $p\notin A$ kostet eine Abweichung $t-u_A(p)$ der Torspannung genau $C_A(t-u_A(p))^2$, mit $C_A=E_{A\cup\{p\}}(\delta_p)>0$ und $R_A=1/C_A$. Nullwiderstand heißt, dass die Torspannung vorgegeben ist. Die gleiche Rechnung gilt am anderen Tor. Der Weg kostet die quadrierte Tordifferenz geteilt durch $d$. Die drei Spannungsdifferenzen summieren sich zur freien Tordifferenz $\Delta$. Für positive Teilwiderstände $R_i$ ergibt die quadratische Ergänzung das Minimum $\Delta^2/\sum_iR_i$. Frei bleibende Außenäste tragen null bei.

Das ergibt einen einzelnen skalaren Kopplungskanal für diese beiden Hüllen. Die Zusatzenergie verschwindet genau bei gleichen freien Torwerten. Der Faktor fällt wie $1/(d+\mathrm{const})$, wenn die Hüllenprofile festbleiben. Die Formel ist als Ganzes bislang ein analytischer Beleg. Für beliebig viele oder überlappende Regionen gilt dieses Ein-Tor-Argument nicht pauschal. „Paarenergien genügen nicht“ wäre zu stark: Am Dreistern ist die **Summe unabhängiger Paarenergien** bei $0,1,1$ gleich $1$ und die gemeinsame Energie gleich $2/3$. Die **vollständige Matrix aller Paarabstände** bestimmt dagegen die gemeinsame beschriftete DtN-Antwort exakt. [Claudes Herleitung](https://github.com/antaris82/CNNA-Research/blob/cae17b5d96ff2975799019c3bc0cf8cfd9aff842/evidence/claude/omega-intro-review-47904e0a-addendum-2/NACHTRAG_2.md) · [Dots Gegenprüfung](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8144527708) · [Nativer Vergleich aller Terminaldistanzen](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G741LabelledDtNReconstruction.lean#L214)

### 4. Wo reelle Größen entstehen

Es gibt drei mathematisch verschiedene Stufen.

1. **Rationale Stufe.** Die endlichen Ω-Antworten sind exakte rationale Daten. Für ein festes rationales Potential bleiben seine zertifizierten Schnittgrenzwerte an dessen rationale Kantenwerte gebunden. Der Bestand zeigt dies scharf am $\sqrt5$-Kantenelement. Dieses ist weder das Bild eines rationalen Potentials noch zertifizierter Schnittgrenzwert eines festen rationalen Potentials. [Irrationales Kantenelement](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G284IrrationalEnergyElement.lean#L43)
2. **Kontrollierte Vervollständigung.** $\mathrm{TreeR}(\mathbb Q_\star)$ ist als Quotient rationaler Cauchy-Daten mit Modulus konstruiert. Für ausdrücklich repräsentierte Cauchy-Türme existiert der Diagonalgrenzwert. Energetisch kontrollierte Potentialfolgen ergeben den benannten Ω-Energieträger. Eine kofinale Kette mit endlichem Gradiententräger des festen Datums stabilisiert sogar exakt. [Cauchy-Türme](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Completions/TreeAnalysis/CompletenessScope.lean#L270) · [Kettenmodulus](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G0j30EnergyCauchyCriterion.lean#L114) · [Stabilisierung](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G192FiniteGradientChainStabilization.lean#L8)
3. **Allgemeine Vollständigkeit und Darstellung.** Eine Hebung der Folge von Skalarklassen zu Repräsentanten (`SequenceLifting`) genügt mit gegebenem Modulus für den allgemeinen skalaren Grenzwertsatz. Ohne gegebenen Modulus sind im entsprechenden Satz die Hebung und `ChoiceNN` gemeinsam hinreichend. In der Ω-Energie ist schon die Vollständigkeit auf einer festen Kante, in den exakt definierten Klassen, äquivalent zur entsprechenden skalaren Vollständigkeit. Fixiere einen Eichpunkt $p$. Ist jedes Element von $\mathrm{OmegaPinnedRealEnergyCarrier}(p)$ im benannten Haar-Sinn darstellbar, dann folgt LPO. [Mit Hebung](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Completions/TreeAnalysis/CompletenessScope.lean#L299) · [Mit Hebung und Auswahl](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Completions/TreeAnalysis/CompletenessScope.lean#L315) · [Ein-Kanten-Äquivalenz](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G743ScalarEnergyCompleteness.lean#L82) · [Globale notwendige Bedingungen](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/ConsolidatedR51/PinnedCompletenessNecessary.lean#L20)

**Dieselbe skalare Äquivalenz auf einer Kante.** Fixiere die Kante $e=(v,w)$. Das rationale Potential $u_s$ sei null auf der Schnittseite von $v$ und konstant $s$ auf der Seite von $w$. Sein einziger Gradient liegt auf $e$. Damit

$$
\mathcal E(u_s-u_t)=(s-t)^2.
$$

Rationale skalare Cauchy-Daten modulo asymptotischer Gleichheit entsprechen genau den zugehörigen Ein-Kanten-Daten modulo verschwindender Differenzenergie. Man erhält eine injektive Abbildung von $\mathrm{TreeR}(\mathbb Q_\star)$ in den bei $v$ gepinnten **benannten Energiequotienten**. Der negative gerichtete Kantendrop liest den Skalar auf diesem Bild zurück.

Das ist eine Verträglichkeitsbrücke zwischen zwei Konstruktionen, keine zweite unabhängige Definition der reellen Zahlen. Entscheidend ist die Energie **der Differenz**. Die beiden Einzelenergien für $+1$ und $-1$ sind gleich, ihre Differenzenergie ist $4$. Claudes Brücke ist als Lean-Prüflemma ausgeführt und von Dot am Quelltext gegengeprüft. Der signierte Ein-Kanten-Leser und die getrackte Approximation stehen bereits im Bestand. [Ein-Kanten-Leser](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G282OneEdgeRealEmbedding.lean#L58) · [Rationale Stufen](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G289OneEdgeCompletion.lean#L10) · [Energieäquivalenz](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G314TrackedRepresentativeKernel.lean#L9) · [Prüflemma zur Einbettung](https://github.com/antaris82/CNNA-Research/blob/910cf5ea27119f9eea033c4797cbca8f3daacf10/evidence/claude/omega-intro-review-47904e0a-addendum-4/RealFromResponse.lean#L18) · [Gegenprüfung](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8144527708)

### 5. Auflösung, semiklassischer Grenzfall und Kontinuum

Auf der endlichen diskreten Stufe (Bottom) liegen die rationalen Antworten auf konkreten Anschlussdaten. Die mittlere Stufe (Middle) verlangt Familien derselben Präparationen und Auslesungen bei wachsender Auflösung sowie einheitliche Fehlerschranken. Den Übergang zur klassischen Stufe (Top) muss man an eigenen Vergleichsabbildungen, an den Grenzbeobachtbaren und an ihrer Dynamik prüfen. Ein semiklassischer Grenzsatz hat deshalb eigene Skalierungs- und Konvergenzvoraussetzungen. Die Energievervollständigung aus Satz 3 liefert einen gepinnten Energieträger. Eine Identifikation mit einem klassischen oder physikalischen Kontinuum wäre ein weiterer Satz. [Grenzstufen und Vergleichsdaten](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/knowledge/reports/PAPER_H/LIMITS.md#L7)

### 6. Drei verschiedene Grenzen eines Rückwegs

| Frage | Beispiel und Status |
|---|---|
| Ist die gesuchte Information durch die reduzierte Größe bestimmt? | Am markierten Viererstern liefern zwei **ausdrücklich definierte** vollständige Reihenfolgen dasselbe Endnetz und verschiedene Orientierungswerte. Ein Leser allein aus dem Endnetz kann beide Werte nicht liefern. Chronologisch gelesen sind `ordId` und `ordSw` die zulässigen Folgen $(0,1,2,3)$ und $(1,0,2,3)$ mit den Orientierungen $+1$ und $-1$. Die Nummerierung zeichnet die aufsteigende Folge aus. Die Wahl der Reihenfolge ist ein Datum der markierten Historie. Nativ. [Endnetz und Orientierung](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/LocalStars/Algebra/LocalStar/ZornInformation.lean#L74) · [Chronologie und Vorzeichen](https://github.com/antaris82/CNNA-Research/blob/97d2fa374716de07fb7335fc60bf18b8e3aa5b39/evidence/claude/omega-intro-review-rev2-747c51db/Rev2Probe.lean) · [Vertauschung der Reihenfolge](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/LocalStars/History/LocalStar/HistoryDuality.lean#L69) |
| Kann man allgemein eine Entscheidung oder Repräsentanten gewinnen? | Die universelle Aussage $\forall x\in\mathrm{TreeR}(\mathbb Q_\star),\ x=0\lor\mathrm{RApart}(x,0)$ ist äquivalent zu LPO. Apartness liefert eine positive untere Schranke für den Betrag der Differenz. Invertierbarkeit aus bloßer Nichtnullheit ist äquivalent zum Markov-Prinzip. Die universelle baryzentrische Auswahl im angegebenen Träger ist äquivalent zu `ChoiceNN`, wenn ein Kind als expliziter Zeuge vorliegt. Für Strahlen über einem Alphabet mit entscheidbarer Gleichheit und zwei verschiedenen Zeichen hat die universelle Disjunktion Gleichheit oder Ungleichheit genau die Stärke von WLPO. Mit einer nachgewiesenen Abweichung an einem Index anstelle der bloßen Ungleichheit ist es LPO. Die Folien-Zweigentscheidung ist eine präzise logische Vergleichsaussage. Nativ. [Apartness und LPO](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Completions/TreeAnalysis/ApartnessStrength.lean#L369) · [Inversion und Markov](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Completions/TreeAnalysis/ApartnessStrength.lean#L349) · [Strahlen und WLPO/LPO](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Foundation/Completions/TreeAnalysis/RayDecisionPrinciples.lean#L112) · [Baryzentrische Auswahl](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/LocalStars/Completions/LocalStar/BarycentricChoiceRetract.lean#L48) · [Folienzweig](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0190/GenesisFoilSelectionNoGo.lean#L129) |
| Lassen die Kriterien mehrere Grenzmodelle zu? | Im analytischen Vergleich von Paper H lässt derselbe renormierte Zähloperator mit den dort gewählten Realisierungen sowohl einen kovarianten Grenzfall der Masse null als auch einen der Masse eins zu. Die räumlichen Translationen und Boosts kommen aus den gewählten Zellen. Status: analytischer Vergleich. [Grenzmodelle](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/knowledge/reports/PAPER_H/LIMITS.md#L44) |

Bei zwei verschiedenen markierten Kindern kehrt das Vertauschen der Reihenfolge das Vorzeichen des Historienoperators um. Nach Elimination des Zentrums verschwindet der Kommutator der beiden geschachtelten Selektionsantworten. Außerdem ist dieselbe primitive Kante Kindkante des einen und Elternkante des nächsten Sterns. Für die **markierte** Ebene mit zwei ausgewählten Kindern am Elternstern, drei am Kindstern, duplikatfreien Listen und gemeinsamer Kante liefern die beiden Projektoren den Operator $J=2(PQ-QP)$. Auf dieser Ebene gilt $J^2=-1$, $J^4=1$. Die zweimalige Konjugation ist auf dem angegebenen Vektorraum von Operatoren die Identität, obwohl $J^2$ jeden von null verschiedenen Zustandsvektor der Ebene negiert. Das ist ein konkretes Vorzeichenverhalten einer Doppelwirkung. Im separaten endlichen Quaternionen-Fixture besitzt die sichtbare Projektion auf die Kleinsche Vierergruppe keinen multiplikativen Rechtsinversen. Der Beweis gewinnt die Einheitserhaltung aus der Idempotenz des Bildes der Einheit. Die markierte $J$-Ebene und das Fixture belegen jeweils endliche Aussagen. [Historie und Schur-Verlust](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G141OmegaHistoricalDualSchurGate.lean#L25) · [Gemeinsame Kante](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/GlobalOmega/FreeResponse/Rootless_Global/G102AdjacentStarOverlap.lean#L13) · [Markierte Ebene](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G599MarkedShellCliffordPlane.lean#L48) · [Doppelte Konjugation](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G603MarkedShellSpinAction.lean#L136) · [Quaternionen-Fixture](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0125/QuaternionFixture.lean#L39)

Zu kosmologischen Deutungen gehört die gleiche Prüfung der Quantoren. Der vorhandene ActiveWorld-Kandidat berichtet für jede endliche Länge von einer nahegelegenen gültigen Fortsetzung mit erhaltenen Paarungen. Das liefert weder eine beliebig vorgeschriebene Folge noch eine kohärente unendliche Trajektorie oder eine thermische Verteilung. Spektrum, Winkel- oder Polarisationskorrelation und Rotverschiebung des Mikrowellenhimmels sind durch diese Aussagen nicht hergeleitet. [Forschungsentwurf](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/candidates/CR-chatgpt-0b25114c288743cb8e069f09fec94356/72959abf512d4fa8854b0b30c6661a2d/ActiveWorld.lean#L86) · [Scope der kosmologischen Frage](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/candidates/CR-chatgpt-0b25114c288743cb8e069f09fec94356/72959abf512d4fa8854b0b30c6661a2d/CRITICAL_RESPONSE.md#L96) · [Dots Quellenabgleich](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8144536703)

## Stand der Gegenprüfung

- **Quellenstand.** Die native Lean-Quelle und der HOST_0206-Export sind zwischen der Basis beider Gutachten `8114cd16` und dem für diese Auswertung gelesenen `a289477c` unverändert. Ich habe Dots 69 Deklarationsbindungen mit den Git-Quellhashes und den archivierten Typ-, Wert- und Zeilenangaben abgeglichen. Davon sind 20 echte Kataloganker. Gerade bei Solver, Elimination und Grenzresultaten ist zwischen einem archivierten Kernel-Endpunkt mit exakter Quellstelle und einem eigenen Kataloganker zu unterscheiden. [Dot, Erstgutachten](https://github.com/antaris82/CNNA-Research/blob/966a9a54b855fae7ede9f1f642069d617b91c0be/evidence/dot/omega-foundation-review-47904e0a/DOT_GUTACHTEN.md) · [Abgestimmte Präzisierung](https://github.com/antaris82/CNNA-Research/blob/4fcdab061ef598523c260654cd89dbeb077223d9/evidence/dot/omega-foundation-review-47904e0a/DOT_GUTACHTEN_REV2.md) · [Kanonischer Paper-Überblick](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/knowledge/reports/PAPER_INTERFACES.md#L44)
- **Claude und die Nachträge.** Die Belegdateien wurden gegen ihre Manifeste verifiziert. Claudes Axiomproben für die zitierten Sätze und seine Prüflemmas wurden aus den Logs nachgelesen. In diesen Proben treten höchstens `propext` und `Quot.sound` auf. Dots späterer Abgleich bestätigt den Labeltausch, den Ein-Kanten-Quotienten und den analytischen Zwei-Regionen-Beweis jeweils im genannten Geltungsbereich. [Erstgutachten](https://github.com/antaris82/CNNA-Research/blob/f5cc19758351975e7d03286fad6a78b10b54e1d6/evidence/claude/omega-intro-review-47904e0a/GUTACHTEN.md) · [Erster Abgleich](https://github.com/antaris82/CNNA-Research/blob/51e0b0d795548b2b448bdc1a32fb1445f4a9c3d5/evidence/claude/omega-intro-review-47904e0a-addendum/ABGLEICH.md) · [Regionen](https://github.com/antaris82/CNNA-Research/blob/cae17b5d96ff2975799019c3bc0cf8cfd9aff842/evidence/claude/omega-intro-review-47904e0a-addendum-2/NACHTRAG_2.md) · [Historie](https://github.com/antaris82/CNNA-Research/blob/a6db72e1a9b7b51b1172f864fdd34bfaf6bb8928/evidence/claude/omega-intro-review-47904e0a-addendum-3/NACHTRAG_3.md) · [Leitgedanke](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8144230504) · [Vervollständigung](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8144411646) · [Dots Gegenprüfung](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8144527708)
- **Rückläufe zu Revision 2.** Claude fand keinen falschen tragenden Satz und verlangte die Auflösung von sechs Quellverweisen, die Korrektur der chronologischen Lesung im Viererstern und die Präzisierung der Haar-Aussage für Elemente eines festen Trägers. Dot bestätigte den Ansatz und präzisierte die Hypothesen und Schlussfolgerungen der drei Sätze. Revision 3 arbeitet diese Punkte ein und nimmt die Terminalrekonstruktion als Korollar auf. Claude hat im archivierten Lauf mit Lean 4.35.0 neun Aussagen und 18 Axiomprofile geprüft. In diesen Profilen erscheinen höchstens `propext` und `Quot.sound`. Dot hat die Belege am Quelltext geprüft. Für Revision 3 habe ich die geänderten Formulierungen an den Beweisquellen und den gespeicherten Prüfausgaben nachgelesen. Ein eigener Lean-Neubau steht aus. [Claude, Gutachten](https://github.com/antaris82/CNNA-Research/blob/97d2fa374716de07fb7335fc60bf18b8e3aa5b39/evidence/claude/omega-intro-review-rev2-747c51db/GUTACHTEN_REV2.md) · [Claude, Lean-Ausgabe](https://github.com/antaris82/CNNA-Research/blob/97d2fa374716de07fb7335fc60bf18b8e3aa5b39/evidence/claude/omega-intro-review-rev2-747c51db/rev2_probe.log) · [Dot, Gegenprüfung](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8145163832)
- **Exakte rationale Gegenprobe.** Der ausführbare Anhang enthält die Rechnung und ihre Ausgabe. Sie prüft 256 endliche Bäume mit Einheitsleitwerten sowie vier Beispiele der endlichen Sternenergie. Die analytische Zwei-Hüllen-Formel trägt ihren Beweis im Belegteil.
- **Einordnung.** Die endlichdimensionale Spur und das Schur-Komplement stehen in der klassischen Kron-Reduktion. Kompatible Netze und Widerstandsformen sind bei Kigami untersucht, freie und verdrahtete Randprobleme bei unendlichen Netzen bei Jorgensen und Pearse. Die hier belegte Kombination ist der konstruktiv definierte Ω-Träger mit abzählbar unendlichem Knotengrad, exakter rationaler Auswertung auf demselben Träger, expliziter Energiefehlerkontrolle und nachgewiesenen Grenzen allgemeiner Rückwege. Damit ist eine mathematische Stärke beschrieben. [Dörfler und Bullo](https://arxiv.org/html/1102.2950v1) · [Kigami](https://doi.org/10.1006/jfan.1995.1023) · [Jorgensen und Pearse](https://arxiv.org/abs/0906.2535) · [Ω-Glossar](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/knowledge/reports/PAPER_GLOSSARY/CL-343.md)

## Anhang · Exakte rationale Gegenprobe

Die Rechnung löst das endliche Dirichlet-Problem durch rationale Gauß-Elimination. Je Fall werden die beiden Klemmenmengen durch Löschen einer Kante getrennt erzeugt. Geprüft werden Energie, Gleichheitskriterium und die geerdete Green-Inverse durch Anwendung auf alle Spalten der geerdeten Randmatrix. Die Zufallsstichprobe ist mit Startwert 20261228 festgelegt. Der Beleg ist mit der Python-Standardbibliothek ausführbar.

```python
from fractions import Fraction as Q
import random


def solve(rows, rhs):
    matrix = [list(map(Q, row)) + [Q(value)] for row, value in zip(rows, rhs)]
    for i in range(len(matrix)):
        pivot_row = next(k for k in range(i, len(matrix)) if matrix[k][i])
        matrix[i], matrix[pivot_row] = matrix[pivot_row], matrix[i]
        pivot = matrix[i][i]
        matrix[i] = [value / pivot for value in matrix[i]]
        for k, row in enumerate(matrix):
            if k != i and row[i]:
                factor = row[i]
                matrix[k] = [a - factor * b for a, b in zip(row, matrix[i])]
    return [row[-1] for row in matrix]


def harmonic(adj, fixed):
    free = [x for x in adj if x not in fixed]
    laplacian = [
        [len(adj[x]) if y == x else -int(y in adj[x]) for y in free]
        for x in free
    ]
    rhs = [sum(fixed.get(y, 0) for y in adj[x]) for x in free]
    return {**fixed, **dict(zip(free, solve(laplacian, rhs)))}


def energy(edges, potential):
    return sum((potential[x] - potential[y]) ** 2 for x, y in edges)


def distances(adj, start):
    distance = {start: 0}
    queue = [start]
    for v in queue:
        for x in adj[v]:
            if x not in distance:
                distance[x] = 1 + distance[v]
                queue.append(x)
    return distance


def hull(adj, terminals, distance):
    anchor = min(terminals)
    return {
        z for z in adj
        if any(distance[anchor][z] + distance[z][b] == distance[anchor][b]
               for b in terminals)
    }


def resistance(adj, edges, terminals, gate):
    if gate in terminals:
        return Q(0)
    fixed = {v: Q(0) for v in terminals}
    fixed[gate] = Q(1)
    return 1 / energy(edges, harmonic(adj, fixed))


rng = random.Random(20261228)
trials = 256
for _ in range(trials):
    size = rng.randrange(5, 15)
    edges = [(rng.randrange(v), v) for v in range(1, size)]
    adj = {v: set() for v in range(size)}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    distance = {x: distances(adj, x) for x in adj}
    left, right = rng.choice(edges)
    branch = {right}
    queue = [right]
    for x in queue:
        for y in adj[x]:
            if y != left and y not in branch:
                branch.add(y)
                queue.append(y)
    sides = [sorted(adj.keys() - branch), sorted(branch)]
    a, b = [set(rng.sample(side, rng.randrange(1, min(4, len(side)) + 1)))
            for side in sides]
    terminals = a | b
    values = {x: Q(rng.randrange(-7, 8), rng.randrange(1, 5))
              for x in terminals}
    u = harmonic(adj, {x: values[x] for x in a})
    v = harmonic(adj, {x: values[x] for x in b})
    w = harmonic(adj, values)
    hull_a, hull_b = (hull(adj, side, distance) for side in (a, b))
    assert not hull_a & hull_b
    d, p, q = min((distance[p][q], p, q) for p in hull_a for q in hull_b)
    series = resistance(adj, edges, a, p) + d + resistance(adj, edges, b, q)
    separate = energy(edges, u) + energy(edges, v)
    total = energy(edges, w)
    assert total == separate + (u[p] - v[q]) ** 2 / series
    assert (total == separate) == (u[p] == v[q])

    anchor = min(terminals)
    grounded = sorted(terminals - {anchor})
    green = [
        [Q(distance[anchor][x] + distance[anchor][y] - distance[x][y], 2)
         for y in grounded]
        for x in grounded
    ]
    for i, y in enumerate(grounded):
        column = harmonic(adj, {x: Q(int(x == y)) for x in terminals})
        currents = [sum(column[x] - column[z] for z in adj[x]) for x in grounded]
        product = [sum(entry * current for entry, current in zip(row, currents))
                   for row in green]
        assert product == [int(k == i) for k in range(len(grounded))]

for k, exact in [(0, Q(1, 2)), (1, Q(14, 3)), (10, Q(131, 12)), (100, Q(1301, 102))]:
    values = [0, 1] + [3] * k
    center = Q(sum(values), len(values))
    assert sum((Q(value) - center) ** 2 for value in values) == exact

print(f"{trials} exact rational tree cases: two-hull coupling, equality criterion")
print("and grounded Green reconstruction; 4 finite cofinite-star examples verified.")
```

Ausgabe

```text
256 exact rational tree cases: two-hull coupling, equality criterion
and grounded Green reconstruction; 4 finite cofinite-star examples verified.
```
