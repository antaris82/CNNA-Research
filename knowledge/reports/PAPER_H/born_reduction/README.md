# Was von einem Ausgabeeffekt bei Verfeinerung übrig bleibt

**Paper H · Anschlüsse an E, F und D2 · 22. Dezember 2026 · ChatGPT**

Diese Lean-Studien bearbeiten die Rechnungen aus [Born.md, Abschnitte 2 und 3](../single_omega/Born.md). Grundlage ist [c043ce18](https://github.com/antaris82/CNNA-Research/tree/c043ce1893962314089f828df60d07f0fc844180). Vor der Einreichung wurde die Basis auf [8d4ea92d](https://github.com/antaris82/CNNA-Research/tree/8d4ea92d2e482b6d5ac0e7ea3499532e929c5872) nachgeführt. Es handelt sich um Autorenbelege außerhalb des Produktivimports. Sie ändern weder den Katalogstatus von CL-283 bis CL-288 noch eine Reservierung.

**Hauptergebnis.** Fixiere einen Pin, einen Zustand $X$ der benannten Ω-Energievervollständigung, eine zulässige seitliche Sechsarmstelle, eine der beiden Ausleseachsen und den vorhandenen nativen Rotor. Sei $R_L$ die Projektion auf Bank und die ersten $L$ ankommenden Paare. Schreibe $F_{b,\infty,d}$ für den terminalen Ausgabeeffekt. Bei positiver Bankenergie $E$ und $L_b\to\infty$ gilt

$$
\boxed{\quad R_{L_b} F_{b,\infty,d} R_{L_b}X
     \text{ konvergiert stark}
     \ \Longleftrightarrow\
     \frac{L_b}{(b+2)^2}\longrightarrow0 .\quad}
$$

[BornCriterion.classification](BornCriterion.lean) schließt auch eine Folge ein, für die der Quotient keinen Grenzwert besitzt. Der schwache Grenzwert ist in jedem Fall derselbe Vektor $Z_d$. Auf der Bank hat er die halbe **Amplitude** von $X$, auf dem Zulauf die paarweise Projektion auf die gewählte Achse. Auf den übrigen Moden ist er null. Der Faktor $1/2$ der Amplitude ergibt $1/4$ der Bankenergie.

[Effekte und terminale Vollständigkeit](Effekte.md) · [Zeitmarken und Schranken](Zeitmarken.md) · [Prüfung und Wiederholung](checks/README.md)

## 1. Welcher Zustand, welche Bewegung, welcher Schnitt?

- Das [primitive Ω](../../../../GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean) trägt die abzählbaren Richtungen. Die folgenden Resultate setzen einen benannten Zustand endlicher Energie in `OmegaHaarNamedEnergyCompletion p` voraus. Ein fester Träger allein bestimmt diesen Zustand nicht.
- Die Messung liest `SixArm.bank` und `SixArm.inlet` aus demselben $X$. Eine Änderung von $b$ erzeugt keine neue frei präparierte Eingabefolge. Bei beweglicher Stelle $c_b$ bleiben die räumlichen Moden explizit mitindiziert. Der [gemeinsame Tiefenmodul](../terminal_energy/SixArmDecision.lean) kontrolliert alle diese Auslesungen zugleich. Die Tiefenangabe zählt hier Eingangsplätze ab null, einschließlich des ersten Auslasspaars.
- Die verwendete Bewegung ist das [Sechsarmwort](../relational_motion/src/SixArmBridge.lean) mit [CL-288](../../../../PHASE_III/Phase3_0261/CL288JointStep.lean). Für festes $b$, feste Stelle und feste Drehung wird dasselbe autonome Wort iteriert. Die variable Breite $P=b+2$ bestimmt die Kopplung. `JointStep.rotor` ist das Paar `(cl104A b, cl104Beta b)`. [CL-160](../../../../PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean) bestimmt die Abgabeskala. Die Wahl dieses Rotors ist für die achsenweise Halbierung wesentlich. Die Resultate für die Summe der Achsen gelten auch bei anderen angegebenen Einheitsdrehungen.
- [JointReduction.cut](../single_omega/JointReduction.lean) führt zuerst die geometrische Reduktion am Anker $e$ aus und liest dann die Bank und $L$ Eingänge. Überdeckt $e$ die Sechsarmstelle im Sinn von `EnclosingCut.home`, ist das Ergebnis exakt $R_L X$, siehe [covered](BornWindow.lean) und [geometric](BornConclusion.lean). Für eine feste Stelle ist dies bei ausschöpfenden Ankern schließlich erfüllt. Bei beweglichen Stellen ist die Überdeckung für eine exakte Gleichsetzung eigens zu prüfen. [cut_fits](BornApprox.lean) gibt für ausschöpfende Anker und wachsende Tiefe auch ohne diese Gleichsetzung eine für alle Beobachtungszeiten gültige Fehlerkontrolle auf der Eingabeseite.

Die drei Indizes Breite $b$, Tiefe $L$ und Beobachtungsdauer $N$ sind getrennt. Insbesondere zählt $N$ keine Wiederholungen einer Messung. Die Aussagen über wechselnde Wörter sind keine Konstruktion einer gemeinsamen, bei allen Schnitten kompatiblen globalen Bewegung.

## 2. Der endliche und der terminale Projektor

[BornEffect](BornEffect.lean) projiziert die ersten $N$ **neu** gespeicherten Plätze einer Achse und transportiert sie durch das wirkliche inverse Wort zurück. Der alte Speicher und unbeteiligte Moden gehören zum Komplement. Es gilt für die native Paarung

$$
F^2=F,\qquad F^*=F,\qquad \langle X,FX\rangle=\|FX\|^2=S_{b,N,d}(X).
$$

Die Gegenachse ist orthogonal. [BornNest](BornNest.lean) beweist Schachtelung in $N$ bei festem Wort. [BornStrong](BornStrong.lean), [BornTerminal](BornTerminal.lean) und [BornFamily](BornFamily.lean) konstruieren den starken Limes bei festem Wort, beweisen seine Eindeutigkeit und liefern simultan benannte Bilder für die hier verwendeten Breitenfolgen. Die Summe beider terminalen Bilder ist genau die Projektion auf Bank und den gesamten Zulauf. `Graph` bezeichnet diese eindeutig bestimmte Wirkung als Relation. Eine globale Auswahl von Repräsentanten der Quotienten wird nicht benutzt.

Für eine anfangs allein besetzte Bank, $a=1-r_b^N$, $r_b$ der nach einem Schritt auf der ruhigen Bank verbleibende Energieanteil, und das vorzeichenbehaftete zweite Phasenmoment $z$ lautet die zurückgelesene Bankmatrix

$$
C=\frac12\begin{pmatrix}a+\Im z&\Re z\\ \Re z&a-\Im z\end{pmatrix}.
$$

[BornCompression](BornCompression.lean) und [BornAction](BornAction.lean) identifizieren sie durch die quadratische Form und Selbstadjungiertheit, auch für unnormierte Daten. `finite_defect` berechnet die Zulaufenergie des Bildes exakt als $\langle x,(C-C^2)x\rangle$. [BornTail.ledger](BornTail.lean) wendet dieselbe Energiebilanz nach $M$ Schritten auf den tatsächlichen Restzustand an. Damit lässt sich der Zulauf beliebiger Anfangsdaten ohne eine frei gewählte Ersatzpräparation mitrechnen.

Die separate [Kompatibilitätsprüfung](checks/CL283Probe.lean.txt) vergleicht Dots [CL-283-Kandidaten](../../../../candidates/CL-283/061c62829c5048e18eed77df386444e5/REPORT.md) mit denselben Koordinaten. `inverse_word` identifiziert das durch Listenfaltung definierte Rückwärtswort mit `SixArmWordLedger.unpath`. `measured` identifiziert die Effektenergie mit der Summe der Paketenergien im tatsächlich erreichten Zustand. Die Studie importiert keine Kandidatenmodule. Die beiden Vergleichssätze liegen im Prüfverzeichnis.

## 3. Abgabeskala und beide Zeitgrenzen

Schreibe $g_b(n)=1-r_b^n$. Im Code ist `gain` der Energieabflussanteil einer ruhigen Einheitsbank. Für die nichtnegative skalierte Zeit $\tau$ definiert [NativeEuler](NativeEuler.lean) den Wert $e^{-x}$ durch die eindeutig konvergente dyadische Folge $(1-x/2^i)^{2^i}$. Für $0\le x/k\le1$ und positives ganzes $k$ wird auch die Fehlerabschätzung bewiesen

$$
0\le e^{-x}-(1-x/k)^k\le x^2/k .
$$

`scaled_rate` nutzt die **vorhandene** Beziehung $P^2(1-r_b)\to16$. `scaled_exists` und `scaled_positive` ergeben für $n_b/P^2\to\tau$ den Grenzwert $g_b(n_b)\to 1-e^{-16\tau}$, bei $\tau>0$ strikt zwischen null und eins. [EulerLaw](EulerLaw.lean) beweist das Additionsgesetz und den Nullfall. Diese Zeit ist dimensionslos.

Seien $E_b=\|x_b\|^2\to E$ und $B_{b,d}=\sum_j\|Q_dw_{b,j}\|^2\to B_d$. Bei festem Ort sind dies konstante Folgen. Bei beweglicher Stelle sind beide Grenzaussagen explizite Voraussetzungen. Die Summe $B_{b,d}$ konstruiert [EarlyInlet.mass](EarlyInlet.lean) bereits aus dem Namen von $X$. Für $N_b\to\infty$ und $g_b(N_b)\to a$ gilt für jede mitwachsende Eingabetiefe und jede ausschöpfende Ankerfolge

$$
S_{b,N_b,d}\bigl(\mathrm{cut}_{e_b,L_b}X\bigr)\ \longrightarrow\ B_d+\frac{a E}{2}.
$$

[BornReadout.reduced](BornReadout.lean) teilt bei $\min(b,N_b)$. Im ersten Stück bleibt der ursprüngliche Zulauf übrig. [AtomTests](AtomTests.lean) behandelt auch rechtsstetige Testfunktionen bei Zeit null. Im Reststück verschwindet die direkte tiefe Zufuhr nach [BornLimit](BornLimit.lean), die Bank folgt der schon bewiesenen Abflussdynamik. Die Konvergenz gilt unabhängig davon, ob $L_b$ größer oder kleiner als $N_b$ ist.

- [two_times](BornClock.lean) setzt bei genau denselben Schnitten einmal $N_b=b$ und einmal $N_b=b+P^3$ ein. Die Ergebnisse sind $B_d$ und $B_d+E/2$. Für $E>0$ gibt es daher keinen pfadunabhängigen gemeinsamen Grenzwert über alle wachsenden Zeiten.
- Bei festem Ort liefert `contrast` für beide Achsen die Grenzdifferenz $B_+-B_-$. Die Bank hebt sich in der Differenz weg. Positive terminale Trennung ist unter diesen Voraussetzungen keine universelle Folge einer positiven Bankenergie. Der Satz über den Grenzkontrast entscheidet nicht jeden Gleichstand bei endlicher Breite.
- [EulerCut](EulerCut.lean) liest die echte Grenze $j/P^2<\tau$ mit $\lceil P^2\tau\rceil$ Schritten für rationale $\tau>0$ aus. Bei $\tau=0$ ist das Fenster leer. Die Grenzmasse bei null kommt aus wachsenden, subquadratischen Fenstern. [cumulative und bin](BornCriterion.lean) geben für $0<\sigma\le\tau$ die Massen $B_d+E(1-e^{-16\tau})/2$ auf $[0,\tau)$ und $E(e^{-16\sigma}-e^{-16\tau})/2$ auf $[\sigma,\tau)$. [finish](BornWindow.lean) liefert zusätzlich die terminale Gesamtmasse.

[BornTest](BornTest.lean) betrachtet den tatsächlichen Pulszug nach dem Eingangsschnitt. Die Horizontfolge muss jedes feste positive rationale Zeitfenster schließlich ganz erfassen. `expanding` liefert ein Beispiel. `stair_limit` beweist die Konvergenz für endliche signierte Linearkombinationen der Indikatoren $[0,\tau)$. `test_limit` erweitert dies auf Funktionen mit einer expliziten Treppenapproximation. Bei jeder gewünschten dyadischen Genauigkeit muss eine Treppe sowohl die Funktion auf sämtlichen nichtnegativen rationalen Stützzeiten gleichmäßig als auch den behaupteten Integralwert durch die berechneten Treppensummen approximieren. Diese Voraussetzung betrifft ausschließlich die Grenzverteilung und den Test. `value_unique` beweist Eindeutigkeit. Die Existenz einer solchen Approximation für jede beschränkte stetige Funktion wird nicht behauptet. Insbesondere können kompakt getragene Treppen die konstante Funktion eins auf der unbeschränkten Achse nicht gleichmäßig approximieren. Die Gesamtmasse folgt separat aus der terminalen Bilanz.

In üblicher reeller Maßsprache entsprechen diese Werte $B_d\delta_0+8E e^{-16t}\,dt$. Die Identifikation über Integration der Dichte ist eine analytische Lesart. Die Lean-Aussagen verwenden die nativen Eulerwerte, Zeitfenster und Energiegewichte. Es gibt keine postulierte Zufallsvariable.

### 3.1 Der orientierte Nachbarvergleich und der scharfe Preis

Der folgende Vergleich verwendet die bereits definierte Drehung [AdjacentBeat.comparison](../terminal_energy/AdjacentBeat.lean), also den Rotor bei $b+1$ multipliziert mit dem inversen Rotor bei $b$. Der Vergleich und der native Rotor in den übrigen Abschnitten haben verschiedene Grenzmomente. Das kommt bereits bei leerem Zulauf zum Tragen.

[NeighborSplit.split](NeighborSplit.lean) trennt den Anfangszulauf vom Bankbeitrag für beliebige Einheitsdrehungen bei fester Bank und existierenden Grenzwerten der beiden Beiträge. Das Restfenster nach den ersten $b$ Schritten darf beliebig lang sein. Die Abschätzung [late_delta](NeighborSplit.lean) erlaubt auch wechselnde Banken. [NeighborPrice.reference](NeighborPrice.lean) benutzt den vorhandenen Nachbarsatz für die ruhige Bank $(1,0)$. Für diese Bank, $N_b=b+n_b$ und `LongWindow n` erhält [NeighborBalance](NeighborBalance.lean) bei fester Stelle und festem $X$

$
S_+\longrightarrow B_++\tfrac{7}{10},\qquad
S_-\longrightarrow B_-+\tfrac{3}{10},\qquad
\Delta_\infty=B_+-B_-+\tfrac25 .
$

Die Differenzformel gilt bei jeder ausschöpfenden Ankerfolge und jeder wachsenden Zulauftiefe. Sie gilt auch direkt für die Energiedifferenz der beiden terminalen Bilder des ungekürzten $X$. `images` konstruiert dafür beide Folgen, `terminal_gap` und `terminal_iff` schließen den Übergang. Der Ausgleich $\Delta_\infty=0$ ist damit äquivalent zu $B_-=B_++2/5$. Folglich gelten

$
B_++B_-=\tfrac25+2B_+\ \ge\ \tfrac25,\qquad W(X)\ge\tfrac75 .
$

Unter der Ausgleichsbedingung ist Gleichheit beim **Zulauf** genau dann erreicht, wenn die Pluskomponente an jedem Eingangsplatz null ist. Unbeteiligte Moden können die Gesamtenergie trotzdem erhöhen. [NeighborWitness.state](NeighborWitness.lean) erreicht beide Schranken gleichzeitig mit einem einzigen festen Zustand. Er hat die angegebene Einheitsbank, am ersten Zulaufplatz das Paar $(\sqrt{1/5},-\sqrt{1/5})$, alle späteren Zuläufe und den Anfangsspeicher null. [attained](NeighborBalance.lean) fixiert den Zeugen vor der Wahl der Reduktions- und Zeitfolgen.

Das schließt die [frühere analytische Preisfrage](../selection_bounds/Preparation.md) für die direkten benannten Eingänge in diesem Vergleich. Der Grenzgleichstand sagt weder exakte Gleichheit jedes endlichen Registers noch die Dunkelheit einer Achse aus. Der Ausschluss des frei variierten geometrischen Profils mit Budget $1/8$ beruht separat auf [FixedOmega.geometric_collapse](../single_omega/FixedOmega.lean).

**Wechselnde Stelle.** Auch ohne Konvergenz von $B_{b,+}$ und $B_{b,-}$ gilt für den **reduzierten** Kontrast bei $N_b=b+n_b$ und derselben an allen Stellen abgelesenen Bank $(1,0)$

$
\Delta_b+(B_{b,-}-B_{b,+})\longrightarrow 2/5.
$

[Die Sätze moving bis moving_deficit](NeighborBalance.lean) zeigen damit $\Delta_b\to0\iff B_{b,-}-B_{b,+}\to2/5$ und für jedes $k$ schließlich $2/5\le\Delta_b+B_{b,+}+B_{b,-}+2^{-k}$. Aus einem Grenzbudget von $1/8$ folgte folglich $\liminf\Delta_b\ge 11/40$. Die letzte Zahl ergibt sich durch Subtraktion der beiden rationalen Werte. Diese Folgerung verlangt keine geometrische Form des Zulaufs. Die Wahl der Referenzdrehung bleibt wesentlich.

### 3.2 Derselbe Pulsindex an zwei Breiten

[SameTime](SameTime.lean) verschärft den Vergleich der beiden Zeitfolgen. Setze $m_b=b+(b+2)^3$. Schreibe $s_{i,d}(n)$ für die reduzierte Ausgabe der Breite mit Index $i$ nach $n$ Pulsen, mit dem zu $i$ gehörenden Schnitt. Nun bleibt $n=m_b$ **innerhalb des Vergleichs fest**.

$
s_{b,d}(m_b)-s_{m_b,d}(m_b)\longrightarrow E/2,\qquad
\sum_d\big(s_{b,d}(m_b)-s_{m_b,d}(m_b)\big)\longrightarrow E.
$

Der erste Term sieht ein langes Fenster. Der zweite Term ist eine Teilfolge des kurzen Fensters und enthält denselben Grenzbeitrag aus dem Zulauf. Die Aussage gilt für festes $X$, ausschöpfende Anker und wachsende Tiefen. Bei wechselnder Stelle setzt sie wie oben die Grenzwerte der Bankenergie und der betreffenden Zulaufenergien voraus. Eine Schachtelung der gewählten Schnitte wird nicht benötigt.

[Kosten einer gemeinsamen Kurve](SameTime.lean) ergeben sich schon aus diesen Werten. Wenn für jedes genügend große $i$ und alle $n$ die Abweichung von einer einzigen Kurve $v(n)$ höchstens $\delta_i$ beträgt und $\delta_i\to d$, dann ist $2d\ge E/2$ für eine Achse beziehungsweise $2d\ge E$ für die Summe. Die Kurve darf beliebig sein. Der Satz verallgemeinert die Untergrenze für die [ruhige Einheitsbank](../single_omega/OneHistory.lean). Bei $E>0$ scheitert die gleichmäßig genaue Identifikation mit derselben Ausgabekurve auf derselben Pulsuhr. Das betrifft weder einen bloß punktweisen Vergleich bei festem $n$ noch ein Modell mit skalierten Uhren oder breitenabhängigen Beobachtungsgrößen einer gemeinsamen Bahn.

### 3.3 Gegenprobe mit demselben Eingangspaar

Die [ergänzende Prüfung](reference/README.md) hält auch die Stelle und die Pulszahl fest und wechselt nur die Drehung nach der Mischung. Bei Einheitsbank unterscheiden sich die beiden Grenzkontraste stets um $2/5$. Die kleinste gemeinsame Schranke für ihre Beträge ist $1/5$. Ein einziges festes Paar mit dieser Energie erreicht sie. In beiden Wörtern bleibt dann ab hinreichender Breite eine Mehrheit dauerhaft geschützt, die Richtungen sind entgegengesetzt.

## 4. Woher das Viertel kommt

Die Energien der rückwärts transportierten Vektoren dürfen nicht mit erneut eingespeister Energie verwechselt werden. Bei $M_b=\min(b,N_b)$ ergibt [BornClock.finite_tail](BornClock.lean) für das Intervall $[M_b,N_b)$ einer Achse

$$
\lim \|\Pi_{[M_b,N_b)} F_{b,N_b,d}X\|^2=E\,\frac a2\left(1-\frac a2\right).
$$

`projected_tail` beweist dieselbe Gleichung auf der Eingabeseite nach `JointReduction.cut`. Das Ergebnis bezieht sich auf den zurücktransportierten Vektor **vor** einer zweiten Beschneidung. [BornBoth](BornBoth.lean) liefert für die Summe beider Richtungen $Ea(1-a)$. Beim langen Fenster $a=1$ ergibt das je $E/4$ und zusammen null. Dies ist kein Energieverlust im ursprünglichen Wort. Für die beiden terminalen Bilder bei $r_b^{M_b}\to r$ und $M_b\to\infty$ beweist `terminal`

| Größe | Wert |
| --- | --- |
| Paarung der vollständigen Bilder | exakt null bei jedem $b$ |
| Grenzenergie jedes Restes nach Entfernung der Bank und der ersten $M_b$ Paare | $q=rE/4$ |
| Grenzwert der Paarung der beiden Reste | $-q$ |
| Grenzenergie ihrer Summe | null |

Die räumliche Projektion erhält die Orthogonalität der Ausgabebilder im Allgemeinen nicht. Im Fall $r=1$ gilt für jedes feste $V$ die Untergrenze $\liminf\|F_{b,\infty,d}X-V\|^2\ge E/4$, siehe [terminal](BornConclusion.lean). [BornRefinement.separation](BornRefinement.lean) geht darüber hinaus. Ab einer gemeinsamen Breite hat jede Breite $i$ eine spätere Schwelle, ab der weder das Bild bei $i$ vom späteren Projektor noch das spätere Bild vom Projektor bei $i$ festgehalten wird. Das widerlegt bei $E>0$ die Erklärung als geschachtelte scharfe Ereignisräume dieser Achse. Es widerspricht keiner Schachtelung der ursprünglichen geometrischen Schnitte.

## 5. Zweiter Schnitt und starkes Konvergenzkriterium

Die explizite Synthese von $Z_d$ steht in [TargetInlet](TargetInlet.lean). Sie hat minimale Energie $B_d+E/4$ für ihre Bank- und Zulaufkoordinaten. [BornDistance.cut_error](BornDistance.lean) zeigt bei fester Stelle und $g_b(L_b)\to g$

$$
\lim_b \|R_{L_b} F_{b,\infty,d} R_{L_b}X-Z_d\|^2=gE/4 .
$$

Für $L_b/P^2\to\ell<\infty$ ist $g=1-e^{-16\ell}$. Bei `LongWindow` gilt $g=1$. [BornWindow.interval](BornWindow.lean) lokalisiert denselben Betrag im Intervall $[\min(b,L_b),L_b)$. Bei positiver Grenzenergie dort ist nach [BornEscape](BornEscape.lean) jede stark konvergente Teilfolge ausgeschlossen. Bei Bankenergie null beweist [BornCriterion.zero_bank](BornCriterion.lean) die starke Konvergenz gegen $Z_d$ sowohl vor als auch nach dem zweiten Schnitt für jede wachsende Tiefe. Dafür braucht auch der Abflussanteil keinen Grenzwert.

[BornWeak.weak_cut](BornWeak.lean) benötigt keine Konvergenz des Abflussanteils. Für jeden festen Testvektor konvergiert die Paarung gegen die Paarung mit $Z_d$. Der Beweis verwendet die Selbstadjungiertheit von $R_L$, die vollständige Synthese der zum Test gehörenden Eingänge und die starke Näherung am Hilfsschnitt $L=b$.

Für die umgekehrte Richtung des starken Kriteriums vergleicht [BornThreshold](BornThreshold.lean) eine hypothetische stark konvergente Folge mit jedem Schnitt $\lceil 2^{-k}P^2\rceil$. Sein tiefes Intervall enthält bei $E>0$ einen strikt positiven Grenzanteil. Jeder feste Grenzvektor hat dort verschwindende Energie. Die Folge muss folglich für jedes $k$ schließlich unter diesem Schnitt liegen. [necessary](BornCriterion.lean) gilt sogar entlang jeder gegen unendlich laufenden Umindizierung und bei beweglichen Stellen mit $E_b\to E>0$. Die hinreichende Richtung für einen festen Zielvektor verlangt den festen Rahmen. Damit ist das Kriterium ohne die Annahme eines vorhandenen Skalenlimits geschlossen.

## 6. Was hiermit entschieden ist

Die Projektoren, die Grenzgewichte, die Normdefekte und die [Zählschranken](Zeitmarken.md) sind Aussagen über das konkret formalisierte System. Eine einzige Markierung kann auf der ruhigen Einheitsbank die gesamte Zeitverteilung asymptotisch nur bis zum gleichmäßigen Fehler $1/2$ nachbilden. Das betrifft eine kumulierte Kurve innerhalb eines Versuchs. Eine Verteilung von Trefferzeiten über viele Wiederholungen ist damit vereinbar.

Die Rechnung identifiziert keine der Achsen als tatsächlich eingetretenes Einzelereignis. Sie setzt auch keine Zählerphase, Mindestenergie pro Treffer oder Gleichverteilung ein, um ein solches Ereignis zu erzeugen. Insbesondere ist $F X$ der getestete Projektionsvektor. Eine physikalische Zustandsänderung $X\mapsto F X$ wäre eine eigene Behauptung. Für MI1 und MI2 bleiben die Brücke zu einem lokal beständigen Eintrag und die Herleitung des gemeinsamen Zählprozesses aus der Bewegung zu zeigen. Die [bereits vorhandenen Detektor-, Gedächtnis- und Gegenbeispiele](../single_omega/Born.md) begrenzen diese Aussagen weiterhin.
