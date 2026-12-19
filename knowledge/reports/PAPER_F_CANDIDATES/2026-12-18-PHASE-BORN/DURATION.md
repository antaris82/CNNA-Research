# Paper E/F · Was die relative Phase am gemeinsamen Speicher verändert

[Fortsetzung zu CL-155 bis CL-158](moving/README.md) mit zeitabhängigem Komplementraum, minimaler Auslöschungsenergie, transportierter Kopplung und dauerhafter Gegenprobe.

[Closed return and the retention budget (CL-159–162)](loop/README.md): actual inverse transport, lifetime of cancellation, native fourth-power scaling and general Pythagorean obstruction.

[Fortsetzung zu CL-150 bis CL-154](feedback/README.md) mit der Prüfung einer zustandsabhängigen Wahl der nächsten Kopplung.

**Forschungsstand vom 18. Dezember 2026.** Die Entwürfe CL-143 bis CL-149 sind offene Vorschläge. [CL-127 bis CL-136](BRIDGE.md) und [CL-137 bis CL-142](ACCESS.md) liefern die Vorgeschichte. Die neue Rechnung beantwortet drei verschiedene Fragen.

* Wie lange bleibt der Kontakt wirksam? Der fest wiederholte lineare Kontakt bleibt für einen geeigneten neuen Eingang empfänglich, auch nach vollständiger Entleerung.
* Wie lange liefert eine Präparation frische Ausgangsenergie? Das hängt vom relativen Vorzeichen, von der zweiten Quadratur und von den Amplituden ab. Exakte Auslöschung und eine unendliche Folge immer kleinerer Beiträge sind möglich.
* Verhindert ein bereits geschützter Eintrag einen zweiten? Die gewählte Dynamik hat Gegenbeispiele. Sie verschiebt Energie zwischen konkurrierenden Ausgängen. Dauerhafte Exklusivität folgt daraus nicht.

## CL-143 und CL-144 · Welche Grundmoden tragen Energie?

[ArmVacuumDraft](ArmVacuumDraft.lean) und [TransportVacuumDraft](TransportVacuumDraft.lean) stammen von Dot. Auf einem aktiven O6-Fenster beträgt die Anzeige einer normierten Mode

$$
h_M(j)=r+2rj-2rj^2/M,\qquad 0\le j\le M.
$$

Beide Ränder minimieren die Anzeige. Bei festem $j$ bleibt im Grenzwert $r(2j+1)$. Für $r>0$ erzwingt verschwindender Energieüberschuss in einer endlichen Koeffizientenliste verschwindende angeregte Masse. Eine Anregung mit beliebig kleiner Masse kostet entsprechend wenig. Die Lücke pro Einheit der Masse liefert daher keine Mindestenergie für einen Klick. Der tatsächliche Transport verschiebt die Grundrichtung.

[NativeO6AgeReadDraft](NativeO6AgeReadDraft.lean), [NativeO6OutletAgeDraft](NativeO6OutletAgeDraft.lean), [NativeO6PortReadDraft](NativeO6PortReadDraft.lean) und [NativeO6SeamResponseDraft](NativeO6SeamResponseDraft.lean) verbinden die Anzeige mit dem Alter und frischer Ausgangsenergie. Die [Herleitung mit Fenstergrenzen](O6.md) beschreibt alle vier Rechnungen. Wir bezeichnen die beiden gespiegelten Grundrichtungen eines Arms mit $v_0$ (Ausgang) und $w_0$ (Eingang). Sie haben beide Haar-Norm eins und bei der gespiegelten Anzeige dieselbe niedrigste aktive Energie. Eine Besetzung ist bereits eine Präparation. Das Wort „Grundmode“ bezeichnet hier weder einen leeren Detektor noch ein invariantes globales Vakuum.

## CL-145 und CL-146 · Was eine feste Region von einer Schwebung sieht

Für das Geschwisterwort $U$ von CL-107, eine Kontrastmode $v$, die Basisprojektion $P_0$ und die markierten Projektionen $P_i$ sei $x=(I-P_0)\sum_iP_iv$, $\lambda=1/P^2$ und $b^2=\lambda(1-\lambda)$ mit positiver Wurzel. Die festen Ablesungen von Dot lauten

$$
R_0(z)=b\langle v,P_0z\rangle,\qquad
R_1(z)=\sum_i\langle v,P_i z\rangle-\lambda\langle v,P_0z\rangle .
$$

[FixedPhaseReadDraft](FixedPhaseReadDraft.lean) zeigt, dass dies die Paarungen mit $bv$ und $x$ sind. Die Rückführung der Testvektoren durch das tatsächliche Wort beweist die Rotation beider Zahlen für **jedes** $z$. Gleiche Gegenwartswerte ergeben unter diesem Wort gleiche künftige Werte (`ff_fixed_phase_actual_no_forcing`). Auf dem zugehörigen Zweimodenraum ist der Kalibrierfaktor $b^2\langle v,v\rangle$. [FixedPhaseWitnessDraft](FixedPhaseWitnessDraft.lean) sichert die Nichtentartung für eine geeignete echte Teilliste. Der Basisschnitt allein sieht $x$ zunächst gar nicht und nach einem Schritt sehr wohl. Zwei markierte Geschwister liefern drei beteiligte Schnitte. Ihre Realisierung in einer einzelnen geometrisch beschränkten Region und die störungsfreie instrumentelle Messung sind offen.

Die Kollektiv- und Kontrastmode desselben Wortes haben $c_+=1-2(P-2)/P^3$ und $c_-=1-2/P^2$. Für die beiden vorzeichenbehafteten Basisablesungen $A_n,B_n$ folgt in [NativePhaseDurationDraft](NativePhaseDurationDraft.lean)

$$
A_{n+2}+A_n=(c_++c_-)A_{n+1}+\frac4{P^3}B_{n+1},
$$

ebenso mit vertauschten Rollen. Zwei aufeinanderfolgende Nullen von $A$ lassen also exakt $4B_{n+1}/P^3$ zurückkehren. Vier Nullen erzwingen ab der ersten gemeinsame Dunkelheit beider Ablesungen. [NativePhaseSharpDraft](NativePhaseSharpDraft.lean) konstruiert für $P>2$ eine Bahn mit genau drei Nullen vor der Rückkehr. In deren Mitte ist sogar die gesamte Basisprojektion null. Die [Rekursion](PHASE_DURATION.md) und der [Schärfenachweis](PHASE_SHARP.md) betreffen exakte Nullen gerichteter Tests. Für eine positive Nachweisgrenze ergibt sich keine solche Zeitgrenze.

## CL-147 · Ein einzelner Kontakt und die Prüfung auf Abschaltung

Sei $F$ der unveränderte CL-104-Schritt mit Speicher $u$, $0<a<1$, $\beta^2>0$ und $a^2+\beta^2=1$. Für $xw_0+yv_0$ sind die frischen Amplituden der ersten beiden Schritte $ay$ und $ax-\beta^2y$. Die erste Bankamplitude ist $-\beta y$. Nach dem zweiten Schritt fehlen weitere Eingänge. Daher liefert [NativeSeamDurationDraft](NativeSeamDurationDraft.lean) für $n\ge0$

$$
d_{n+2}=-a^n\beta(x+ay),\qquad f_{n+3}=\beta d_{n+2}.
$$

Wegen der strikten Positivität jeder endlichen Potenz verschwindet ein späterer Puls genau dann, wenn $x+ay=0$. Dies ist zugleich das Kriterium für den geschützten Ausgangssektor (`out_sector_iff`). Die Präparationen $x=\pm a,y=1$ haben gleiche Anfangsenergie und gleiche erste Bankamplitude. Für das Minuszeichen treten die Pulse $(a,-1)$ aus und danach kommt nichts mehr. Für das Pluszeichen kommt in jedem weiteren Schritt etwas. Bei $x=1,y=\pm1$ endet keine der beiden Folgen. Die Abstimmung der Beträge spielt also eine eigene Rolle.

[NativePhaseIncrementDraft](NativePhaseIncrementDraft.lean) prüft die stärkere Behauptung, dass der frühere Vorgang die Kopplung selbst abgeschaltet habe. Für jede feste additive Fortsetzung $T$ gilt $T(z+h)-T(z)=T(h)$. Beim CL-104-Kontakt ändert ein zusätzliches $v_0$ die nächste Speicherprojektion für jeden Hintergrund $z$ um $-\beta u\ne0$ (`cl104_live_probe`). Die quadratische Energieänderung enthält hingegen den Interferenzterm $\pm2\langle Tz,Th\rangle$. Die [Kontrolle mit beiden Vorzeichen](INCREMENT.md) umfasst auch eine feste Verkettung von Geschwisterwort und Ausgang. Sie vergleicht Fortsetzungen ohne Neunormierung. Sie schließt andere, zustandsabhängige Kopplungen nicht aus.

## CL-148 · Zwei Kontakte an demselben Speicher

[NativeO6ConcurrentDraft](NativeO6ConcurrentDraft.lean) realisiert zwei disjunkte Paare von Ein- und Ausgangsarmen mit einem gemeinsamen fünften Speicherarm auf derselben Haar-Vervollständigung. Jede Runde ist $G=F_BF_A$. Beide Teilschritte sind vorhandene CL-104-Operatoren. **Die Reihenfolge und der gemeinsame Kontaktparameter sind Modellentscheidungen.** Die strukturelle Arität der fünf Arme ist unabhängig vom Parameter der Kontaktrotation. Die Schritte innerhalb der Runde sind geordnet. Kein Schritt fragt eine Phase, eine Schwelle oder einen früheren Eintrag ab.

Für $z_y=v_{A,0}+y v_{B,0}$ sind Bank und Eingangsleitern leer. Nach der ersten Runde gelten

$$
(f_{A,1},f_{B,1})=(a,ay-\beta^2),\qquad d_1=-\beta(a+y).
$$

Für $n\ge0$ ist das folgende Paar $\beta(a^2)^n d_1(1,a)$ in Runde $n+2$. Der Beweis von `no_one_sided_tail` gilt sogar bei beliebigen weiteren Zustandsanteilen, solange beide Eingangsleitern anfangs leere Ablesungen haben. Ein späteres Paar verschwindet gemeinsam oder hat zwei von null verschiedene Komponenten. Schon gespeicherte Anteile altern orthogonal weiter (`retained_orbit`).

Die [vollständige Konstruktion](CONCURRENT.md) gibt einen besonders scharfen Gegenversuch. Für $y=\beta^2/a$ zeigt die erste Runde ausschließlich A, danach liefern beide Arme in **jeder** endlichen Runde neue Beiträge. Für $y=-a$ verstummen nach den ersten Beiträgen $(a,-1)$ beide. Damit sind einseitige momentane Dunkelheit, gemeinsame Entleerung und die Unterdrückung eines künftigen zweiten Eintrags experimentell verschiedene Kriterien.

## CL-149 · Dauer und Energieverteilung aus derselben Rechnung

[NativeTwoPortBudgetDraft](NativeTwoPortBudgetDraft.lean) summiert die Quadrate der **frischen** Amplituden bis einschließlich Runde $n+1$ als $E_A,E_B$. Jeder Beitrag geht nur einmal ein. Das Pythagorasgesetz für einen Kontakt lautet

$$
(\beta d+ax)^2+(ad-\beta x)^2=d^2+x^2.
$$

Zweimaliges Anwenden und Teleskopieren ergeben `budget`. Schreiben wir $S_j=d_j^2$ und $D_n=\sum_{j=1}^nS_j$, so liefert [NativeTwoPortTimeDraft](NativeTwoPortTimeDraft.lean) zusätzlich

$$
\begin{aligned}
S_{n+1}&=\beta^2 a^{4n}(a+y)^2,\\
(1+a^2)D_n&=(1-a^{4n})(a+y)^2,\\
E_A(n+1)&=a^2+\beta^2D_n,\\
E_B(n+1)&=1+y^2-S_{n+1}-E_A(n+1).
\end{aligned}
$$

Damit steigt A bei erhöhtem $D_n$. B trägt zusätzlich den Abzug für die noch gespeicherte Energie. Der strikte Vergleich `tradeoff` gilt für jede Runde $n+1\ge2$ bei identischen Anfangsenergien der beiden Präparationen.

$$
E_A(+a)>E_A(-a),\qquad E_B(+a)<E_B(-a).
$$

Die folgenden Zahlen beziehen sich auf den Kontaktparameter $P=4$ mit $a=329/512$. Alle drei Energien sind nach zwei Runden durch $1+a^2$ geteilt. Die letzte Spalte bezieht sich auf den ganzen Verlauf. Die Zahlen sind gerundete Werte der [rationalen Gegenrechnung](phase_replay/duration_controls.py).

| $y$ | A | B | Speicher | Mittlere Austrittsrunde |
|---|---:|---:|---:|---:|
| $-a$ | 0,29224 | 0,70776 | 0 | 1 |
| $+a$ | 0,69515 | 0,18784 | 0,11701 | 1,82734 |

Das ist eine relative Verringerung der kumulierten Energie bei B. Sie kommt aus Interferenz am Speicher. Die Annahme einer symmetrischen Sperre durch den zuerst geschriebenen Eintrag wäre stärker. Vertauscht man die Kontakte, wird die erste Bankamplitude zu $-\beta(ay+1)$. Die frühere Auslöschung bei $y=-a$ geht verloren. Diese Vertauschung ist eine algebraische Kontrolle mit rationalen Tests, kein Beweis einer dynamischen Wahl der Reihenfolge.

### Zeitbegriff und Grenzwert

Die erste Runde wird vollständig gezählt. Danach zählt in jeder weiteren Runde nur noch die vor ihr verfügbare Energie. Für $E_0=1+y^2$ und frische Gesamtenergie $e_j=S_{j-1}-S_j$ mit $S_0=E_0$ ergibt Umordnen einer endlichen Summe

$$
\sum_{j=1}^{N}j e_j+N S_N=E_0+D_{N-1}.
$$

Damit ist $1+D_\infty/E_0$ die energiegewichtete mittlere Austrittsrunde, da $N S_N$ bei festem $0<a<1$ geometrisch verschwindet. Die native Konvergenz von $(1+a^2)D_n$ ist `time_limit`. Die algebraische Normierung und die Interpretation als erstes Moment sind Folgerungen in dieser Prosa. Die obere Schranke folgt unmittelbar aus `time_cap`.

$$
\bar t=1+\frac{(a+y)^2}{(1+a^2)(1+y^2)},\qquad
(a+y)^2+(1-ay)^2=(1+a^2)(1+y^2).
$$

Die Grenzen $1$ und $2$ werden bei $y=-a$ bzw. $ay=1$ erreicht. Die Schranke gilt für die hier festgelegte Zweimodenpräparation. Eine unendliche Folge kleiner Abgaben ist mit endlicher mittlerer Austrittsrunde vereinbar. Die Formel enthält weder eine Trefferzählung noch eine Zuordnung von Runden zu Sekunden.

### Von zwei Vorzeichen zur vollständigen relativen Phase

Sei $u=(C,S)$ eine native Einheitsrotation. Wir halten A fest und präparieren auf B die beiden gespiegelten Grundrichtungen. Die Zuordnung

$$
z(C,S)=v_{A,0}+y v_{B,0}+t w_{B,0},\qquad (y,t)=a(C,S)
$$

ist eine **gewählte Präparation**. Die beiden B-Richtungen transportieren zu verschiedenen Zeitpunkten. Die Eingangskomponente gelangt tatsächlich eine Runde später an den Kontakt (`delayed`). Sie ist kein zusätzlicher Zufallsparameter. Der gemeinsame Anfangsnormwert bleibt $1+a^2$.

`from_actual_word` verwendet `calibrated_orbit` aus [NativeSiblingWordDraft](NativeSiblingWordDraft.lean) für zwei verschiedene markierte Geschwister bei $P>2$ und zwei Einheitsphasen. Der kalibrierte Kreuzterm nach $2m$ tatsächlichen Wortschritten liefert $u$. Er entspricht der anfänglichen Relativphase multipliziert mit der $m$-ten Potenz des nativen [Schwebungsfaktors](NativeSiblingBeatDraft.lean). Dessen langsame $P^2$-Skalierung betrifft die Vorbereitung. Die Kontaktzahl $n$ ist ein eigener Index. Es gibt keine postulierte Gleichsetzung dieser beiden Zeiten.

Für beliebige reelle $y,t$ definiere $R=a^2(a+y)+t$. Die Bankamplituden sind $d_1=-\beta(a+y)$ und $d_2=-\beta R$. Danach sind alle Eingangsplätze leer. Für die Kreispräparation folgt der exakte Satz `circle`. In jeder Runde $j\ge3$ gilt

$$
f_{A,j}=0\quad\Longleftrightarrow\quad
a^2(1+C)+S=0\quad\Longleftrightarrow\quad f_{B,j}=0 .
$$

Für $C=-1,S=0$ endet die frische Abgabe schon nach Runde eins. Für die restliche Kreisparametrisierung $C=(1-h^2)/(1+h^2)$, $S=2h/(1+h^2)$ ist $S=h(1+C)$. Daher ergibt `slope` das zweite Auslöschungskriterium $h=-a^2$. Bei diesem Wert ist der Speicher nach Runde eins noch belegt. Ein Beitrag in Runde zwei folgt aus $\beta d_1\ne0$. Beide Arme verstummen danach. Jedes andere $h$ lässt beide Arme in jeder Runde ab der dritten beitragen. Das beschreibt die Phasenmenge. Ob eine bestimmte initialisierte diskrete Bahn die jeweiligen Werte bei einem endlichen $m$ erreicht, verlangt eine eigene arithmetische Prüfung.

Nach Runde eins ist neben $d_1^2$ noch $t^2$ aktiv. Ab Runde zwei genügt die Bank. Mit $D_n^\ast=d_1^2+t^2+\sum_{j=2}^{n+1}d_j^2$ zeigen `rest_eq` und `rest_limit` die endliche Reduktion und den nativen Grenzwert

$$
(1+a^2)D_n^\ast\longrightarrow
(1+a^2)\left[\beta^2(a+y)^2+t^2\right]+R^2.
$$

Für die Kreispräparation erhält man die mittlere Austrittsrunde durch $1+D_\infty^\ast/(1+a^2)$. Die beiden Phasen mit gleicher erster Koordinate und entgegengesetztem $S$ haben identische Energie und identische erste Abgabe. Ihre spätere Dauer kann sich unterscheiden. Für $t=0$ erhält man die vorherige Zeitformel zurück.

### Was offen bleibt

Die Kopplung liefert eine auswertbare Kette von der tatsächlichen CL-107-Phase bis zur CL-104-Antwort. Die Präparation bildet einen kalibrierten Kreuzterm auf zwei reale Grundrichtungen ab. Dieser Kreuzterm ist im Allgemeinen bilinear in den zwei Moden. Eine autonome Umsetzung der Abbildung durch ein einzelnes gegebenes lineares Wort auf einem additiv zusammengesetzten Zustand ist damit nicht bewiesen. Einen eigenständigen Nachweis braucht auch die Wahl des Ablesetakts $m$. Die Beobachtung einer längeren Verweildauer allein belegt keine Rückwirkung eines geschützten Eintrags. Die Rechnung liefert keine Born-Verteilung exklusiver Einzelereignisse.

## Reproduktion und Status

Die [Quellhashes und Imports](phase_replay/status.json) gehören zu Lean 4.35.0. Der gezielte Lauf auf Basis `9a30ee47e3fc96bd42a57d17998ec3588457abd1` umfasst alle 15 Entwürfe dieses Abschnitts mit 199 Theoremdeklarationen einschließlich privater Hilfssätze sowie fünf ältere Hilfsentwürfe. Der native Quellabschluss umfasst 1.137 Module. Es wurden vorhandene native Buildprodukte wiederverwendet. Für die drei abweichenden Quellpfade im älteren Cache wurden CL95ActualSiblingList, CL107Window und CL107Actual aus der Zielbasis neu kompiliert und die verwendeten Objektdateien byteweise bestätigt. Es gab keinen vollständigen Projektneubau.

Alle 20 Entwürfe wurden neu elaboriert und mit `leanchecker` geprüft. Die [Axiomprüfung](phase_replay/axioms.json) erfasst 1.034 Deklarationen der 15 Entwürfe, mit den fünf Abhängigkeiten 1.538 einschließlich generierter und privater Konstanten. Alle Mengen liegen in `{propext, Quot.sound}`. Nur der getrennte Prüftreiber lädt die Lean-Metaprogrammierung. Kein neuer Entwurf importiert sie oder Mathlib. Die vier Dateien von Dot sind unverändert. Die Kontrollrechnungen prüfen unter anderem 256 rationale Kreispräparationen bei 32 Kontaktparametern und 1.863 Rekursionsbeispiele. Das sind zusätzliche Rechenkontrollen.

Vom Repository-Stamm aus genügt bei bereits gebauten nativen Abhängigkeiten der zweite Befehl nach dem Setzen von `f`. Der erste Build kann bei Bedarf die registrierten Voraussetzungen erzeugen.

```bash
f=knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN
lake build +Phase3_0204.FoilO6EnergyTransportBoundary +Phase3_0204.FoilO6BilateralEnergyObstruction +Phase3_0205.FoilO6EnergyPhaseBlindness +TreeAnalysis.ApproxClosure +Phase3_0212.CL104Outlet +Phase3_0212.CL107Actual +Phase3_0212.C99Carrier +Phase3_0212.PhaseInstrument +Phase3_0212.CL106Covariance +Phase3_0212.C109Clock +Phase3_0212.C109Feeder +Phase3_0212.C109Trace +Phase3_0203.FoilSiblingChartEnergy +Phase3_0202.FoilMultiChannelSpectrum +Rootless_Global.G632HaarPositiveRationalSquareRoot +Rootless_Global.G673HaarIntrinsicComplexForm +Rootless_Global.G0j34StrongGradientEnergyConvergence +Foundation.RealListSums
lake env python3 -B "$f/phase_replay/replay.py" "$(mktemp -d)/run"
```

Der neue Katalogvorschlag übernimmt die 16 Zeilen von CL-127 bis CL-142 aus PR #64 und ergänzt sieben Beweispflichten. Er setzt auf dem aktuellen Katalogvorgänger auf. Die älteren Deltas dürfen damit nicht kumuliert werden. Die Entwürfe sind für Übernahme und unabhängige Prüfung abgelegt. Reservierung, Versiegelung, Annahme, Integration und Freigabe für Paper E/F stehen gesondert aus.
