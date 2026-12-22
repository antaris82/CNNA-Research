# Paper E · Ein konkreter Messaufbau auf Ω

## 1. Aussage und Definitionsbereich

Wir konstruieren aus dem benannten Energieraum zwei feste Register, eine einzige Entwicklung und eine zweidimensionale Familie endlicher Quellenbelegungen. Das Ergebnis ist ein Satz über die vollständigen lokalen Registerkoordinaten. Die zentrale Unterscheidung ist die zwischen dem vorzeichenbehafteten Verlauf, seinem punktweisen Quadrat, der Energie einer regionalen Projektion und einem durch eine weitere Dynamik erzeugten Ereignis.

Sei $p:\mathrm{OmegaNode}(0)$ der Bezugsort, $g$ ein zulässiger lateraler Ort und $f:\mathrm{TreeN}$ der Partnerindex. Für die gemeinsame Anordnung gelten

$$
g.\mathrm{arity}=0,\qquad \mathrm{PathLE}(g.\mathrm{arity},f).
$$

Die erste Bedingung bedeutet **zwei** Kinder, denn $q(b)=b+2$. Der Partner darf gleichrangig sein. Die zweite Bedingung wird im Code explizit mitgeführt. Die Indizes $k,n,r$ bezeichnen Kontakt, vollständige Runde und Alter eines Speicherplatzes. Sie liegen in `TreeN`. Alle Zahlen in endlichen Indexlisten sind in dieser Bedeutung zu lesen. Für die Reduktion der Portgleichungen allein genügt die zweite Bedingung. Die vollständige Liste pro Satz steht im [Prüfplan](REVIEW.md).

**Hauptsatz.** Für die unten definierte Quelle $X(a,b)$ mit $a,b\in F=\mathrm{TreeR}\,\mathrm{QStar}$ und den Rundenoperator $U$ seien $R_i(n,r)$ die in §5 festgelegten Koordinaten und $E_i(N)=E(P_i U^{4+N}X)$ die Projektionsenergien **nach** vier Runden und weiteren $N$ Runden. Für $G=2(c^2+c^6)$ gilt bei jedem $N$

$$
\begin{aligned}
E_A(N)&=Ga^2,& E_B(N)&=Gb^2,\\
E_A(N)+E_B(N)&=E(X),&
E_i(N)&=2\sum_{r=0}^{N+1}R_i(4+N,r)^2 .
\end{aligned}
$$

Die ersten drei Energieidentitäten sind bereits in Phase3_0187 durch `ff_drp_source_calibrated_register_energy` und `ff_drp_source_effect_complete` produktiv bewiesen. Neu ist die vierte Identität mit der tatsächlich ausgelesenen endlichen Summe (`finite_ledger`), zusammen mit ihrer Stützstellenaussage und den folgenden Verlaufssätzen. Die Bindung an die konkrete Quellenrekursion und die Skalierung ist in den Modulen dieses Prüfstands ausgeführt.

Für $G\ne0$ folgen die Äquivalenzen

$$
\begin{aligned}
(\forall n,r\ \ R_A(n,r)=R_B(n,r)) &\iff b=-a,\\
(\forall n,r\ \ R_A(n,r)^2=R_B(n,r)^2)&\iff a^2=b^2\iff E_A(N)=E_B(N).
\end{aligned}
$$

Die zweite Zeile ist eine besondere Eigenschaft dieser Kalibrierung. Sie erlaubt aus einer Endablesung die Gleichheit sämtlicher lokalen Quadrate zu folgern. Beide Aussagen betreffen festgelegte Koordinaten. Sie behaupten keine Vertauschungssymmetrie des vollständigen Anfangszustands. Der Übergang zur Ablesung und sein Geltungsbereich stehen in §8.

## 2. Träger, Anker und Moden

Die [Grundlagen von Paper E](../../PAPER_E_ENERGY_WEIGHTED_CHANNELS.md) fixieren den Träger. Hier verwenden wir konkret

$$
H_p=\mathrm{OmegaHaarNamedEnergyCompletion}(p),\qquad
B(x,y)=\tfrac12\big(E(x+y)-E(x)-E(y)\big).
$$

$H_p$ ist der Quotient der benannten Energie-Cauchydaten nach `OmegaHaarNamedEnergySetoid`. Gleiche Grenzpotentiale identifizieren äquivalente Daten. Für einen Anker $\alpha=(v,b)$ ist $P_\alpha$ die Reminimierung, also Sektorbildung mit anschließender Einbettung in die globale Vereinigung und Rückkehr in die Vervollständigung. Wir verwenden Linearität, Selbstadjungiertheit und Idempotenz sowie $B(x,x)=E(x)$ und Definitheit. Die Grunddefinitionen G546, G549–551 sind im [Quellenindex](QUELLEN.md) verlinkt. Die Konstruktion braucht keine Tensorfaktorisierung und keine Wahl einer globalen komplexen Struktur.

Ein `FFLateralSite` spezifiziert $z:\mathrm{TreeZ}$, Höhe $h\ne0$, Adresse $\sigma$, Arity-Index $\ell$ und zwei verschiedene zulässige Kinder $o_g,i_g$. Sein Knoten ist $v=\mathrm{OmegaNode.side}(z,h,\sigma)$ mit dem zugehörigen Nichtnullbeweis. Für ein Kind $d$ und eine Tiefe $j$ sei $M(v,\ell,d,j)$ der folgende Block.

1. Wähle das erste Kind $d_0$ als Kopf. Bilde den Wortschwanz mit `appL (p3jdSpineWord ℓ j) [d]`. Das Wort vor dem Anhängen besteht aus $j$ Kopien von $d_0$. Die Reihenfolge ist die native Wortkonvention.
2. Der Kopf trägt bei $q=q(\ell)$ auf den Kindern die balancierte Tabelle $(q\delta_{d_0,t}-1)/(q-1)$. `r249Amplitude` setzt sie auf den vorgesehenen Indexbereich fort.
3. Werte `r249Eval` am Knoten $v$ mit diesem Wort und Kopf aus und rebasiere den erhaltenen Block nach $p$. Das ist die Komposition `ffBufferMode`, `p3jbBlock`, `omegaHaarCompletion_rebase`.

Schreibe $X_j=M(v,\ell,o_g,j)$ und $Y_j=M(v,\ell,i_g,j)$ für Auslauf und Zulauf. Die Quelle $X(a,b)$ erhält zur Unterscheidung immer zwei Argumente. Der Auslaufanker ist $\alpha=\mathrm{r249Deep}(v,\ell,\ell,[o_g])$. Der Fremdanker $\delta=\mathrm{r249Deep}(\alpha.\mathrm{root},\ell,f,[d_0])$ liegt am nächsten ausgewählten Kind mit Partnerindex $f$. `r249Deep` nimmt den durch das Wort ausgewählten Knoten und den angegebenen Zielindex.

## 3. Der vollständige Entwicklungsschritt

### 3.1 Bilateraler Transport und lokale Antwort

Für orthonormale Moden $u,v$ vertauscht $x\mapsto x-B(u-v,x)(u-v)$ die Moden. Für jeden Arm definiert `ffBufferCycle` den endlichen Zyklus rekursiv durch $C_0=I$, $C_{L+1}=\mathrm{swap}(M_0,M_{L+1})C_L$. Das Fenster `ffBufferStep` ist

$$
\mathrm{swap}(X_0,Y_L)C_L^{\rm out}(C_L^{\rm in})^* .
$$

Der auf den benannten Cauchydaten konstruierte starke Grenzwert wird über die Äquivalenzrelation gehoben. Er heißt $L_g=\mathrm{ffLateralLimit}(p,g,\mathrm{false})$. Auf den verwendeten Moden gelten $Y_{j+1}\mapsto Y_j$, $Y_0\mapsto X_0$ und $X_j\mapsto X_{j+1}$. Die Definition durch die Fenster bestimmt auch die Wirkung außerhalb dieser aufgezählten Vektoren.

Mit $S_\alpha=2P_\alpha-I$ und entsprechend $S_\delta$ ist der gemischte Schritt $M_g=L_g S_\alpha S_\delta$. Das Produkt wirkt von rechts nach links. Für $P=q(\ell)$ und $Q=q(f)$ liefert die Fremdprojizierung auf dem Mundvektor $X_0$

$$
P_\alpha X_0=X_0,\qquad P_\alpha P_\delta X_0=\lambda X_0,\qquad
\lambda=\frac{(P-1)(Q-P)}{P^2(Q-1)} .
$$

Hier wird der rationale Wert von `r248CEnergy` in $F$ eingebettet. Mit $Z=P_\delta X_0-\lambda X_0$ folgt $P_\alpha Z=0$, $E(Z)=\mu=(1-\lambda)\lambda$. Die Abgabe bestimmt sich durch $c=2\lambda-1$. Damit sind Kopplung und Speichergewicht an die Geometrie gebunden.

### 3.2 Register und Schreiboperation

Am selben lateralen Ort definiert `ffDRPRegisterSite` zwei Arme mit Index $4$ und folglich sechs Kindern. Die geordneten Paare (Auslauf, Zulauf) sind $(2,3)$ für $A=\mathrm{false}$ und $(4,5)$ für $B=\mathrm{true}$. Die Kinder 0 und 1 sind keine Registerarme. Mit $V^i_j$ als Auslaufmoden dieser Orte, den zugehörigen Projektionen $P_i=\mathrm{reminimize}(\mathrm{ffComplexCut}(g_i))$ und den bilateralen Schritten $L_i$ setze

$$
K_{i,j}=V^i_j+V^i_{j+1},\qquad J_A=X_1+X_2,\qquad J_B=X_1-X_2 .
$$

Die Pakete haben Normquadrat zwei. Auf demselben Arm sind **benachbarte** Paketanfänge im Allgemeinen nicht orthogonal. Der Altersabstand zwei ist wesentlich. Für orthogonale Vektoren $u,v$ von Normquadrat zwei ist der Tausch

$$
T_{u,v}x=x-\tfrac12 B(u-v,x)(u-v).
$$

Schreiber, Vorschub und ganze Runde sind exakt

$$
W=T_{J_B,K_{B,0}}T_{J_A,K_{A,0}},\qquad
D=L_B L_A M_g,\qquad U=D D W .
$$

Insbesondere schreibt $W$ den **bereits** im Auslauf vorliegenden Inhalt. Die beiden folgenden Kontakte erzeugen die nächste Bankbelegung. Der vollständige Operator ist additiv und skalarprodukterhaltend. Homogenität folgt auch direkt aus Definitheit durch Ausmultiplizieren von $E(U(ax)-aU(x))=0$. Der regionale Transport allein liefert keine Aussage über Surjektivität. Das weitere Argument benötigt nur die Vorwärtsentwicklung.

## 4. Quelle und Portgleichungen

Für endliche Listen $\xi,\beta$ benutze die native Zustandskarte

$$
C(u,t;\xi;\beta)=uX_0+tZ+\sum_{j<|\xi|}\xi_jY_j+\sum_{j<|\beta|}\beta_jX_{j+1}.
$$

Die Bank ist in umgekehrter Zeitfolge geordnet. Ein gemischter Schritt auf $C(u,t;v::\xi;\beta)$ gibt $C(v,t';\xi;e::\beta)$ mit

$$
e=cu+2\mu t,\qquad t'=-2u+ct,\qquad
e^2+\mu(t')^2=u^2+\mu t^2 .
$$

Die Vektorgleichung stammt aus `ff_drp_autonomous_round`, die lokale Bilanz aus `local_balance`. Für $m=\sqrt\mu\,t$, $s=2\sqrt\mu$ gilt $c^2+s^2=1$ und $(e,m')=(cu+sm,-su+cm)$. Die Vorwärtsrechnung benötigt keine Division. Bei $\mu=0$ kollabiert die transversale Koordinate. Eine invertierbare Normalisierung verlangt $\mu>0$. Für $t_0=0$ liefert die Elimination $L_0=0$, $L_{k+1}=u_k+cL_k$, $t_k=-2L_k$, $e_k=cu_k-s^2L_k$. Diese Rekursion definiert die gesamte gewichtete Vergangenheit.

Setze $p_+=c(a+b)$ und $p_-=c(a-b)$. Die Konstruktion wählt $e_1=c^2p_-$, $e_2=-p_+$, $e_3=-p_-$ und $t_4=0$. Von $k=3$ bis $1$ berechnet sie mit den inversen Portgleichungen

$$
u_k=ce_k-2\mu t_{k+1},\qquad t_k=2e_k+ct_{k+1}.
$$

Der Mund ist $u_0=cp_+$. Dies ergibt die Liste

$$
(u_0,u_1,u_2,u_3)=(cp_+,4\mu p_++cp_-,-cp_++4\mu p_-,-cp_-).
$$

Die tatsächliche Quelle ist $X(a,b)=C(0,0;[0,u_0,u_1,u_2,u_3,0];[])$. Die erste Null stellt die Ausrichtung am Beginn der ersten Runde her, die letzte leert den Mund nach dem letzten Kontakt. Beide regionalen Projektionen sind anfangs null. Die Konstruktion präpariert die ganze Liste einmalig. Die Abgabe ist $ (c^2p_+,c^2p_-,-p_+,-p_-) $ mit $t_4=0$. Das Vorzeichen des Differenzkanals wird in §5 festgelegt. Die Pulswahl ist eine inverse Kalibrierung mit vorgegebenem Ziel. Sie begründet keinen Mechanismus zur spontanen Erzeugung dieser Quelle.

## 5. Von den Kontakten zur Registergeschichte

Definiere $K(\alpha,\beta;j)=\alpha K_{A,j}+\beta K_{B,j}$ und $\mathcal B[\xi]=\sum_j \xi_j X_{j+1}$. Die Bank nach zwei Kontakten lautet $[e_1,e_0]$, also

$$
e_1X_1+e_0X_2=\tfrac12(e_1+e_0)J_A+\tfrac12(e_1-e_0)J_B .
$$

Für das zweite Paar gilt dieselbe Reihenfolge. Das ergibt die Faktoren $1/2$ bei Paketnormquadrat zwei. In einer orthonormalen Paketbasis wären die Koeffizienten um $\sqrt{2}$ größer. Die Differenz ist **später minus früher**. Für $j=0,1$ schreibe

$$
v_j=\tfrac12(e_{2j+1}+e_{2j},e_{2j+1}-e_{2j}),\qquad
v_0=c^3(a,-b),\qquad v_1=-c(a,-b).
$$

Die vollständigen Zustände sind mit $t_2=-2u_1-2cu_0$ und $K(v;j)=K(v_A,v_B;j)$

| Runde | Zustand nach der Runde |
| --- | --- |
| 0 | $X(a,b)$ |
| 1 | $C(u_0,0;[u_1,u_2,u_3,0];[])$ |
| 2 | $C(u_2,t_2;[u_3,0];[e_1,e_0])$ |
| 3 | $\mathcal B[e_3,e_2]+K(v_0;2)$ |
| $4+N$ | $K(v_1;2+2N)+K(v_0;4+2N)$ |

`stages` liefert die drei Zwischenzustände, `finished` die letzte Zeile als `ffDRPStoredTrain` und `paired_writes` die beiden Paargleichungen mit den tatsächlichen `ffDRPEmit`-Werten. Der Zustand nach Runde vier enthält damit nur die beiden Pakete. Die Indizes der Vektoren geben die Position ihrer ersten Mode an.

Die regionalen Koeffizienten und die vor dem nächsten Schreiben vorliegenden Daten sind

$$
R_i(n,r)=\tfrac12 B(K_{i,2+2r},U^n X),\qquad
w_i(n)=\tfrac12 B(J_i,U^n X).
$$

`ff_drp_record_coords_regional` erlaubt im ersten Ausdruck $P_i U^nX$. Die exakte Fortschreibung der Koordinaten lautet

$$
R_i(0,r)=0,\qquad
R_i(n+1,0)=w_i(n),\qquad
R_i(n+1,r+1)=R_i(n,r).
$$

`all_writes` ergibt $w(0)=w(1)=(0,0)$, $w(2)=v_0$, $w(3)=v_1$ und $w(4+N)=(0,0)$. Damit liegt die erste mögliche Belegung in Runde drei. Der Satz über das Ausbleiben späterer Daten verwendet `MemoryTrain.source_dark` auf dem vollständigen gespeicherten Zustand. Eine von außen erzwungene Abschaltung ist unnötig.

## 6. Projektionsenergie, Stützstellen und Normierung

`ledger_support` lokalisiert die beiden einzigen möglichen Beiträge für alle $N$ und jeden Kanal. Im Zeitpunkt $4+N$ stehen $v_{1,i}$ am Alter $N$ und $v_{0,i}$ am Alter $N+1$. Für jedes andere Alter liefert die Ablesung null. Ein Amplitudenparameter darf verschwinden. Daher bedeutet die Aussage höchstens zwei belegte Plätze pro Kanal.

Mit $T(r,0)=0$ und $T(r,k+1)=T(r,k)+r(k)^2$ summiert `tally` die ersten $k$ Koordinaten. `tally_shift` beweist die Invarianz unter Voranstellen einer Null und gleichzeitiger Verlängerung des Horizonts. `tally_packet` reduziert die Summe auf die beiden Koeffizienten. `finite_ledger` identifiziert das Ergebnis mit dem bereits über die regionale Projektion bewiesenen Wert. Es gibt keine Annahme der Vollständigkeit des Messrasters auf ganz $H_p$. Die Auswertung gilt auf dieser Bahn.

$$
\begin{aligned}
E_A(N)&=2\big((-ca)^2+(c^3a)^2\big)=Ga^2,\\
E_B(N)&=2\big((cb)^2+(-c^3b)^2\big)=Gb^2,\\
G&=2(c^2+c^6).
\end{aligned}
$$

`ff_drp_source_effect_complete` liefert die Summe. `ff_drp_source_span` und `ff_drp_source_basis_orthogonal` liefern $X(a,b)=aX(1,0)+bX(0,1)$ und Orthogonalität der Achsen. Von zwei nichtverschwindenden Achsen sprechen wir für den strikt positiven Gewinn des konkreten Beispiels. Die Behauptungen über den Spann gelten auch bei Entartung.

Die Koordinatenänderung der QM-Darstellung lautet

$$
d=\sqrt{1+c^4},\qquad x=dp_+,\qquad y=dp_- .
$$

`normer_sq` und `normer_ne` belegen $d^2=1+c^4>0$ und $d\ne0$. `pulse_scaled` und `emissions` stellen den Puls und die Abgabe nach Multiplikation mit $d$ dar. `register_formula` und `total` liefern die divisionsfreien Formeln

$$
2E_A=(x+y)^2,\quad 2E_B=(x-y)^2,\quad E(X)=x^2+y^2.
$$

Hier werden keine freie Realisierbarkeit beliebiger $x,y$ und kein Quotient aus möglicherweise verschwindenden Größen benötigt. Eine konstruktive Division hat eine eigene Apartheitsvoraussetzung. Für die Gleichheitskürzung in `energy_iff` genügt das native Kürzungslemma bei $G\ne0$. Das liefert noch keinen allgemeinen Inversenalgorithmus. Die andere Einspeisung in CL-109 ist kein Glied dieser Beweiskette.

## 7. Vollständige Verläufe und konkrete Instanz

Für $b=-a$ sind beide Schreibpaare in beiden Kanälen gleich. Für $b=a$ sind sie entgegengesetzt. Die Verschiebung und die leeren Anfangsregister erhalten diese Beziehungen. Bei $G\ne0$ folgt $-c\ne0$. Aus Gleichheit der orientierten Verläufe genügt bereits die Auswertung bei $(n,r)=(4,0)$ mit $(-c)a=-((-c)b)$, um $b=-a$ zu erhalten. Analog liefert die Gleichheit der dortigen Quadrate durch Kürzen von $(-c)^2$ die Gleichung $a^2=b^2$. Für die Umkehrung werden die beiden Schreibpaare quadriert und die Verschiebung induktiv benutzt. Diese Argumentation benötigt keine Entscheidung zwischen $a=b$ und $a=-b$.

Setzt man im Fremdanker $f=0$ am binären Ort, ist $\lambda=0$ und $c=-1$. Die Einbettung des internen Speichers entartet, aber $G=4$. Dieser Fall illustriert, warum Nichtentartung der Portkoordinate und Nichtverschwinden des Registergewinns unterschiedliche Bedingungen sind. Der algebraische Test $c=0$ in `controls.py.txt` prüft die Notwendigkeit der Gewinnbedingung in der erweiterten Formel. Er ist kein nachgewiesener binärer Standort mit dieser Kopplung.

**Fest eingesetztes Beispiel.** `apparatus` verwendet $z=0$, Höhe eins, leere Adresse, $\ell=0$, Auslaufkind 0, Zulaufkind 1. `basePoint` ist der Knoten dieser Stelle. Setze $f=1$, also $P=2$, $Q=3$. Die nativen rationalen Ausdrücke `halfPower`, `qc` und `qGain` ergeben

$$
\lambda=2^{-3},\quad c=-3/4,\quad \mu=7/64,\quad s^2=7/16,\quad
G=2\big((3/4)^2+(3/4)^6\big)=3033/2048.
$$

Die Lean-Sätze `site_angle`, `site_c`, `site_bounds`, `site_gain` belegen die Identitäten mit den nativen Ausdrücken und die strikten Schranken. Bruchdarstellung und Zahlenzeilen sind exakte rationale Auswertungen. Für $a=1,b=-1$ gilt

$$
u=(0,9/8,-21/32,-9/8),\quad e=(0,-27/32,0,3/2),\quad
v_0=(-27/64,-27/64),\quad v_1=(3/4,3/4).
$$

Damit sind beide Verläufe identisch und beide Endenergien gleich $3033/2048$. Die gesamte eingesetzte Energie ist $3033/1024$. Für $a=b=1$ erhält man dieselben Endenergien mit entgegengesetzten Vorzeichen der beiden Kanalverläufe. Bei einem Wechsel des Vorzeichens der Basis eines Arms muss eine vorzeichenempfindliche Ablesung entsprechend transformiert werden.

## 8. Was ein Detektor aus diesen Daten entscheiden kann

Sei $H_i$ die Funktion $(n,r)\mapsto R_i(n,r)$. Ein Ereignis in einem fest gewählten Beobachtungsfenster sei das Prädikat $\mathcal D(H_i)$. `FFDRPExactlyOne` bedeutet $(A\land\neg B)\lor(B\land\neg A)$. Gleichheit der beiden Eingaben impliziert, dass für dieselbe Regel dieses Prädikat nicht für genau eine Seite erfüllt sein kann. `common_rule_iff` zeigt bei $G\ne0$ sogar

$$
\big(\forall \mathcal D\ \ \neg\mathrm{ExactlyOne}(\mathcal D(H_A),\mathcal D(H_B))\big)
\iff b=-a .
$$

Die Rückrichtung im Sinn eines unterscheidenden Tests für verschiedene Daten ist logisch zu lesen. Der Beweis benutzt koordinatenweise Gleichheitstests mit einer Referenz und die native Stabilität der Gleichheit. Er liefert keine allgemeine ausführbare oder endliche Entscheidung über reelle Verläufe. Für die konkrete Instanz liefert `one_run` gleichzeitig die Datengleichheit, den positiven gemeinsamen Wert und den Ausschluss jeder gemeinsamen Regel.

Für interne Zustände in einem beliebigen Typ $Z_{\rm dev}$ seien $z_i(0)=z_0$ und $z_i(n+1)=F_n(z_i(n),H_i(n,\cdot))$. `device` und `no_local_split` erlauben auch nichtlineare, zeitabhängige Verarbeitung mit Gedächtnis. Ein gemeinsames Prädikat auf der Zustandsbahn schließt die Auswahl genau einer Seite bei gleichen Eingaben aus. `no_intensity_split` ergibt denselben Schluss für beliebige gemeinsame Prädikate der quadrierten Daten, sobald $a^2=b^2$. Das umfasst Detektoren mit gleicher Initialisierung, die nur solche Daten verarbeiten.

`unequal_seed` ist die Gegenkontrolle. Eine vorher gewählte Seite wird scharfgeschaltet. Das Prädikat verlangt das gesetzte Bit und einen von null verschiedenen Koeffizienten bei $(4,0)$. Sind $a\ne0$, $b=-a$ und $G\ne0$, spricht genau die gewählte Seite an. Die Auswahl ist damit als zusätzlicher Eingang des Beispiels lokalisiert.

Das Registergesetz ist bei dieser Ablesung rückwirkungsfrei. Gleiche Anfangsregister garantieren keine gleichen mikroskopischen Gerätevariablen. Das Ergebnis entscheidet weder über andere Kopplungen noch über stochastische Reduktionen. Ein selbsttätiger Emitter, eine physikalische Uhr, das Verhältnis von $E$ zu messbarer Energie, ein lokaler Verstärkungsvorgang mit Ereigniskriterium und die gemeinsame Statistik einer tatsächlichen Paarquelle mit Trigger und zwei Ausgängen sind gesonderte Aufgaben. Ein normiertes Gewicht allein identifiziert keine Häufigkeit. Für Paper F bleiben Ereignisidentität, Zählung und Zeitzuordnung getrennt.
