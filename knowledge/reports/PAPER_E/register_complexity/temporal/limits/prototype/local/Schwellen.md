# Wann sind zwei Schwellen eindeutig bestimmt?

## Aussage

[LocalApparatus.lean](LocalApparatus.lean) beweist in `register_rigidity` die Aussage für die **tatsächlich gespeicherten regionalen Gewichte**. Fixiert sind der binäre Apparat, ein Anker $p$ und die kalibrierte Familie $q=r(1,-1)$ mit $r^2>0$. Jeder Arm darf in jedem Block nach einer eigenen Anzahl geschützter Runden abgelesen werden. Die Daten sind die mit $1/(2G)$ normierten Registerenergien. Die blockweise Zuführung, der gemeinsame Blockindex und die Kenntnis der Normierung gehören zum Versuchsprotokoll.

Sei $W_i(n)$ die Summe der ersten $n$ Werte dieses Arms. Gegeben seien zwei feste, voneinander unabhängige positive Zahlen $X,Y$ und Folgen nichtnegativer ganzer Stände $A,B$, die an **allen** Blockrändern die folgenden halboffenen Zellen erfüllen.

$$
A(n)X\le W_A(n)<(A(n)+1)X,\qquad
B(n)Y\le W_B(n)<(B(n)+1)Y .
$$

Hier ist die maximale Ausgabe bereits Teil der Hypothese. Bei zu kleiner Schwelle darf der Zuwachs größer als eins sein. Mit $S=A+B$ gilt

$$
\left(\exists N\;\forall n\ge N\quad S(n+1)=S(n)+1\right)
\quad\Longleftrightarrow\quad X=Y=r^2.
$$

Beide Zahlen auf der rechten Seite werden im Lean-Satz durch unabhängige Dreierfenster der jeweiligen Register ausgedrückt. Die Startindizes der Fenster dürfen verschieden sein. `accumulated` und `acc_scale` reduzieren auf [Rigidity.lean](Rigidity.lean), `threshold_rigidity`, für $r=1$. Die Aussage quantifiziert über Zählerfolgen, welche die Zellen erfüllen. Sie setzt keine allgemeine Berechenbarkeit der Abrundung einer konstruktiven reellen Zahl voraus. Die kanonische Folge der Idealbahn ist mit den vorhandenen Operationen in $\mathbb Q(\sqrt7)$ konstruiert.

## 1. Was eine Dauerbedingung über die mittleren Raten sagt

In diesem Beweis sind $X,Y$ auf die Einheitsskala normiert. Setze $a=1/X,\ b=1/Y$. Auf der Idealbahn gilt exakt

$$
W_A(n)=n/2+D_n,\quad W_B(n)=n/2-D_n,\qquad
D_n=F_A(q_n)-F_A(q_0).
$$

Die Darstellung stammt aus `endpoints`. [Drift.lean](Drift.lean) benutzt die gleichmäßige Schranke für $D_n$. Die Differenzen $an/2-A(n)$ und $bn/2-B(n)$ sind betragsmäßig durch $1+a$ bzw. $1+b$ beschränkt. Aus dem konstanten Zuwachs ab $N$ folgt $S(N+j)=S(N)+j$. Ein auf allen natürlichen $j$ beidseitig beschränkter affiner Ausdruck hat Steigung null. `rate_sum` ergibt daher

$$
a+b=2 .
$$

Damit ist lediglich ein Freiheitsgrad beseitigt. Die verbleibende Schwierigkeit ist, beispielsweise $X=9/10,\ Y=9/8$ auch nach beliebig langem Vorlauf auszuschließen.

## 2. Gemeinsame Wiederkehr und ein Vorzeichenwechsel

Wir schreiben $z_n$ für den vorhandenen zweikomponentigen Rotationszustand. Die Multiplikation der Koordinatenpaare ist `r173RotationMul`. Für die folgende Rechnung wird keine zusätzliche komplexe Struktur des Gesamtapparats eingeführt.

[ActualReturns.lean](ActualReturns.lean) liefert `actual_returns` für **jedes** $a>0$. Zu beliebig großer Untergrenze und beliebig kleinem $e>0$ kann im Widerspruchsbeweis ein gemeinsames Paar $p,m$ benutzt werden. Dabei ist $p$ hier ein Wiederkehrindex, unabhängig vom gleich benannten Ortsparameter des Apparats. Die verwendeten Eigenschaften sind

$$
\begin{aligned}
0&\le h=pa/2-m\le e,\\
D_{j+p}&\le D_j+e\quad(\text{alle }j),\\
D_{1+p}&\ge-e,\qquad D_{p-2}\le D_3+e\quad (p\ge2),\\
&\neg\left(\forall j\quad D_{k+1+jp}\le0\right)\quad(\text{alle }k).
\end{aligned}
$$

Die Existenz des gemeinsamen Paars steht **unter doppelter Negation**. Die Widerlegung einer strikten Ungleichheit und die entscheidbare Gleichheit natürlicher Stände reichen für den weiteren Beweis. Es wird kein ausführbarer Suchalgorithmus für einen maximalen Ausfallzeitpunkt behauptet. Die gerichtete Wiederkehr wird in [Rekonstruktion.md](Rekonstruktion.md) erläutert.

Der letzte Punkt ist wesentlich. [Stereo.lean](Stereo.lean) arbeitet mit der Bahn $(x,y)=z_{2n-1}$. Aus der Projektion $\sqrt7D_n=-3/4-x$ würde bei dauerhaft nichtpositivem $D_n$ folgen, dass $w=1+x\ge1/4$ bleibt. Für den Fortschritt um $p$ sei $(A',B')=z_{2p}$ und $Y'=B'y$. Bei $1-\operatorname{Re} z_p\le1/128$ gelten $1-A'\le1/32$ und $(B')^2\le1/16$. Ein echter positiver Rückkehrindex erzeugt keine exakte Identität. Aus der Rotationsformel folgt für aufeinanderfolgende Werte

$$
w_jY'_{j+1}-w_{j+1}Y'_j
=(1-A')\big((1+A')w_j-Y'_j\big)\ge(1-A')/8.
$$

Also müsste die beschränkte Größe $Y'_j/w_j$ stets um mindestens $(1-A')/32>0$ wachsen. Der Lean-Beweis führt den Vergleich durch Kreuzmultiplikation aus. `escape` widerspricht so einer dauerhaft nichtpositiven Bahn. Weder ein Gleichverteilungssatz noch eine Fallunterscheidung nach rationalen Abhängigkeiten ist erforderlich.

## 3. Fixierung der Gesamtsumme

Setze $\rho_n=na/2$ und $L_c(n)=\rho_n+cD_n$. Es gilt $L_a(n)=aW_A(n)$ und $L_b(n)=n-bW_B(n)$. Am Index $n=1+p$ ist $D_n$ betragsmäßig klein, weil $D_1=0$. Für $e$ hinreichend klein liegen beide $L_c(n)$ bei $c=a,b$ strikt zwischen $m$ und $m+1$, denn $0<a/2<1$. Damit ist $A(n)=m$ und $B(n)=n-m-1$. Die Zuwachsbedingung überträgt diese Gleichheit zurück und vorwärts auf den ganzen betrachteten Abschnitt. [Anchor.lean](Anchor.lean) und [Forward.lean](Forward.lean) liefern

$$
S(n)=n-1,\qquad A(n)\le L_c(n)\le A(n)+1\quad (n\ge N,\ c=a,b).
$$

Das additive Glied $-1$ wird hergeleitet. Die Stille des ersten Blocks wird im Hinweg nicht vorausgesetzt.

## 4. Welche Überschreitung unmöglich wäre

Falls $a$ strikt von eins abweicht, ist eine der Zahlen $a,b$ strikt kleiner als eins. Nenne diese Zahl $c$. Für $n\ge N,\ n>0$ und eine natürliche Zahl $m$ mit $r=\rho_n-m>0$ zeigt [Barrier.lean](Barrier.lean), `noncross`,

$$
r+D_n\ge0 .
$$

Angenommen $r+D_n<0$. Die beiden Linien liegen in derselben abgeschlossenen Einheitszelle. Ihr Mittel liegt strikt unter $m$. Also ist $A(n)<m$ und auch $r+cD_n\le0$. Bei $r\ge r_0>0$ folgt die strikte Reserve

$$
r+D_n=(r+cD_n)+(1-c)D_n\le -(1-c)r_0 .
$$

Wähle die gemeinsame Wiederkehr mit $2e<(1-c)r_0$. Bei Fortschritt um $p$ und Erhöhung des Vergleichsstands um die zugehörige ganze Zahl nimmt $r$ um $h\in[0,e]$ zu. Die Summe $r+D_n$ wächst höchstens um $2e$. Damit bleibt sie strikt negativ und die Reserve wird bei jedem Schritt erneut verfügbar. Folglich bliebe $D$ entlang dieser ganzen Teilbahn negativ. Das widerspricht `escape`.

## 5. Zwei konkrete Zustände beenden den Beweis

[SeedBounds.lean](SeedBounds.lean) rechnet auf der tatsächlichen Bahn aus

$$
D_2=-3\sqrt7/16,\qquad D_3=-15\sqrt7/64,\qquad D_2+D_3=-27\sqrt7/64<-1 .
$$

Für $a<1$ wähle $\ell=0$, für $a>1$ wähle $\ell=1$. Dann ist $\ell<a<\ell+1$. Bei einer hinreichend späten und engen Wiederkehr $p,m$ setze $n_+=p+2,\ n_-=p-2$. Die Vergleichsstände $m+\ell$ und $m-(\ell+1)$ sind nichtnegativ. `budget` in [PairTest.lean](PairTest.lean) prüft explizit den zweiten Fall. Die beiden positiven Differenzen sind

$$
r_+=h+a-\ell,\qquad r_-=h+\ell+1-a .
$$

Nun liefert `noncross` zweimal

$$
0\le r_++D_{n_+}+r_-+D_{n_-}\le1+D_2+D_3+4e<0 .
$$

Das ist der Widerspruch. Somit gelten $a=b=1$. Die Rückrichtung folgt aus `unit_pick` und `total_after_zero` in [Threshold.lean](Threshold.lean). Ab Blockindex 1 ist der Zuwachs genau eins. Der Beweis bestimmt die Schwellen unter einem Leistungsmerkmal der registrierten Folge. Er benutzt dieses Merkmal nicht zur Erklärung seines eigenen Auftretens.
