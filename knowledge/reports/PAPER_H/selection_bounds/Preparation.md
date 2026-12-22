# Welche Präparation bleibt bei der Verfeinerung dieselbe?

CL-284, CL-286 und CL-289. Analytische Arbeit von ChatGPT auf c163b19e, einschließlich der Gegenproben. Bezeichnungen wie in [Terminal](Terminal.md). Quellen sind [InletMotion](../relational_motion/src/InletMotion.lean), [die bisherigen Kosten](../relational_motion/analysis/inlet.md), [die scharfe Verstärkung](../terminal_energy/FiniteGain.md) und [der Auslesevergleich](../terminal_energy/AdjacentOmega.md).

## Fester Zulauf und Zulauf mit wachsender Dauer

In einem über die Aritäten identifizierten Paarrahmen seien $P=b+2$, $a=1-8l(1-l)$, $l=(P-1)/P^3$, $\beta=-\sqrt{1-a^2}$ und $h^2=2(1-a)$. Dann $P^2 h^2\to16$. Die folgenden Abschätzungen gelten auch für eine beliebig veränderliche Bankdrehung $U$ zwischen den Experimenten. Wir nehmen $E$ fest, $B$ beschränkt und schreiben $R_M=\sum_{j\ge M}\|w_j\|^2$.

Teilt man die Faltung für $x_n$ nach $M$ Summanden, hat der Kopf eine Schranke $|\beta|\sqrt{MB}$, der Rest eine Schranke $\sqrt{R_M}$, denn $\beta^2\sum_{j\ge0}a^{2j}=1$. Mit $T$ aus Terminal und dem Ausgabeoperator $H$ für Bankstart null folgt

$$
\sup_n\|x_n-a^n U^n x\|\le \xi=|\beta|\sqrt{MB}+\sqrt{R_M},
\qquad \|(H-I)w\|\le \eta=h\sqrt{MB}+2\sqrt{R_M}.
$$

Zum zweiten Teil ist $H$ nach der Bilanz eine Isometrie. Ein einzelner Einheitsimpuls hat am selben Zeitpunkt den Faktor $a$, alle späteren Ausgänge zusammen haben Energie $\beta^2$. Seine Differenz zum unveränderten Impuls hat damit Norm $h$. Die Dreiecksungleichung für die ersten $M$ Impulse und Cauchy liefern die Behauptung.

Sei $P_\pm$ die Achsenprojektion und $L_n^\pm$ die zugehörige Energie durch $n$ Ausgaben. Für **alle** Fenster gleichzeitig gilt

$$
\left|L_n^\pm-\sum_{j<n}\|P_\pm w_j\|^2
-\sum_{j<n}\|P_\pm(Tx)_j\|^2\right|
\le 2\sqrt E\,\xi + 2(\sqrt E+\sqrt B)\eta .
$$

Zum Beweis ersetze $Hw$ durch $w$ in der quadrierten Ausgabenorm. Die Differenz kostet höchstens den letzten Term. Für das Kreuzglied von $Tx$ gegen $w$ trennt man wieder an $M$, im Kopf mit $\|(Tx)_j\|\le|\beta|\sqrt E$.

Falls $\beta^2 M\to0$ und $R_M\to0$, verschwinden beide Fehler. Für einen einzigen festen quadratsummierbaren Eingang genügt erst die Wahl eines großen festen $M$, dann $P\to\infty$ und zuletzt $M\to\infty$. Auf einer normpräkompakten Familie gilt die gleiche Aussage gleichmäßig durch ein endliches Netz. Eingänge mit beschränktem Budget und Trägerlänge $o(P^2)$ sind ein weiterer Fall. Bloße Normbeschränktheit reicht dafür nicht.

* Bei $U=a+i\beta$ hat der freie Teil je Register $E(1-r^n)/2$ mit Fehler höchstens $E|\beta|/\sqrt{1+3r}$ nach [MomentGap](../relational_motion/src/MomentGap.lean). Terminal bleiben damit auf beiden Seiten mindestens $E/2+o(1)$. Ein verbleibender Vorsprung kann in dieser Klasse nur aus der Achsenasymmetrie des vorgegebenen Eingangs kommen.
* Bei der orientierten Nachbarphase und $x=(1,0)$ ist $D=2/5+\sum_j w_j^T Jw_j+o(1)$. Für **einen festen** Eingang kostet ein terminaler Gleichstand im Grenzwert mindestens $2/5$, da $|w^TJw|\le\|w\|^2$. Ein einziges negatives Achsenpaket dieser Energie erreicht den Grenzgleichstand. Demgegenüber kostet die gezielt mitwachsende Familie aus Terminal nur $1/8$. Eine Identifizierung der Eingänge über die Aritäten ist daher eine ergebnisrelevante Annahme.

## Endliche Drehfolgen mit konstant gehaltener Bankenergie

Nun sei $U=a+i\beta$ und $x_{j+1}=U e^{i\delta_j} x_j$, $0\le j<N$. Für $E>0$ gibt es den eindeutigen Eingang

$$
w_j=(a-e^{i\delta_j})x_j/\beta,\qquad
y_j=(1-a e^{i\delta_j})x_j/\beta .
$$

Alle $w_j$ sind vor dem Start berechenbar. [SixArmBudget](../terminal_energy/SixArmBudget.md) liefert eine endliche Anfangspräparation mit leerem Rest. Die während der Haltung gespeicherte Energie entspricht genau dem Zulauf. Die Bankenergie ändert sich erst nach der Freigabe. Dort gilt $x_{N+k}=a^k U^k x_N$ und die zusätzliche Auslassenergie ist $E(1-r^k)$.

Mit $a\ge1/8$ gilt exakt

$$
\frac{B}{E}=\frac{N h^2}{4-h^2}
+\frac{2a}{1+a}\frac{\sum_{j<N}|1-e^{i\delta_j}|^2}{h^2}.
$$

Der Vorfaktor des zweiten Terms liegt zwischen $2/9$ und $1$. Gleichmäßig beschränkter Mehraufwand ist daher äquivalent zu einer Sehnenquadratsumme $O(h^2)$, für beschränkte Gesamtkosten muss zusätzlich $Nh^2=O(1)$ gelten.

**Scharfer Aufwand bei vorgegebenem Endwinkel.** Unter dieser Haltung und einem relativen Endwinkel $\Theta\in[-\pi,\pi]$, $N\ge1$, gilt

$$
\frac{B_{\min}}{E}=\frac{N h^2}{4-h^2}
+\frac{4aN}{\beta^2}\sin^2\frac{\Theta}{2N}.
$$

Die absoluten Hauptwinkel haben zusammen mindestens die Länge $|\Theta|$. Man kann sie ohne Mehrkosten auf diese Gesamtlänge kürzen und alle gleich orientieren. Für $f(s)=4\sin^2(s/2)$ und $s,t\ge0$ mit $s+t\le\pi$ gilt

$$
f(s)+f(t)-2f((s+t)/2)
=4\cos((s+t)/2)\,(1-\cos((s-t)/2))\ge0 .
$$

Ersetze jeweils kleinsten und größten Wert durch ihren Mittelwert. Die Summe der quadratischen Abweichungen sinkt um die halbe quadrierte Spannweite. Diese geht daher gegen null. Stetigkeit liefert den Minimalwert, erreicht bei $\delta_j=\Theta/N$. Für $N=2$ und $|\Theta|=\pi$ besteht keine Eindeutigkeit. Bei $Nh^2\to\tau>0$ ergibt sich $\tau/4+\Theta^2/\tau\ge|\Theta|$, für $\Theta\ne0$ scharf bei $\tau=2|\Theta|$. Die konstante Banknorm ist eine echte Einschränkung dieses Optimierungsproblems.

## Vier Schritte mit identischer Freigabe und gegensätzlicher geschützter Mehrheit

Bei $P=5$ ist $U=(11753-10296i)/15625$. Starte mit $x_0=1$, wähle $s=(1,-1,-1,1)$ oder $-s$ und präpariere die vier Werte $w_j=-i s_j x_j$ im Voraus. Danach ist der Zulauf leer. Direktes Einsetzen gibt $x_{j+1}=U^{1+s_j}x_j$ und $y_j=-i s_j U^{s_j} x_j$.

In beiden Verläufen sind Bank-, Eingangs- und Ausgangsenergie in jedem der vier Schritte gleich eins und $x_4=U^4$. Ab hier ist die gesamte freie Zukunft der Quelle identisch. Der bestehende Speicher ist verschieden. Mit $q=-\operatorname{Im}(U^2)$ und $t=\operatorname{Im}(U^6)=4q^3-3q$ liefern die Quadrate der Ausgänge

$$
D_4^{(+)}=3q-t>2,\qquad D_4^{(-)}=-2t<-9/5 .
$$

Die ohne Rundung bestimmten Zähler zum gemeinsamen Nenner $14551915228366851806640625$ sind $29849856085246028577441696$ und $-26852589236368294407616608$. Die Restenergie beträgt eins. Jede spätere Aufteilung erhält das jeweilige Vorzeichen. Dieser Zeuge ergänzt die früheren exklusiven Verläufe mit leerer Endbank aus [PulseComparison](../terminal_energy/PulseComparison.md). Er behält eine aktive Bank und identische Freigabe. Die beiden anfänglichen Außenraumzustände sind verschieden.

## Derselbe Effekt bei wachsender Arität und verschwindenden Phasenabweichungen

Sei $U=e^{i\theta}$, $x_0=\sqrt E$, $Nh^2\to\tau>0$ und $c$ fest. Setze $m_N=N^{-1}\sum_{j<N}\cos(2j\theta)$, $v_j=c(\cos(2j\theta)-m_N)$ und $\delta_j^\pm=\pm h^2 v_j$. Wieder sind alle drei skalaren Energiekurven gleich. Die Endphase stimmt exakt überein, denn die Summe der Abweichungen ist null.

Für jedes feste $k=1,2,3$ sind beliebige Teilsummen von $U^{2kj}$ durch $2/|1-U^{2k}|=O(1/h)$ beschränkt, da $\theta/h\to-1$. Damit sind alle kumulierten Phasenabweichungen $O(h)$ und $m_N=O(h)$. Die Kostenformel ergibt $B/E\to\tau(1/4+c^2/2)$ aus dem Mittelwert von $v_j^2$. Gleichmäßig für $j<N$ gilt

$$
y_j^2=E h^2 U^{2j}(1/2\mp i v_j)^2+O(Eh^3).
$$

Die Mittelwerte von $U^{2j}$ und $U^{2j}v_j^2$ verschwinden, der von $U^{2j}v_j$ geht gegen $c/2$. Das folgt durch Ausmultiplizieren der Kosinuspotenzen anhand der drei eben abgeschätzten Frequenzen. Die summierten Fehler sind $O(Eh)$. Daher

$$
D_N^\pm\longrightarrow\mp E\tau c/2,\qquad
D_\infty^\pm-D_N^\pm=O(Eh).
$$

Der zweite Teil verwendet den freien Momentenwert für die unveränderte Endenergie $E$. Für $\tau=4$ und $c=1$ kosten beide Abläufe asymptotisch $3E$ und erzeugen schon bei Freigabe entgegengesetzte Vorsprünge vom Betrag $2E$. Diese Familie entzieht sich der Schranke für feste kurze Eingänge durch ihre wachsende Dauer. Sie beschreibt eine präparierte Korrelation. Ein intrinsisches Auswahlgesetz bleibt offen.
