# Was zeigt eine mitgeführte Uhr nach dem Kontakt?

**Analytische Prüfstudie für Paper H und F mit Anschlüssen an D2 und E.** Wir erweitern den Ω-Leitungsvergleich aus CL-291 bis CL-294 um eine interne Zweiteilung und eine zweite, frei nach links laufende Anregung. Bei zwei Partnerschritten pro Probenschritt und vollständiger Belegung der Kontaktkante entsteht aus dem freien Einlauf eine gerichtete Bewegung, und die durch Interferenz abgelesene Rate ändert sich. Bei einem Partnerschritt bleibt die tatsächliche Streugeschwindigkeit exakt gleich, während sich der orientierte Uhrengang ändert. Der Kontakt kann bis in beliebige Zeiten hinein wirksam bleiben. Ein geometrisch kontrollierter Rest erlaubt trotzdem eine Aussage über die spätere Bewegung.

Der linkslaufende Partner hat in diesem Beispiel eine fest vorgegebene Geschwindigkeit. Seine Ortsenergie bleibt unverändert. Damit fehlt der Nachweis eines dynamischen Rückstoßes und der geleisteten Arbeit. Die Uhr ist eine gebaute Vergleichsuhr. Die Wahl der Kopplung, die Verdopplung der Leitung und die Interpretation des gemeinsamen Zustandsraums sind zusätzliche Voraussetzungen. Die nachfolgenden Rechnungen sind Analyse und überprüfbare endliche Rechnungen außerhalb von Lean.

## 1. Die autonome Schaltung und das Ableseverfahren

Als Ausgangspunkt dient [die Dispersion der gegenläufigen Leitungen](https://github.com/antaris82/CNNA-Research/blob/4cab064a4f38e98a6d171d4e042125f934fd6088/knowledge/reports/PAPER_H/relational_motion/analysis/dispersion.md). Wir schreiben

$$
a=\cos\alpha,\quad m=\sin\alpha,\quad
\alpha=4\arcsin\sqrt{(P-1)/P^3},\quad 0<m,a<1.
$$

Zum Leitungsindex $j$ kommt der Partnerindex $l$ hinzu. Der Zustand hat zwei Richtungskomponenten je $(j,l)$ und zwei orthogonale Uhrenzweige. Komplexe Zahlen bezeichnen zwei reelle Quadraturen. Die Produkte von Zustandsräumen dienen als konkrete Modellwahl. Das Fortsetzungsproblem auf dem gesamten Ω-Träger bleibt offen.

Jeder Schritt führt dieselben vier Operationen aus.

1. Drehe in jeder Zelle das Paar $(R_j,L_j)$ um $\alpha$.
2. Im Sektor der Partnerposition $l$ mische ausschließlich $(R_l,L_{l+1})$ durch $S_\chi=\cos\chi\,I-i\sin\chi\,\sigma_x$, wobei $\sigma_x$ die beiden Komponenten vertauscht. Hier bedeutet Kontakt, dass der Partner die von $l$ nach $l+1$ gehende Kante markiert. Der unveränderte Winkel $\chi$ ist eine freie Kopplung.
3. Schiebe $R$ nach rechts, $L$ nach links, jeweils um eine Stelle, und den Partner um $s$ Stellen nach links. Untersucht werden $s=1$ und die Vergleichswahl $s=2$.
4. Drehe auf jedem disjunkten Paar $(R_j,L_{j-1})$ um $+\epsilon$ im einen und um $-\epsilon$ im anderen Uhrenzweig.

Alle vier Operationen sind unitär und gemeinsam translationsverträglich. Es gibt keinen Kontakttermin im Gesetz. Die freie Entwicklung der Probe bei $\epsilon=0$ heißt $W$. Die beiden internen Leitungen besitzen dauerhaft verschiedene Schritte $U_\pm$. Das gemeinsame Gesetz auf ihrer direkten Summe bleibt fest. Der zugehörige Winkel stellt eine Ablesekopplung dar. Seine Anpassung an $n$ unten vergleicht verschiedene Präparationen mit je konstanter interner Kopplung.

Beide Zweige beginnen mit demselben normierten Zustand $z$ und je halbem Gewicht. Schreibe $z_\pm=U_\pm^n z$ und

$$
C_n=\langle z_-,z_+\rangle,\qquad
D_\rho=\left\|\frac{z_-+e^{i\rho}z_+}{2}\right\|^2
       -\left\|\frac{z_--e^{i\rho}z_+}{2}\right\|^2
       =\Re(e^{i\rho}C_n).
$$

Die Differenz der beiden Portenergien bei $\rho=\pi/2$ liefert also $-\Im C_n$. Für beide Quadraturen kann man zwei gleich präparierte Läufe oder eine Aufteilung der Ausgänge verwenden. Bei einer Beschränkung auf ein Ortsfenster mit Projektor $Q$ fehlt höchstens $\|(I-Q)z_-\|\,\|(I-Q)z_+\|$ im komplexen Signal. Die hier benutzten Anfangszustände erlauben eine exakte Summation über ein endliches Fenster.

Der Generator der letzten Drehung ist $B$, mit oberem Nebendiagonaleintrag $-ie^{-ik}$ im Fourierbild. Im Normmaß ist $\|B\|=1$. Für die gemeinsame Bahn $z_r$ bei verschwindender Aufspaltung setze

$$
t_n=\frac1n\sum_{r=1}^n\langle z_r,Bz_r\rangle,\qquad
\left|\frac{-\Im C_n}{2n\epsilon}-t_n\right|\le\frac23(n\epsilon)^2.
$$

Die Ableitung setzt in jedem Schritt genau einmal $-iB$ ein. Die nachfolgenden Operationen heben sich in der Paarung auf. Daher ist $C_n'(0)=-2in t_n$. Der Imaginärteil ist ungerade in $\epsilon$, und die dritte Ableitung der Paarung aus $2n$ Faktoren hat Betrag höchstens $(2n)^3$. Das beweist die Fehlerschranke auch während wiederholter Kontakte. Eine absolute Ungenauigkeit $e$ der Portdifferenz addiert $e/(2n|\epsilon|)$. Bei fester Aufspaltung ist ein beliebig langes Ablesen mit dieser linearen Formel folglich nicht gerechtfertigt.

Die Summe der beiden Ortsverteilungen vor der Auslesung liefert gleichzeitig die Bahn des Schwerpunkts. Im unten belegten Bereich $|j|\le n+1$ ändert die symmetrische Aufspaltung den Schwerpunkt gegenüber $\epsilon=0$ um höchstens $2(n+1)(n\epsilon)^2$. Das folgt durch zweimaliges Ableiten der normierten Ortsmessung und Mitteln der beiden Vorzeichen. Damit besitzen Bahn und Uhrenwert einen gemeinsamen kontrollierten Messbereich.

## 2. Die beiden freien Langzeitablesungen

In der Fourierkonvention $e^{-ikj}$ gilt für den unaufgespaltenen Schritt

$$
H=(W^\dagger-W)/(2i)=p Z+mB,\quad
p=a\sin k,\quad E=\sqrt{m^2+p^2},\quad
Z=\mathrm{diag}(1,-1),\quad \cos\omega=a\cos k .
$$

Die banddiagonalen Teile der beiden Messungen $Z,B$ sind

$$
V=pH/E^2,\qquad K=mH/E^2.
$$

Das folgt aus den Projektoren $(I\pm H/E)/2$. Bei freiem Transport ist der Ortszuwachs je Schritt die Erwartung von $Z$ nach dem Schritt. Für beide Messungen weicht das Mittel über $n$ freie Schritte von der jeweiligen banddiagonalen Erwartung höchstens um $1/(mn)$ ab. Die beiden Nebendiagonalen haben konjugierte Phasen. Die geometrische Summe ist durch $1/|\sin\omega|\le1/m$ beschränkt.

Für eine normierte Präparation $f$ gilt $V^2+K^2=I$. Damit ist

$$
1-\langle V\rangle_f^2-\langle K\rangle_f^2=
\operatorname{Var}_f(V)+\operatorname{Var}_f(K).
$$

Ein normalisierbares Paket auf der unendlichen Leitung hat positive Geschwindigkeitsvarianz. Jeder festgehaltene Geschwindigkeitswert tritt bei $0<a,m<1$ nur auf einer Nullmenge der Wellenzahlen auf. Insbesondere hat ein aus beiden Bändern zusammengesetztes Paket im Allgemeinen eine andere Uhrenantwort als eine einzelne positive Mode. Die signierte Rate kann auch negativ werden.

## 3. Ein Kontakt mit exakt ablaufender freier Nachgeschichte

Die Probe sei so präpariert, dass sie unmittelbar nach der allerersten Zellrotation $(R_0+i L_1)/\sqrt2$ trägt. Dies bezeichnet die Summe zweier Basisvektoren. Man erhält den Anfangszustand mit der inversen Zellrotation. Der Partner beginnt in $\sqrt d\,|0\rangle+\sqrt{1-d}\,|-3\rangle$. Die beiden Partnerzweige bleiben orthogonal. Der Wert $0\le d\le1$ bezeichnet den vorbereiteten Anteil des Partners an der Kontaktkante.

Bei $s=2$ besteht in jedem späteren Schritt räumliche Trennung. Nach $r\ge1$ Schritten ist die kleinste mögliche Probenadresse $1-r$, während die nächste Kontaktkante spätestens bei $1-2r$ endet. Die endgültige Trennung gilt auch für $\epsilon\ne0$. Nach der ersten Verschiebung, noch vor der ersten Uhrendrehung, liegt im treffenden Sektor

$$
f_1=\cos(\pi/4-\chi)R_1+i\sin(\pi/4-\chi)L_0
$$

vor. Im anderen Sektor gilt dieselbe Formel mit $\chi=0$. Der ungestörte Vergleich hat verschwindende Schwerpunktdrift. Er ist mit derselben Schaltung und vollständig fernem Partner möglich. Dies vergleicht zwei Präparationen. Eine lange vorhergehende freie Anflugbahn wird dabei nicht behauptet.

Schreibe $z=d\sin(2\chi)$ und $x=1-d+d\cos(2\chi)$. Beide Sektoren haben konstante Fourier-Norm. In der Basis $(e^{-ik},0),(0,i)$ sind $Z$ und $B$ die diagonale Differenz und die Vertauschung. Ihre Anfangserwartungen nach Mittelung über den Partner sind $z$ und $x$. Bei der Bewegung verschwindet das gemischte Glied $pm/E^2$ nach Integration wegen seiner ungeraden Parität. Mit $\int$ als normiertem Integral über eine Periode folgen sogar die endlichen Formeln

$$
t_n=x F_n,\quad
F_n=\int\left[\frac{m^2}{E^2}+\frac{p^2}{E^2}\frac1n\sum_{r=0}^{n-1}\cos(2r\omega)\right],
$$

$$
\frac{X_n-X_1}{n-1}=z G_n,\quad
G_n=\int\left[\frac{p^2}{E^2}+\frac{m^2}{E^2}\frac1{n-1}\sum_{r=1}^{n-1}\cos(2r\omega)\right],\qquad n>1.
$$

Es gilt $\int m^2/E^2=m$, etwa mit $u=\tan k$ auf einem Quadranten. Die geometrischen Summen liefern $|F_n-m|\le(1-m)/(nm)$ und $|G_n-(1-m)|\le1/(n-1)$. Daraus erhalten wir

$$
\boxed{v_\infty=(1-m)d\sin(2\chi),\qquad
\tau_\infty=m[1-d+d\cos(2\chi)] .}
$$

Für $d=1$ und kleine $\chi$ ist die Bewegungsänderung linear, der Gangverlust quadratisch in $\chi$. Für $\chi=\pi/2$ und $d=1$ kehrt sich der Gang trotz identischer Ortsverteilung um. Die beiden Komponenten verbleiben bei $\epsilon=0$ auf verschiedenen Gitterparitäten. Bei gleichen Gewichten $d=1/2$ verschwindet dann die orientierte Ablesung. Das Ausbleiben des Signals liefert daher keinen Nachweis eines angehaltenen physikalischen Prozesses.

Der auf die Probe reduzierte Zustand $\rho$ nach dem Kontakt bei $\epsilon=0$ hat Reinheit $1-2d(1-d)\sin^2\chi$. Dies folgt aus dem Überlapp $\cos\chi$ der beiden normierten Ausgänge. Der freie Nachlauf erhält diesen Überlapp. Damit gilt

$$
\left(\frac{v_\infty}{1-m}\right)^2+
\left(\frac{\tau_\infty}{m}\right)^2
=1-4d(1-d)\sin^2\chi=2\operatorname{tr}(\rho^2)-1.
$$

Die Kreisschale bei $d=1$ kann eine relativistische Eichung vortäuschen. Die Skala $1-m$ stammt jedoch von der untersuchten Paketfamilie. Die maximale Modengeschwindigkeit der Probe ist $a$ und ihre Schrittreichweite eins. Der Partner hat hier sogar zwei Verschiebungen je Schritt. Bei gemischter Probe verschwindet bereits die Kreisschale. Die reine Zweigüberlagerung und ein klassisches Gemisch derselben Partnerorte liefern dieselben lokalen Probenwerte. Ein Schluss auf Verschränkung erfordert daher zusätzlich den Nachweis der gemeinsamen Reinheit.

Auch eine endliche Schwebung lässt sich kontrollieren. Bei $b=n\epsilon$, $|\epsilon|\le m/2$ gilt

$$
\left|C_n-\int\left[\cos(2b m/E)-i x(m/E)\sin(2b m/E)\right]\right|
\le 4|\epsilon|/m+4n|\epsilon|^3/m^2.
$$

Jeder Zweig ist hier exakt $W_{\pm\epsilon}^n W^{-1}f_1$ mit $W_\epsilon=e^{-i\epsilon B}W$. Die Norm des Unterschieds der positiven Spektralprojektoren bei $0$ und $\epsilon$ beträgt höchstens $|\epsilon|/m$, wie in der Dispersionstudie. Beim Potenzieren kostet der Austausch der beiden Projektorpaare zusammen höchstens $4|\epsilon|/m$. Die dortige zentrale Differenzenschranke kostet zusätzlich den zweiten Term. Die Projektion auf die beiden ursprünglichen Eigenräume liefert danach die angegebene Integralfunktion. Diese Funktion ist keine reine Phasendrehung. Ihre quadrierte Sichtbarkeit verliert für kleine $b$ den Anteil $4b^2(m-m^2x^2)+O(b^4)$.

## 4. Wiederkehrende Begegnungen bei gleichem Verschiebungstakt

Bei $s=1$ würde ein Abbruch der Kontaktregel nach der ersten Begegnung das Ergebnis verfälschen. Im Sektor mit Partnerstart bei null hat die Probe nach $r\ge1$ Schritten an der linken Front $1-r$ genau eine mögliche Komponente $L$ mit Amplitude $\ell_r$. Die folgende Zellrotation liefert dort den Anteil $a\ell_r$ nach links. Der lokale Mischer sieht an der Kontaktkante $R_{-r}=0$ und $L_{1-r}=a\ell_r$. Nach der Verschiebung und Uhrenmischung gilt

$$
\ell_{r+1}=a(\cos\chi\cos\epsilon-i\sin\chi\sin\epsilon)\ell_r.
$$

Das ergibt $|\ell_r|\le a^{r-1}$. Bei $\epsilon=0$ gilt genauer $L_r=|\ell_r|=|\sin(\pi/4-\chi)|\,|a\cos\chi|^{r-1}$. Keine weiter rechts liegende Komponente kann die nach links laufende Front einholen. Die ganze Abweichung von einer ab $N$ freien Evolution stammt somit von einem einzigen Vektor der Norm $L_N$. Die Norm des Fehlers in jedem späteren Schritt beträgt höchstens $2L_N$. Für beide endlichen Uhrenzweige zusammen ändert ein solcher Abbruch das Interferenzsignal höchstens um $4a^{N-1}$.

Bezeichne den von seinem bekannten Partnerort abgelösten Probenzustand im Kontaktsektor bei $\epsilon=0$ mit $f_r$. Dann ist $W^{-r}f_r$ eine Cauchyfolge mit Restmodul $2L_r$. Ihr Grenzwert $f_{\rm out}$ ist normiert. Die späteren Messwerte erfüllen

$$
v_\infty=\langle V\rangle_{f_{\rm out}},\qquad
\tau_\infty=\langle K\rangle_{f_{\rm out}},\qquad
|\langle A\rangle_{f_N}-\langle A\rangle_{f_{\rm out}}|\le4L_N,
\quad A=V,K.
$$

Die letzte Aussage benutzt die Vertauschbarkeit der beiden Observablen mit $W$. Eine explizite endliche Uhrenschranke lautet $|t_n-\tau_\infty|\le 1/(mn)+4\sum_{r=1}^n L_r/n$. Für die Drift genügt bei $n>N$ die Abschätzung

$$
|X_n/n-v_\infty|\le 4(2+1/n)L_N+(2N+1+1/m)/n.
$$

Dazu ersetzt man ab $N$ die Bewegung durch die freie. Beim Vergleich der Ortsmomente ist auf den beiden endlichen Trägern $|j|\le n+1$. Die freie Mittelwertschranke und $|X_N|\le N+1$ geben den restlichen Term. Für eine teilweise belegte Kontaktkante werden die beiden Sektoren wie oben gewichtet. Die Grenzwerte sind damit auch bei unendlich vielen möglichen Begegnungen durch endliche Rechnungen erreichbar. Eine Entscheidung, ob die letzte Begegnung bereits stattgefunden hat, ist überflüssig.

### Rationale Kontrolle ohne Fourier-Abtastung

Für $P=5,\ \chi=\alpha/2,\ d=1$ sind $a=11753/15625$, $m=10296/15625$, $\cos\chi=117/125$ und $\sin\chi=44/125$. Nach $r$ Schritten haben die Komponenten die Gestalt $i^{r-j}(R_j,L_j)/\sqrt2$ mit rationalen Koeffizienten. Man kann den Faktor abspalten. Die Kopplung wird dann zur reellen Rotation um $\chi$ und die Linksverschiebung erhält ein Minuszeichen.

Im verschobenen Fourierparameter $\kappa=k+\pi/2$ ist $p=-a\cos\kappa$ und der obere Mischereintrag von $H$ ist $m e^{-i\kappa}$. Aus der geometrischen Reihe folgt

$$
\frac1{E^2}=\frac1m\sum_{r\in\mathbb Z}
\left(\frac{m-1}{m+1}\right)^{|r|}e^{2ir\kappa}.
$$

Für einen endlichen Zustand und die Zähler $pH$ oder $mH$ tragen daher nur endlich viele rationale Koeffizienten zum Integral bei. Die Rechnung mit Brüchen im Prüfprogramm liefert bei $N=48$ und mit $4L_N<1{,}607\cdot10^{-7}$ die strikten Intervalle

$$
\boxed{0{,}1482653<v_\infty<0{,}1482657,\qquad
0{,}5083845<\tau_\infty<0{,}5083849 .}
$$

Ohne Kontakt hat die Probe Drift null und Rate $0{,}658944$. Ein Abbruch nach nur einem Kontakt würde $0{,}224736804864$ und $0{,}495652405248$ liefern. Die Rückwirkung der späteren Begegnungen ist messbar im Modell. Die direkte Ortsiteration bei $n=192$ ergibt $X_n/n\approx0{,}15064925$, $t_n\approx0{,}50926013$ und aus den beiden Portenergien bei $n\epsilon=0{,}041$ die Rate $0{,}50885266$.

### Der entscheidende Rückwärtstest

Die bisherige Vergleichsrechnung mit fernem Partner ersetzt keine Analyse der tatsächlichen Vorgeschichte. Bei $s=1$ kehren wir deshalb denselben Schritt um. Nach $r$ Rückwärtsschritten ist die äußerste rechte Probenadresse $1+r$. Nur ihre $L$-Komponente kann beim nächsten Rückwärtsschritt auf den Partner treffen. Nach der inversen Verschiebung wirkt dort die inverse Kontaktdrehung, gefolgt von der inversen Zellenrotation. Der Betrag der äußersten $L$-Komponente beträgt bei der gewählten Präparation $a|a\cos\chi|^r/\sqrt2$. Wie in Vorwärtsrichtung ist die freie Eingangsasymptote damit bis auf das Doppelte dieses Betrags in Norm bestimmt.

Bei $N=48$ erhält man auf demselben gesamten Verlauf mit rationaler Rechnung

$$
0{,}1482653<v_{\rm in}<0{,}1482657,\qquad
0{,}5538873<\tau_{\rm in}<0{,}5538877.
$$

Der Gangverlust ist strikt größer als $0{,}045$. Die übereinstimmenden Geschwindigkeiten sind kein Zufall. Relativ zum um eine Stelle nach links wandernden Partner hat die freie Probe den Schritt $F(k)=e^{-ik}W(k)$, wenn man nach jedem Schritt den Probenindex um eins nach rechts versetzt. Der vollständige Schritt $G$ in diesem Rahmen unterscheidet sich von $F$ nur lokal. Er ist zeitunabhängig. Auf den beiden freien Zweigen ist die Schrittphase $\eta=\pm\omega+k$. Aus $\cos(\eta-k)=a\cos k$ folgt die Identität für die Laborgeschwindigkeit

$$
V=\frac{a(a-\cos\eta)}{1-a\cos\eta}.
$$

Zum Nachweis setzt man $\cos\eta=a\cos^2 k\mp E\sin k$ ein. Dann ist der Nenner $E(E\pm a\sin k)$ und der Zähler $\pm a\sin k(E\pm a\sin k)$. Der Nenner ist mindestens $1-a>0$.

Die beiden freien Asymptoten besitzen dieselben Momente $\langle F^j\rangle$ für jedes ganze $j$. Denn für den vollständigen Verlauf ist die Paarung von Zuständen im Abstand $j$ zeitunabhängig und gleich $\langle G^j\rangle$. In beiden Zeitrichtungen kann man in dieser Paarung beide Zustände durch ihre freien Asymptoten ersetzen, mit Fehler gegen null. Der Faktor $1/(1-a\cos\eta)$ hat eine gleichmäßig konvergente geometrische Reihe. Jeder endliche Abschnitt ist ein Polynom in $F,F^\dagger$. Damit folgt

$$
\boxed{v_{\rm in}=v_{\rm out}.}
$$

Sogar die freie Verteilung von $V$ bleibt erhalten, denn das gleiche Argument gilt für alle Potenzen. Bei $K$ fehlt diese Identifikation. Die beiden Moden mit Bezeichnungen $(+,k)$ und $(-,k+\pi)$ besitzen dieselbe Phase modulo $2\pi$ und denselben Strom, jedoch entgegengesetzte Uhrgänge. Der Rückwärtstest widerlegt für diese Schaltung die Deutung des Vergleichs mit der Fernpräparation als Beschleunigung derselben Anregung. **Bei gleichem Verschiebungstakt kann der Kontakt den orientierten Gang ohne Änderung der Streugeschwindigkeit ändern.** Die Einmalbegegnung aus Abschnitt 3 verhält sich anders. Dort kann für $d=1$ auch bei Rückwärtsbewegung nach dem ersten Schritt keine weitere Kontaktkante erreicht werden, weil deren Partnerindex mit zwei Stellen pro Schritt davonläuft. Der freie Einlauf hat in diesem Fall tatsächlich Drift null. Für $d<1$ könnte der bei $-3$ gestartete Anteil jedoch rückwärts erneut auf die Probe treffen. Die Auslaufformeln für allgemeines $d$ vergleichen nur die angegebenen Präparationen.

## 5. Gegenprüfung am früheren einzelnen Taktpuls

Der Paritätsoperator $P_\mathrm{g} f_j=(-1)^j f_j$ erfüllt $P_\mathrm{g} W_\epsilon P_\mathrm{g}=-W_{-\epsilon}$. Bei freier Bewegung ist das Signal für eine nur auf einer Gitterparität getragene Eingabe exakt reell. Zwei durch Parität verbundene Zustände liefern komplex konjugierte Signale.

In der ursprünglichen Pulsrechnung der Dispersionstudie ist der Zustand nach dem Puls proportional zu $(\cos\delta\, e^{-ik}, i e^{ik}+\sin\delta)$. Bei $\delta\mapsto-\delta$ ändert er sich bis auf ein Gesamtvorzeichen um die Gitterparität. Für den anschließenden freien Nachlauf liefert die Integration mit $K$ zusätzlich zur schon bekannten Drift

$$
v_\infty=-(1-m)\sin^2\delta,\qquad
\tau_\infty=\frac{m(1-m)}{a}\sin\delta .
$$

Man setzt dazu den im früheren Text berechneten Erwartungswert von $H$ in $mH/E^2$ ein. Nur $a\sin\delta\,\sin^2 k$ im Zähler von $H$ überlebt. Das Vorzeichen dieses Pulses ist in der ungestörten Ortsenergie unsichtbar und in der orientierten Uhr sichtbar.

## 6. Geltungsbereich und Nachprüfung

Das Programm clock.py läuft mit der Python-Standardbibliothek. Die 14 976 ausgewerteten Prädikate umfassen Wiederholungen derselben Norm- und Frontkontrollen. Die angegebenen Intervalle beruhen auf rationaler Rechnung und analytischer Restschranke. Die direkten komplexen Iterationen dienen als Gegenkontrolle. Die Konstruktion führt den Gangwechsel auf eine Änderung der inneren Zusammensetzung und der Phasenbeziehungen zurück. Ein wohldefinierter Umlauf eines stabil gebundenen Körpers und sein Anschluss an eine Arbeitsbilanz bleiben offen.
