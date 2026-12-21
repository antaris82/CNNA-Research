# Eine additive Uhr aus der freien Drehrichtung

**Analytische Ergänzung zu Paper F und H.** Der Betrag zweier über ein langes Fenster gemittelter Quadraturen kann einen Wechsel der Bewegungsrichtung mit einem Gangverlust verwechseln. Hier wird die Richtung der zeitlichen Drehung schon vor dem Summieren mit der richtungswechselnden Komponente des freien Schritts verglichen. Das Ergebnis ist ein positiver skalarer Ganganzeiger. Die Vorschrift verwendet weder eine gemessene Geschwindigkeit noch die Beziehung zwischen Geschwindigkeit und Zeitdilatation.

## 1. Welche Ablesungen aus dem Schritt stammen

Für einen Teilnehmer mit fester Breite $P$ sei $W$ der freie Schritt auf der ganzen Leitung, $Z=\operatorname{diag}(1,-1)$ die Unterscheidung der beiden Transportrichtungen und $H=(W^\dagger-W)/(2i)$ die zentrale zeitliche Differenz. In der Fourierkonvention von [ports.md](ports.md) gilt

$$
H=p Z+mB,\quad p=a\sin k,\quad
B=\begin{pmatrix}0&-i e^{-ik}\\i e^{ik}&0\end{pmatrix},
\quad a^2+m^2=1,\quad 0<m<1 .
$$

Die richtungswechselnde Komponente $(H-ZHZ)/2$ ist $mB$. Ihr Quadrat ist $m^2I$. Die positive Normierung auf eine Einheitsdrehung legt somit $B$ fest, sobald $W$ und die Richtungszerlegung gewählt sind. Die beiden Identitäten $B^2=I$ und $ZB+BZ=0$ liefern

$$
H^2=(m^2+p^2)I=E^2I,\qquad
(BH+HB)/2=mI,\qquad I-H^2=a^2\cos^2 k\,I .
$$

Die Faktoren $e^{\pm ik}$ in $B$ folgen aus der Verschiebung in $W$. Diese Ablesung benötigt benachbarte Zellen. Die zeitliche Richtung ist durch das Vorzeichen des Eigenwerts von $H$ charakterisiert. Die Lücke $E\ge m$ trennt beide Orientierungen.

## 2. Ein endlicher Vergleich ohne bereits eingesetzte Gangformel

Wir verlangen von der zeitlichen Referenz, auf den beiden freien Zweigen bis auf einen kontrollierten Fehler die Vorzeichen $+1$ und $-1$ zu liefern. Die folgenden ungeraden Polynome realisieren diese Anforderung. Setze

$$
c_n=\binom{2n}{n}4^{-n},\qquad
S_N=H\sum_{n=0}^N c_n(I-H^2)^n,\qquad
A_N=(BS_N+S_NB)/2.
$$

Die Normierung lässt sich direkt am Polynom prüfen. Für $g_N(x)=x\sum_{n=0}^N c_n(1-x^2)^n$ folgt durch Ableiten und Kürzen mit $2(n+1)c_{n+1}=(2n+1)c_n$

$$
g_N'(x)=(2N+1)c_N(1-x^2)^N,\qquad g_N(0)=0,\quad g_N(1)=1.
$$

Also ist $S_N$ eine selbstadjungierte Kontraktion. Für $0<x\le1$ ergibt Integration von $x$ bis eins unter Verwendung von $1\le t/x$ im Integranden

$$
0\le1-g_N(x)\le \frac{c_{N+1}}{x}(1-x^2)^{N+1}.
$$

Wegen der Ungeradheit gilt die entsprechende Abschätzung auf dem negativen Zweig. Damit ist die Referenz allein aus der Orientierung einer zeitlichen Differenz approximiert. Ihr Vergleich mit der Nachbarquadratur liefert nun exakt

$$
A_N=m\sum_{n=0}^N c_n(I-H^2)^n,\qquad
A_N(k)=\frac mE g_N(E) I .
$$

Beide freien Zweige haben dieselbe Anzeige. Die Konstruktion entfernt die gegenläufigen Vorzeichen der früheren linearen Uhr. Für jedes $N$ gilt

$$
mI\le A_N\le A_{N+1}\le I,\qquad
0\le \frac mE I-A_N(k)\le
\frac{c_{N+1}}m a^{2N+2}I .
$$

Erst der Vergleich mit der unabhängig berechneten freien Modengeschwindigkeit $v=\pm p/E$ ergibt den Grenzgang $m/E=\sqrt{1-v^2}$. Bei $N=0$ wäre die gesamte Anzeige $mI$ und damit geschwindigkeitsunabhängig. Der endliche Gang bei $k=0$ ist $g_N(m)$ und erreicht erst im Grenzwert die exakte Ruheeichung eins.

Für $N=384$ und $a=1-8\lambda(1-\lambda)$ mit $\lambda=(P-1)/P^3$ sind die folgenden Obergrenzen aufgerundet.

| Breite $P$ | $m$ ungefähr | Gleichmäßiger Fehler der Gangrate |
|---|---:|---:|
| 16 | 0,23984816 | $1{,}49\cdot10^{-11}$ |
| 8 | 0,45179781 | $4{,}27\cdot10^{-40}$ |

Die Werte begrenzen ausschließlich den analytischen Abbruchfehler. Sie sind keine Aussage zur Genauigkeit der Gleitkommarechnung. Bei wachsender Breite geht $m$ gegen null. Eine feste Tiefe reicht deshalb nicht für einen gleichmäßigen Grenzübergang über alle Breiten.

## 3. Parität, Rand und Reichweite

Unter der Multiplikation mit $(-1)^j$ an der Einzeladresse $j$ wechseln $H$ und $B$ ihr Vorzeichen. Dasselbe gilt für $S_N$, weil es ungerade in $H$ ist. $A_N$ erhält daher die Parität. Im Produktgitter bleibt die gewählte relative Parität erhalten, obwohl die beiden Hilfsoperationen sie einzeln verlassen.

Mit $T$ als Einzelverschiebung gilt $I-H^2=a^2(T^2+2I+T^{-2})/4$. Die direkte Auswertung von $A_N$ benötigt höchstens $2N$ Einzeladressen Abstand, also $N$ Plätze in der halben Trennung $(y-x)/2$. Bei Tiefe 384 ist der Ganganzeiger endlich, aber räumlich ausgedehnt. Ein Vergleich unmittelbar am Kontakt kann diese Abhängigkeit spüren.

Für den Projektor $Q$ auf den zugelassenen Bereich der halben Trennung ab eins verwenden wir $Q A_N Q$ auf seinem Bild. Ordnung, Positivität und Normfehlerschranke bleiben bei Kompression erhalten. Zuerst wird auf der freien Leitung das Polynom gebildet, dann werden Anfangs- und Endadresse eingeschränkt. Eine Kompression nach jedem Hilfsschritt wäre eine andere Randregel. Bei zusätzlicher Projektion auf nur eine Parität verschwinden sogar beide einzeln komprimierten ungeraden Faktoren. Eine Ersetzung von $W$ durch den wechselwirkenden Schritt im Polynom erfordert ebenfalls eine neue Rechnung.

## 4. Was der Zeitvergleich leistet

Für eine normierte Bahn $\psi_t$ des fest gewählten Stoßgesetzes ist die Summe der Erwartungen von $Q A_N Q$ über aufeinanderfolgende Takte additiv. Die Teilfenster müssen dieselbe Observable und dieselbe Bahn verwenden. Die analytische Fehlergrenze für ein Fenster mit $L$ Schritten ist höchstens $L c_{N+1}a^{2N+2}/m$ gegenüber dem entsprechend komprimierten Grenzoperator. Das gilt auch bei wechselnder Zusammensetzung des Pakets. Der mittlere Gang ist im Allgemeinen verschieden vom Gang einer Mode mit der mittleren Geschwindigkeit.

Die Addition erfolgt hier durch die gewählte Akkumulation der Anzeige. Die positive Orientierung beruht auf einer zusätzlichen Referenz aus der freien Entwicklung. Die freie Richtungszerlegung und die Vorzeichenreferenz bestimmen das Messgerät. Das Stoßgesetz allein fordert diese Wahl bisher nicht. Die Ableitung einer solchen Referenz als selbststabilisierender interner Prozess, ihre eindeutige Auswahl am Rand und eine Identifikation mit der Eigenzeit eines gebundenen Körpers sind offen. Die Formeln dieses Textes sind analytische Herleitungen außerhalb des Lean-Kernels.

## 5. Durchgehender Vergleich auf der stoßenden Bahn

[ClockAxis.lean](../src/ClockAxis.lean) prüft den reellen algebraischen Kern. In der Basis mit zweitem Basisvektor $i e^{ik}$ mal dem ursprünglichen zweiten Basisvektor wird $B$ zur Vertauschung. $Z$ ändert sich dabei nicht. Für jeden reellen Zweiervektor und $S=f(pZ+mB)$ ergeben die symmetrisierten Vergleiche mit $B$ und $Z$ die skalaren Faktoren $mf$ und $pf$. Bei $(p^2+m^2)f^2=1$ ergibt sich der Einheitskreis. Für nichtnegative Beiträge beweisen `window_nonneg`, `window_append` und `window_mono` die Aussagen über endliche Listen. Dieser Teil benutzt Leans `List`. Die Fourierdarstellung, die Wahl von $f$ aus dem Filter, die Bindung der Listen an den Gittergang und die Ableitungsgrenze sind weitere analytische Schritte.

Für den numerischen Test `axis.py` dient der Schritt $U$ aus [bands.md](bands.md) mit zusätzlicher identischer Evolution auf freien Hilfsplätzen außerhalb des zugelassenen Intervalls. Am unzugänglichen oberen Rand wird der auslaufende Kanal zurückgeleitet. Pro Teilnehmer laufen ein Paar $e^{\mp i\varepsilon A_N}U$ und ein gemeinsamer ungestörter Vergleich von Beginn an. Aus den beiden Portintensitäten folgt wie in [ports.md](ports.md) die skalare Anzeige $L_{A_N}(n)$. Der Grenzwert dieses Differenzenquotienten bei verschwindender Vergleichsstärke liefert

$$
\tau(n)=\sum_{t=1}^n\langle U^t\psi,A_N U^t\psi\rangle,\qquad
|L_{A_N}(n)-\tau(n)|\le 2n^3\varepsilon^2/3.
$$

Im ungestörten Zustand ist dies exakt die Kompression auf den zugelassenen Bereich. Die perturbierten Leitungen dürfen Hilfsplätze benutzen. Die Schranke benutzt nur die Kontraktionseigenschaft und gilt auch in dieser Erweiterung. Die endlichen Anzeigen werden über Differenzen von Endwerten verglichen. Die Positivität gilt exakt für die Ableitung, eine endliche Differenzablesung hat den angegebenen Fehler.

Im Test sind $K=0{,}5$, $P_1=16,P_2=8$, $\rho=+1$, die Halbbreite $0{,}045$, $\varepsilon=10^{-6}$ und die Filtertiefe 384. Die Fouriervariable $\ell$ liefert $k_{1,2}=(K\mp\ell)/2$. Die Periodenlänge 4096 übersteigt die 3076 Plätze des Hauptintervalls zuzüglich Filterreichweite. Die komprimierte erste Ableitung ist daher frei von periodischem Übergriff. Das Exponential selbst hat längere Reichweite. Ein getrennter Lauf mit Periode 8192 ergab an den vier Auswertezeitpunkten Abweichungen unter $2\cdot10^{-13}$ für die durch die Gesamtlaufzeit geteilten Endwerte.

| Schritte | Geber | Ziel |
|---|---:|---:|
| 1–384 | 0,458236 | 0,999697 |
| 385–768 | 0,480919 | 0,980522 |
| 769–1152 | 0,886308 | 0,675955 |
| 1153–1536 | 0,909306 | 0,660713 |
| 1–1536 | 0,683692 | 0,829222 |

Der Mittelwert der vier Fenster ergibt den letzten Wert bis auf Rundung, weil dieselben kumulierten Endwerte benutzt werden. Die unabhängige Kontrolle summiert direkt am ungestörten Zustand die Erwartungswerte und ergibt 0,683693 und 0,829223. An den vier Endpunkten blieb die Abweichung pro vergangenem Schritt unter $9\cdot10^{-7}$. Die Anzeige des zuvor untersuchten Betrags der beiden gemittelten Quadraturen über das ganze Fenster lag bei 0,656321 und 0,792227. Beide Vorschriften sind im freien schmalen Paket beinahe gleich und trennen sich während der Begegnung.

Die Nullkontrolle $N=0$ liefert selbst beim Stoß unverändert die beiden Konstanten $m_i$. Das zeigt, was die zeitliche Orientierungsreferenz beiträgt. Bei der erweiterten positiven Anzeige sind weder der beobachtete Stoßzeitpunkt noch eine vorab gegebene Geschwindigkeit in den Vergleichsschritten enthalten. Die Anzeige benötigt zusätzliche Vergleichskanäle. Ein mitgeführter autonomer Speicher aus Ω und eine Messung einzelner Dauern ohne Referenzkopien bleiben offen.
