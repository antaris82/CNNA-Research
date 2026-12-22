# Zeitliche Statistik des binären Ports

## 1. Aussagenbereich

`PhaseBalance`, `TimeCorrelation`, `WriteCounter` und `Realization` betreffen endliche Auswertungen auf dem nativen Körper. Die Aussagen über Dichte, unendliche Mittel, Intervalle auf dem Kreis und Dezimalwerte in dieser Datei sind **analytische Folgerungen in der üblichen reellen Darstellung**, außerhalb des Lean-Beweises. Wir betrachten eine geordnete Reihe kalibrierter Präparationen mit dem vorgegebenen Übertrag des Zählerrests von einer Präparation zur nächsten. Der Index zählt Präparationen. Die Herleitung enthält weder eine Zufallsphase noch ein Ensemble von Mikrozuständen.

## 2. Vollständige Klassifikation der rationalen Starts

Setze $z= -3/4+i\sqrt7/4=e^{i\theta}$ mit $0<\theta<\pi$, $z^k=x_k+i y_k$. Die Darstellung ist die reelle Rotation des vorhandenen Ports in komplexer Schreibweise. Für $n\ge1$ ist das aufgelaufene A-Gewicht vor Kontaktblock $n$

$$
W_n=\sum_{k=0}^{n-1}(1/2+x_k y_k)
=\frac n2+\frac{\cos\theta-\cos((2n-1)\theta)}{4\sin\theta}
=\frac n2+\frac{-3/4-\cos((2n-1)\theta)}{\sqrt7}.
$$

Denn $4\sin\theta\, x_k y_k=\cos((2k-1)\theta)-\cos((2k+1)\theta)$. Die äquivalente rationale Koeffizientenform steht in `prefix_second`. Für Anfangsreste $a,b\in[0,1)$ gilt wegen $0\le w_i\le1$ und Abzug bei $\ge1$ die exakte Restformel

$$r_A(n)=\{a+W_n\},\qquad r_B(n)=\{b+n-W_n\}.$$

Die gebrochene Klammer bezeichnet $x-\lfloor x\rfloor$. Das folgt induktiv, weil jeder Zwischenwert in $[0,2)$ liegt. Für rationale $a,b$ vermeidet jeder Rest ab $n=2$ alle rationalen Werte. Der Beweis für A steht in `left_irrational`, für B folgt dies auch aus der gemeinsamen Bilanz.

### Warum beide Seiten einer beliebigen inneren Restschwelle erreicht werden

Die native Aussage `second_ne` schließt jedes positive $m$ mit $\sin(m\theta)=0$ aus. Folglich ist $\theta/\pi$ irrational. Für beide festen Paritäten $p$ liegen $\phi_n=(2n-1)\theta$ modulo $2\pi$ gleichverteilt. Der Abstand aufeinanderfolgender Glieder einer Teilfolge beträgt $4\theta$. Für jedes ganzzahlige $h\ne0$ ist das Mittel der $N$ Werte $e^{ih\phi_n}$ durch $2/(N|1-e^{4ih\theta}|)$ beschränkt. Daher konvergieren die Mittel trigonometrischer Polynome zum Kreismittel. Zur Übertragung auf stetige Funktionen faltet man mit $K_M(x)=|\sum_{j=0}^{M-1}e^{ijx}|^2/M$. Dieser nichtnegative Kern hat normiertes Integral eins. Außerhalb jedes festen Bogens um null ist er gleichmäßig $O(1/M)$, sodass die Faltung wegen gleichmäßiger Stetigkeit gleichmäßig approximiert. Indikatoren endlicher Bogenvereinigungen folgen durch stetige obere und untere Rampen mit beliebig kleiner Integraldifferenz.

Auf jeder Parität überstreicht der ungerundete Zusatz $(-3/4-\cos\phi)/\sqrt7$ ein Intervall der Länge $2/\sqrt7>1/2$. Die zwei um $1/2$ verschobenen offenen Intervalle überdecken modulo eins den ganzen Kreis. Eine Verschiebung um $a$ ändert das nicht. Also trifft $r_A(n)$ jedes offene Teilintervall mit positiver asymptotischer Häufigkeit.

Sei $t=\{a+b\}\in(0,1)$. Nach `two_branches` ist $r_A+r_B=t$ bei $r_A<t$ und $1+t$ bei $r_A>t$ für $n\ge2$. Wegen der Dichte kommen beide Fälle in jedem Endstück vor. Es gibt also unendlich viele Wechsel in **beiden** Richtungen. Bei Anstieg der Restsumme um eins bleibt der Block still, bei Abfall um eins zählen beide Seiten im selben Block. Das sind `rising_silent` und `falling_double`. Ihr zeitlicher Abstand innerhalb eines solchen Blocks ist damit nicht festgelegt. Die beiden Fehlerarten haben in jedem endlichen Fenster eine Anzahldifferenz von höchstens eins, weil gerichtete Wechsel alternieren.

Für $a+b=0$ oder $1$ folgt ab $n=2$ Komplementarität aus `complement_iff`. Die Invarianz der Restsumme von $n$ auf $n+1$ liefert über `exclusive_iff` genau einen Zuwachs. Beim Nullstart gilt dies bereits ab $n=1$. Insgesamt folgt für rationale Starts

$$
\boxed{\exists n_0\ \forall n\ge n_0:\ D_A(n)+D_B(n)=1
\quad\Longleftrightarrow\quad a+b\in\{0,1\}.}
$$

Damit ist die Komplementarität beim Nullstart dynamisch erreichbar. Sie ist kein Attraktor für unabhängige Störungen der Anfangsreste. Auch $a=b=1/2$ ist zu beachten. Dort zählen beide schon beim ersten Gewicht $1/2$, beide sind anschließend leer und der nächste Block ist still. Bei konstanten Gewichten $(1/2,1/2)$ und Nullstart wiederholt sich die Folge $(00,11)$ für immer. Der Wechsel der realen Phasenpräparationen ist wesentlich.

## 3. Exakte Fensteraussage und Korrelationsidentität

Für den Nullstart verwenden wir ab hier $d_j=D_A(j+1)-1/2$, also den ersten aktiven Block bei $j=0$. Der B-Wert ist $-d_j$. Setze

$$
U_j=\Re(z^j z^{j+1})+\sqrt7\,r_A(j+1).
$$

Die Differenz der ersten Terme ist $\sqrt7 x_{j+1}y_{j+1}$. Die Restbilanz ergibt `single_balance` und durch Teleskopieren `window_balance`

$$
\sqrt7\,d_j=U_j-U_{j+1},\qquad
\sqrt7\sum_{j=i}^{i+N-1} d_j=U_i-U_{i+N}.
$$

Aus $-1\le U_j\le1+\sqrt7$ folgt $|\sum d_j|\le 1+2/\sqrt7<2$. Die strikte skalierte Schranke ist `window_discrepancy`. Da $2\sum d_j$ ganzzahlig ist, beträgt die Abweichung vom halben Fenster höchstens $3/2$. Vier gleiche aufeinanderfolgende Ereignisse sind ausgeschlossen. Die unabhängige Rechnung findet einen Lauf der Länge drei, die ganzzahlige Schranke ist also scharf.

Mit $C_{AA}(i,N,k)=\sum_{j=i}^{i+N-1}d_jd_{j+k}$ erhält man für beliebige endliche Fenster

$$
C_{AB}=-C_{AA},\quad C_{AB}(i,N,0)=-N/4,\qquad
\sqrt7\sum_{k=0}^{L-1}C_{AA}(i,N,k)
=\sum_{j=i}^{i+N-1} d_j (U_j-U_{j+L}).
$$

Das sind `lag_cross`, `zero_lag` und `lag_integral`. Die letzte Identität liefert für $N>0$ eine von $L$ unabhängige Schranke $1/2+1/\sqrt7$ für die Summe der durch $N$ dividierten Autokorrelationen. Über alle Paare im selben Fenster ist $7\sum_{a,b} d_a d_b=(U_i-U_{i+N})^2$ nach `integrated_pair`. Zentriert wird am Grenzwert $1/2$, ohne Schätzung eines Mittelwerts im jeweiligen Ausschnitt.

## 4. Ereignisfunktion und beliebige Verzögerung

Setze $p=n\bmod 2$, $\omega=2\theta$, $I_p(\phi)=\mathbf1\{\cos\phi> -3/4+p\sqrt7/2\}$. Für $n\ge1$ gilt

$$
N_A(n)=\lfloor W_n\rfloor=\lfloor n/2\rfloor-I_p(\phi_n),\qquad
D_A(n)=F_p(\phi_n)=p+I_p(\phi_n)-I_{1-p}(\phi_n+\omega).
$$

Die erste Formel folgt aus $-1<(-3/4-\cos\phi)/\sqrt7<1/2$. Für die zweite bildet man die Differenz der aufeinanderfolgenden Zählerstände. Für $n=1$ ergibt der strikte Vergleich korrekt $I_1=0$. Die Grenzhäufigkeit von A in einem Block und B genau $k$ Blöcke später beträgt folglich

$$
P_{AB}(k)=\frac{1}{4\pi}\sum_{p=0}^1\int_0^{2\pi}
 F_p(t)\left(1-F_{(p+k)\bmod 2}(t+k\omega)\right)dt .
$$

Die Integranden sind bis auf endlich viele Sprungstellen konstant. Die Dichte der tatsächlichen Bahn erzwingt auf jedem offenen Teilbogen $F_p\in\{0,1\}$. Für die Auswertung genügt es, die Endpunkte der vier Bögen zu sortieren und die Längen der zutreffenden Teilbögen zu addieren. Die Gleichverteilung wurde oben begründet. Einzelne Häufigkeiten betragen $1/2$. Damit ist der Grenzwert der zentrierten AA-Korrelation $1/4-P_{AB}(k)$.

Es gibt beliebig große gerade $k$ mit $k\omega\bmod 2\pi\to0$. Auf diesen Teilfolgen gehen die symmetrischen Differenzen der endlich vielen Bögen gegen null, somit $P_{AB}(k)\to0$. Die Häufigkeit nähert sich also für große Abstände keineswegs allgemein dem unabhängigen Wert $1/4$. Auch die Folge der Ereignisse ist nicht schließlich periodisch. Schon bei fester Parität ist $F_p$ auf offenen Bögen nicht konstant. Beispielsweise ist bei $p=0$ der erste Bogen strikt länger als der zweite und besitzt ein nichtleeres Komplement. Eine Periode würde längs jeder Restklasse modulo dem Doppelten dieser Periode konstante Werte erzwingen, im Widerspruch zur Dichte auf dieser Klasse.

## 5. Zeitauflösung innerhalb eines Blocks

Der Anteil $h=81/337$ gehört zum früheren Kontakt, $1-h$ zum späteren. Für $φ=\phi_n$ und $p=n\bmod 2$ schreibe

$$
q_p(\phi)=p/2+(-3/4-\cos\phi)/\sqrt7,\qquad
w(\phi)=(1+\sin(\phi+\theta))/2.
$$

Der frühe A-Impuls ist $\lfloor q_p+hw\rfloor-\lfloor q_p\rfloor$, der frühe B-Impuls entsprechend $\lfloor -q_p+h(1-w)\rfloor-\lfloor -q_p\rfloor$. Die Formeln folgen aus der Bilanz, da der Ganzzahlanteil von $n/2$ wegfällt. Die späten Indikatoren sind die Differenzen zum jeweiligen vollen Ereignis. Damit gilt die Integralformel aus Abschnitt 4 auch für jede Wahl früher und später Indikatoren, mit dem zweiten gewünschten Indikator anstelle von $1-F$. Die Reihenfolge der beiden Kontakte ist fest, die Pause zwischen zwei Präparationen ist unbestimmt.

Der Mittelwert von $q_p$ ist $c_p=p/2-3/(4\sqrt7)$. Der variable Teil von $q_p+hw$ hat Radius

$$r_h=\sqrt{(-1/\sqrt7+h\sqrt7/8)^2+9h^2/64}=\sqrt{1/7-h/4+h^2/4}.$$

Bezeichne $M(c,r)$ das Kreismittel von $\lfloor c+r\cos t\rfloor$. Für die hier auftretenden Intervalle in $(-1,2)$ gilt $M(c,r)=-1+\sum_{j=0}^1\arccos(\max(-1,\min(1,(j-c)/r)))/\pi$. Die beiden frühen Anteile pro aktivem Block sind somit

$$
\frac12\sum_{p=0}^1 [M(\pm c_p+h/2,r_h)-M(\pm c_p,r_0)].
$$

Mit dem Pluszeichen für A erhält man ungefähr $0.2001552142$, mit dem Minuszeichen für B $0.1621121661$. Obwohl langfristig beide Seiten gleich oft zählen, unterscheiden sich die Anteile des frühen Kontakts. Die Orientierung der Phasenfolge ist hier festgelegt. Vertauschen der beiden Eingangsgewichte vertauscht auch die Vorhersage. Die Zahlen hängen vom Auswertungsprotokoll ab und sind keine Messdaten.

## 6. Rechenkontrolle

`python3 crosscheck.py.txt` läuft ohne externe Pakete. Das Skript berechnet den Rotor über ganzzahlige Zähler mit gemeinsamem Nenner $4^k$. Die Vergleiche mit der Schwelle verwenden das Vorzeichen von $a+b\sqrt7$ durch exakte ganze Quadrate unter Beachtung der Vorzeichen. Es prüft getrennte und gemeinsame Schritte, die Präfixformel, beide Reste und jede Zählerentscheidung. Die Auswertung der Bögen und der Vergleich zur trigonometrischen Kodierung nutzen Gleitkommarechnung. Diese Teile liefern keine zertifizierten Dezimalintervalle. Die vollständige Ausgabe steht in `evidence/numerics.log`.
