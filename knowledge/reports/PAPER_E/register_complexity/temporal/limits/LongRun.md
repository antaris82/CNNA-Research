# Welche Erinnerung bleibt im Grenzwert?

Die folgenden Aussagen sind analytische Herleitungen in der üblichen reellen Darstellung. Sie vertiefen die Lean-Sätze über endliche Fenster. Es werden keine experimentellen Wahrscheinlichkeiten aus der Gleichverteilung einer mathematischen Bahn gefolgert.

## 1. Was der Anfangsrest über beliebig lange Zeit verändert

Für $n\ge1$ sei $r_n=\{W_n\}$, $\phi_n=(2n-1)\theta$, $p=n\bmod2$, $\sigma=\sqrt7$. Die Klammer bedeutet Reduktion modulo eins. Es gilt

$$
r_n=\left\{\frac p2+\frac{-3/4-\cos\phi_n}{\sigma}\right\},
\qquad r_{B,n}=1-r_n.
$$

Wie in [der früheren Analyse, §2](../Analysis.md) folgt aus der Nichtrückkehr des nativen Rotors die Irrationalität von $\theta/\pi$. Für jede Parität bildet die Phase eine irrationale Rotation mit Schritt $4\theta$. Der dort begründete Gleichverteilungsschluss gilt für alle hier auftretenden endlichen Vereinigungen von Kreisbögen. Insbesondere trifft $r_n$ jedes offene Teilintervall mit positiver Dichte. Schon deshalb gibt es keine von der Beobachtungsdauer unabhängige positive Toleranz, die jede beliebige Störung der kumulierten Werte verträgt.

Setze $c_p=-3/4+p\sigma/2$. Für $0<\epsilon<1/(4\sigma)$ ist die asymptotische Dichte der $n$ mit Abstand von $W_n$ zu einer ganzen Zahl höchstens $\epsilon$ gleich

$$
b(\epsilon)=\frac{1}{2\pi}\sum_{p=0}^1
\big[\arccos(c_p-\sigma\epsilon)-\arccos(c_p+\sigma\epsilon)\big].
$$

Denn nach Abzug von $\lfloor n/2\rfloor$ ist nur die Schwelle null relevant. Das betreffende Intervall in der Kosinuskoordinate ist $[c_p-\sigma\epsilon,c_p+\sigma\epsilon]$. Seine zwei Urbilder liefern den Ausdruck oben. B hat denselben Schwellenabstand. Insbesondere $b(\epsilon)=O(\epsilon)$ für kleine $\epsilon$.

Bei beidseitigem **Präfixfehler** von höchstens $\epsilon$ kann das Ereignispaar im Block $n$ nur abweichen, wenn eine der Grenzen $n,n+1$ zu dieser Menge gehört. Folglich

$$
\overline d\{\text{geänderte Ereignispaare}\}\le 2b(\epsilon).
$$

Dies beschränkt auch die asymptotische Dichte zusätzlicher Doppelereignisse. Bei fester Verschiebung $\ell$ ändert sich eine binäre Paarhäufigkeit um höchstens $4b(\epsilon)$ im Limes superior, weil zwei Ereignisstellen eingehen. Bei einer festen H-Auswahl mit unterer Dichte $\rho>0$ wird die Schranke für Ereignispaare pro ausgewähltem Block höchstens $2b(\epsilon)/\rho$. Benötigt wird jeweils eine gemeinsame Blockindizierung. Beliebige seltene H-Auswahlen können Störstellen bevorzugen.

Auch Konvergenz der Präfixfehler gegen null **in Dichte** genügt für unveränderte Grenzhäufigkeiten bei jedem festen Lag. Für festes $\epsilon$ hat die Ausnahmemenge zu großer Fehler Dichte null. Danach lässt man $\epsilon$ gegen null gehen. Eine hinreichende Bedingung ist ein gegen null gehendes Cesàro-Mittel der absoluten Präfixfehler, denn der Anteil oberhalb $\epsilon$ ist höchstens dieses Mittel geteilt durch $\epsilon$. Sublineares Wachstum des Präfixfehlers allein sichert nur den Mittelwert der Zuwächse.

Für die frühe Ablesung liegt auf jeder Parität eine verschobene Sinuskurve mit Radius $\sqrt{1/7-\lambda/4+\lambda^2/4}>0$ vor, vgl. [§5](../Analysis.md). Jedes Schwellenband hat bei verschwindender Breite verschwindendes Bogenmaß, selbst nahe einem Extremum höchstens von Ordnung $\sqrt\epsilon$. Dasselbe Nullgrenzresultat gilt deshalb für endliche Wörter aus frühen und späten Bits bei entsprechend kontrollierten Zwischenfehlern. Eine uniforme Aussage über alle Lags und alle Zeiten ist damit nicht bewiesen.

## 2. Scharfer Störfall, nur ein Zähler vorgeladen

Für $a\in(0,1/(4\sigma)]$ sei A anfangs mit $a$ belegt, B leer. Die Abweichung des kumulierten A-Standes vom Nullstart ist

$$
E_n=\lfloor W_n+a\rfloor-\lfloor W_n\rfloor
=\mathbf 1\{c_p<\cos\phi_n\le c_p+\sigma a\}.
$$

An einer vereinzelten extremalen Phasengrenze darf die Indikatorformel für Dichtezwecke bis auf Randpunkte gelesen werden. Ab Block eins ist der gesamte Zuwachs des Paars $1+E_{n+1}-E_n$. Doppelereignisse entsprechen $0\to1$, Stille $1\to0$. Beide Übergangszahlen unterscheiden sich auf jedem endlichen Fenster um höchstens eins.

Setze $\theta_a=\arccos(c_0+\sigma a)$, $\beta_a=\arccos(c_1+\sigma a)$, $\beta=\beta_0$, $\theta=\theta_0$ und $\delta=2\pi-2\theta=\arccos(1/8)$. Dann gilt exakt

$$
\boxed{d_{11}(a)=d_{00}(a)=
\frac{\beta-\beta_a+\min\{\theta-\theta_a,\theta-\beta-\delta\}}{2\pi}.}
$$

Zum Beweis bestimmt man zuerst die Dichte von $E_n=1$, also $(\theta-\theta_a+\beta-\beta_a)/(2\pi)$. Für die Übergangsdichte wird davon die Dichte aufeinanderfolgender Einsen abgezogen. Bei $p=0$ wird die positive Komponente $[\theta_a,\theta)$ des ersten Bogenpaares mit $[\beta_a+\delta,\beta+\delta)$ geschnitten, weil sich die Phase um $-\delta$ verschiebt. Die zweite verschobene Komponente liegt zwischen $\delta-\beta$ und $\delta-\beta_a$, getrennt von beiden ersten Komponenten. Die negative Komponente des ersten Paars liegt modulo $2\pi$ oberhalb aller verschobenen Bögen. Bei $p=1$ ergibt Spiegelung und Verschiebung dieselbe Schnittlänge.

Es gilt $\theta>\beta+\delta$, denn $\cos(\theta-\delta)=9/16<c_1$. Weiter folgt $\theta_a\ge\beta_a+\delta$ aus
$\cos(x-\delta)-\cos x\le2\sin(\delta/2)=\sigma/2$ bei $x=\theta_a$, wobei $0<\theta_a-\delta<\pi$. Die Schnittlänge ist somit $(\beta+\delta-\theta_a)_+$. Mit den beiden Paritäten erhält man die Formel. Endpunkte ändern die Dichten nicht. Für kleine $a$ gilt

$$
d_{11}(a)=\frac{\sigma}{2\pi}\left(\frac1{\sin\theta}+\frac1{\sin\beta}\right)a+O(a^2)
\approx 1{,}15036144\,a+O(a^2).
$$

Jedes noch so kleine feste $a>0$ in diesem Bereich erzeugt also eine positive Dichte von Fehlerpaaren trotz exakter Einzelraten von je $1/2$. Für $a=1/1024$ ist die Dichte rund $0{,}001123$. In der exakten Gegenrechnung über die Blöcke 0 bis 2047 liegen die Doppelereignisse bei 1076 und 1828, die zusätzlichen stillen Blöcke bei 1077 und 1829. Dies ist eine Beispielstörung ohne Anpassung an Messdaten. Die Dichte pro Modellblock darf nicht mit dem experimentellen Verhältnis $P_{AB}/(P_AP_B)$ verwechselt werden.

## 3. Verdeckter Vorlauf und fehlende eindeutige Fernvergangenheit

Für jeden späteren positiven Start $m$ sind die bei gemeinsamer leerer Bilanz ermittelten Reste nach $n$ Schritten die gebrochenen Anteile des Fensterzuflusses. Bei Beobachtung erst nach einem verdeckten Vorlauf sind sie bereits komplementär. Zwei verschiedene Rücksetzzeitpunkte verlieren ihre unterschiedliche Vorgeschichte nie vollständig. `no_merger` beweist dies für einen ersten Rücksetzpunkt ab Index eins und beliebigen späteren Rücksetzpunkt, je Arm, in den tatsächlichen Zuständen der rekursiven Rechnung. Gleiche Reste würden eine ganzzahlige Zuflussdifferenz zwischen den Rücksetzungen voraussetzen. Das widerspricht der Irrationalität der Fenstersumme. Auch die Schwellenentscheidungen können sich unterscheiden. In Block 7 zählt bei leerem Beginn in Block 5 die Seite A, bei leerem Beginn in Block 6 die Seite B. Beide sind exakte Vergleichsrechnungen im selben Zahlkörper.

Was geschieht, wenn man den Anfang immer weiter vor einen **festen** Beobachtungszeitpunkt verschiebt? Dazu setzen wir die reversible Drehung durch ihre inverse Abbildung fort. Wir lassen die Zähler ab dem jeweils gewählten Zeitpunkt vorwärts laufen. Es wird keine physikalische Rückwärtsdynamik der Zähler vorausgesetzt. Für $j>0$ ist $w_A(-j)=w_B(j)$. Nach leerem Start bei $-m$ mit $m\ge1$ sind unmittelbar vor Block null die Reste

$$
r_A^{[-m]}(0)=\{m+\tfrac12-W_{m+1}\},\qquad
r_B^{[-m]}(0)=\{W_{m+1}-\tfrac12\}.
$$

Diese Identität folgt aus $W_1=1/2$ und der Summation der vertauschten Gewichte. Wegen der Irrationalität von $W_{m+1}$ sind beide Reste strikt innen und ihre Summe ist eins. Bei Block null erhält A den Zuwachs genau dann, wenn $\{W_{m+1}\}>1/2$. Beide Möglichkeiten treten mit Dichte $1/2$ in der **Variation des Rücksetzzeitpunkts** auf. Die zwei gleichverteilten Paritätsklassen für $W_{m+1}$ sind um eine halbe Einheit verschoben. Genau eine der beiden Phasenklassen liegt bei festgehaltenem Winkel in der oberen Kreishälfte, abgesehen von endlich vielen Grenzwinkeln.

Damit konvergiert bei $m\to\infty$ weder das Restpaar noch der erste sichtbare Einzelentscheid. Für die Reste folgt dies schon aus dem positiven Besuchsanteil jedes offenen Teilintervalls. Die Vervollständigung einer Cauchyfolge kann diese fehlende Cauchyeigenschaft nicht ersetzen. Eine Verteilung über Rücksetzzeitpunkte wäre eine neue statistische Annahme.

Für die analytische Fortsetzung schließt sich ein weiterer Test an. Die gesamte A-Summe vom Index $-m$ bis vor $n\ge1$ ist $m+1/2+W_n-W_{m+1}$. Die irrationalen Anteile können sich nach der Injektivität von $v$ nur bei $n=m+1$ aufheben. Dann bleibt gerade $m+1/2$. Daher wird an keiner der späteren Blockgrenzen ein ganzzahliger Wert getroffen. Komplementarität ist somit auch mit einer nichtkonvergierenden Auswahl des sichtbaren Anfangsrests vereinbar.

## 4. Welche Zeitinformation ist unverzichtbar?

Schreibe $g(\varphi)=[\cos^2(\varphi-\theta)+\cos^2\varphi-25/16]/(3\sigma/4)$. Aus der bewiesenen Endpunktformel folgt für die Bahn $W_n=n/2+g(n\theta)$, einschließlich $n=0$. Daher gilt

$$
w_A(\varphi)=\tfrac12+g(\varphi+\theta)-g(\varphi).
$$

Die Formel gilt durch die trigonometrische Identität für alle Winkel. Ein Anfangsrest addiert eine Konstante modulo eins. Für die A-Seite ist somit $r_A(n)-g(n\theta)$ modulo eins eine exakte Halbperiodenfolge mit frei bleibender Integrationskonstante. Für B kehrt sich das Vorzeichen von $g$ um. Die endlichen Versionen sind in `PortWindows` und `ParityHit` bewiesen.

Es gibt keine stetige Funktion allein der aktuellen Portphase in den Restkreis, welche die leere Rechnung für alle Zeiten liefert. Wäre $R$ eine solche Funktion, so wäre $\exp(2\pi i[R(\varphi)-g(\varphi)])$ stetig und entlang der Bahn abwechselnd $+1,-1$. Beide Paritätsteilfolgen sind dicht. Die stetige Funktion müsste überall beide Werte haben. Sogar eine messbare Lösung der Rekursionsgleichung **fast überall auf dem ganzen Kreis** ist ausgeschlossen. Nach zweimaligem Schritt wäre dieselbe Einheitsfunktion invariant unter der irrationalen Drehung um $2\theta$. Jeder Fourierkoeffizient mit Index $k\ne0$ müsste wegen $e^{2ik\theta}\ne1$ verschwinden. Die dann fast überall konstante Funktion kann beim einfachen Schritt nicht das Vorzeichen wechseln. Der messbare Ausschluss gilt ausdrücklich für die Gleichung fast überall, eine beliebige unstetige Belegung einer einzelnen abzählbaren Bahn bleibt möglich.

Diese Rechnung erklärt die mathematische Funktion der zusätzlich untersuchten elastischen Paarbahn. Sie liefert genau die fehlende Paritätsinformation. Die Synchronität und die Zuordnung eines Anfangspunkts bleiben gesonderte Voraussetzungen.
