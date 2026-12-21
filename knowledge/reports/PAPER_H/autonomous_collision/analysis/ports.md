# Die gemeinsame Stoßachse und zwei mitlaufende Vergleichsuhren

**Paper F und H · CL-297 bis CL-299.** Diese Rechnung benutzt genau den reflektierenden Schritt aus [bands.md](bands.md). Beide Breiten sind während der gesamten Begegnung fest. Der freie Einlauf, die Kontaktregel und der freie Auslauf gehören zu einer einzigen zeitunabhängigen Schaltung. Eine Veränderung der Gangrate folgt hier aus der Streuung. Die umgekehrte Kausalbehauptung erfordert eine getrennte Intervention.

## 1. Was von der Lorentzkinematik exakt erhalten bleibt

Schreibe $c_i=\cos\omega_i=a_i\cos k_i$, $E_i=\sin\omega_i>0$, $p_i=a_i\sin k_i$, $m_i^2=1-a_i^2>0$. Die reellen Paare $(c_i,E_i)$ bzw. $(c_i,p_i)$ sind die Zeit- bzw. die mit $a_i$ skalierte Raumphase. Der Produkterhalt dieser Paare ist eine Bedingung für die verglichenen Ein- und Auslaufmoden. Er wird in der Streurechnung begründet und in [CollisionPhase.lean](../src/CollisionPhase.lean) als `Match` sichtbar vorausgesetzt. $K=k_1+k_2$, $W=\omega_1+\omega_2$.

Ziehe die Realteile der beiden Produkte voneinander ab. Ohne Wahl eines mitbewegten Bezugssystems folgt

$$
G=E_1E_2-p_1p_2=a_1a_2\cos K-\cos W.
$$

Mit $D=p_1E_2-E_1p_2$ gilt $D^2=G^2-m_1^2m_2^2$. Auf dem Zweig, auf dem die Orientierung nachweislich wechselt, folgt konstruktiv $D'=-D$. In Lean genügt sogar der Beleg $D'\ne D$. Damit bleiben $G$ und das Gangverhältnis $m_1m_2/G$ erhalten, während $D/G$ sein Vorzeichen wechselt. `reflected` benötigt keine globale Entscheidung darüber, ob zwei reelle Größen gleich sind.

## 2. Die exakte Abweichung vom gewöhnlichen elastischen Stoß

Setze $u_i=E_i+p_i$, $l_i=E_i-p_i$, $U=u_1+u_2$, $V=l_1+l_2$. Die Umkehr von $D$ bei festem $G$ und feste individuelle Produkte liefern $u_1'l_2=u_2'l_1$. Somit gilt mit demselben positiven $s$ für beide Moden

$$
u_i'=s\,l_i,\qquad l_i'=u_i/s .
$$

Die Achse dieser Reflexion folgt direkt aus den beiden Gesamtphasen. Setze

$$
Q_\pm=a_1^2+a_2^2-2a_1a_2\cos(W\pm K).
$$

Dann ist $Q_+=u_1^2+u_2^2+2\cos W\,u_1u_2$. Analog gilt die Minusformel mit $l_i$. Für die Minusformel kehrt man beide $p_i$ um. Es folgt

$$
s^2=\frac{Q_+}{Q_-},\qquad
Q_\pm=(a_1-a_2)^2+4a_1a_2\sin^2((W\pm K)/2).
$$

Bei ungleichen Breiten ist der Nenner strikt positiv. Bei gleichen Breiten würde ein verschwindendes $Q_-$ auch $Q_+=0$ erzwingen und damit auf diesem Zweig gleiche Richtungsgewichte beider Teilnehmer und $D=0$. Die positiven Summen erlauben eine von der numerischen Suche nach der zweiten Wellenzahl unabhängige Berechnung. Die Lean-Sätze `identity`, `width_preserved` und `reflection_axis` geben die Polynomformen vor Division und Wurzelziehen.

Für einen Stoß mit additiver Erhaltung von $E,p$ müsste $s=U/V$ sein. Die in `defect` formalisierte Differenz faktorisiert exakt in drei Faktoren.

$$
Q_+V^2-Q_-U^2
=2(1-\cos W)(u_1l_2-u_2l_1)(m_1^2-m_2^2).
$$

Die Abweichung hängt somit von der Skala, der Relativbewegung und der Verschiedenheit beider Massenschalen ab. Im positiven Band gilt $0<W<2\pi$. Bei echtem Anlauf und verschiedenen Massen ist der Unterschied strikt. Der gemeinsame Rapiditätsversatz ist $\log(sV/U)$. Das Ergebnis verlangt keine zusätzliche Abstrahlung. Die gewählten spektralen Größen sind für diese exakt zweikanalige Schaltung keine beiden additiven Ladungen. In [BandLock.lean](../src/BandLock.lean) findet sich die stärkere Sperre schon mit der Gesamtimpulsbedingung allein.

## 3. Messung der Relativbewegung an der gemeinsamen Kontaktkante

Eine Einzelverschiebung wechselt auf dem Produktgitter die relative Parität. Auf einem einzigen Sektor ist das zugehörige lineare Nachbarsignal deshalb null. Für die gemeinsame Anzeige vergleichen wir $RL_j$ mit $LR_{j+1}$, wobei $j=(y-x)/2\ge1$ die halbe Trennung ist. Beide Beiträge liegen auf demselben Sektor. Sie liegen sogar an den beiden Enden derselben nach innen und außen durchlaufenen Kante. Auf einer Produktmode mit Spinoren $(x_i,i e^{ik_i}y_i)$ und Raumphase $e^{iKc+i(k_2-k_1)j}$ tragen beide Ablesungen denselben Phasenfaktor. Das resultierende reelle Paar ist

$$
(X,Y)=(x_1 y_2,y_1 x_2).
$$

Die Anzeige verwendet seine belegte Energie, den gerichteten Überschuss und die Differenz der Summen- und Differenzportenergien. Daraus folgen für die Mode

$$
2E_1E_2(X^2+Y^2)=G,\quad 2E_1E_2(X^2-Y^2)=D,\quad 2E_1E_2(2XY)=m_1m_2.
$$

[PairPorts.lean](../src/PairPorts.lean) beweist dies aus den beiden reellen Eigenproblemen und verknüpft es in `measured_reversal` mit der Phasenerhaltung. Die Fourierzuordnung der Adressen ist der analytische Schritt. Der Gang wird ohne Verwendung der gemessenen Geschwindigkeit abgelesen.

Bei endlichen Paketen ersetzt man Quadrate durch Summen von Betragsquadraten und $2XY$ durch $2\operatorname{Re}\sum_j \overline{RL_j}LR_{j+1}$. Das ungepaarte $LR_1$ geht mit seiner Energie in den Nenner und in die Flussdifferenz ein. Cauchy-Schwarz gibt $J_{\rm rel}^2+T_{\rm rel}^2\le1$. Für die Nennerkontrolle ist positives Gewicht entgegengesetzter Richtungen nötig. Die Differenz zur Eins erfasst auch Bandmischung, relative Phase und die unpaarige Randbelegung.

| Auslesung | Relativstrom | Relativgang | Differenz zu 1 in der Quadratsumme |
|---|---:|---:|---:|
| Zentrale Mode vorher | 0,888912 | 0,458078 | 0 |
| Zentrale Mode nachher | −0,888912 | 0,458078 | 0 |
| Endliches Paket vorher | 0,888690 | 0,458049 | 0,000422 |
| Endliches Paket nachher | −0,888652 | 0,458121 | 0,000422 |

Parameter von `relative.py` sind $P_1=16$, $P_2=8$, $K=0{,}5$, $k_1$ um $0{,}5$, Halbbereich $0{,}045$, $N=768$, Randvorzeichen $+1$. Die Rechnung verwendet eine feste Gesamtwellenzahl, also ein normalisierbares Paket in der Trennung. Für die Normierbarkeit auch in der gemeinsamen Ortskoordinate ist die in [bands.md](bands.md) beschriebene Überlagerung in $K$ erforderlich. Die 558 Vergleiche der Achsenformel mit der zweiten Phasenlösung lieferten einen maximalen absoluten Rest von weniger als $7{,}1\cdot10^{-14}$ in $s l_i-u'_i$.

## 4. Zwei laufende Phasenvergleiche je Teilnehmer

Eine Intensitätsanzeige an einem einzigen Zeitpunkt ist noch keine Uhr. Für jeden Teilnehmer $i$ vergleichen wir zwei unabhängige Paare leicht verschiedener Schaltungen. Auf den beiden Richtungen derselben Zelle wirken die Pauli-Matrizen $\sigma_x$ und $\sigma_y$. Sie messen die zwei Quadraturen der Interferenz beider interner Portamplituden. Für $B=\sigma_x^{(i)}$ bzw. $\sigma_y^{(i)}$ laufen ab der Präparation stets dieselben beiden autonomen Schritte

$$
U_\pm=e^{\mp i\varepsilon B}U,\qquad
L_B(n)=-\frac{\operatorname{Im}\langle U_-^n\psi,U_+^n\psi\rangle}{2\varepsilon}.
$$

Hier enthält $U$ bereits die Kontaktregel. Die vier Paare und die ursprüngliche Leitung können als unabhängige Blöcke eines konstanten größeren Schrittes realisiert werden. Das erfordert zusätzliche kohärente Vergleichskanäle. Die Intensitätsdifferenz der Ports mit Vierteldrehung liest den Imaginärteil aus. Weder Kontaktzeit noch Ausgangsimpuls gehen in die Vergleichsschritte ein. Die Simulation bestimmt Anzeigen an verschiedenen Endpunkten aus derselben Präparation. Rückwirkungsfreie sukzessive Auslesung an einem einzigen Exemplar wird nicht vorausgesetzt.

Die Produktregel bei $\varepsilon=0$ liefert die Summe der Heisenberg-Anzeigen $b_t=\langle U^t\psi,B U^t\psi\rangle$ für $1\le t\le n$. Beim dreimaligen Ableiten der Überlappung sind die Summen der Multinomialkoeffizienten höchstens $(2n)^3$, da alle Gatter und Potenzen von $B$ Norm eins haben. Der Imaginärteil ist ungerade. Für normierte Daten folgt damit

$$
\left|L_B(n)-\sum_{t=1}^n b_t\right|\le \frac23 n^3\varepsilon^2 .
$$

Im Fenster $[r,n]$ bilden wir aus den beiden Differenzen $L_B(n)-L_B(r)$ den euklidischen Betrag und teilen durch $n-r$. Der Fehler zum Betrag der mittleren Quadraturen ist höchstens $2\sqrt{2}(n^3+r^3)\varepsilon^2/(3(n-r))$. In einem freien, schmalbandigen positiven Zweig ist die Quadratur einer einzelnen Mode $T_i(-\sin k_i,\cos k_i)$. Die mittlere Anzeige weicht bei Halbbereich $h_i$ vom gemittelten $T_i$ um höchstens $h_i^2\langle T_i\rangle/2$ ab, zuzüglich des Vergleichsfehlers und eventueller Reste anderer Zweige. Eine Änderung des Zustands um Norm $\delta$ bei zwei normierten Zuständen ändert jede Erwartung um höchstens $2\delta$. Die getrennte Beschränkung der Fenster auf Ein- und Auslauf ist wesentlich. Ein anhaltender Phasenwechsel kann beide Komponenten bei Mittelung über die ganze Geschichte teilweise aufheben.

**Numerik auf dem durchgehend gekoppelten System.** `ramsey.py` berechnet vier Paare plus ungestörten Vergleich, Randvorzeichen $+1$, $N=768$, $\varepsilon=10^{-6}$ und 511 Stützstellen. Der Anfangszustand wird bei $j=2N$ abgeschnitten und normiert. Die äußere Kante bei $4N+4$ bleibt unerreichbar. Die Ortsgeschwindigkeiten stammen aus den vier Schubenergien, mit Nulldistanz für den reflektierten Anteil im Kontaktschritt. Das sind in der festen $K$-Faser Ströme und keine absoluten Schwerpunktpositionen.

| Schritte | Strom 1 | Strom 2 | Gang 1 | Gang 2 |
|---|---:|---:|---:|---:|
| 0–384 | 0,888778 | 0,000002 | 0,458201 | 0,999619 |
| 1152–1536 | −0,414919 | 0,750606 | 0,909265 | 0,660684 |
| 0–1536 | 0,235550 | 0,376098 | 0,656321 | 0,792227 |

Die größte Abweichung einer kumulierten Quadratur je Schritt zur direkt summierten Erwartung lag in diesem Lauf unter $7{,}2\cdot10^{-7}$. Das ist eine Kontrolle der Messvorschrift. Die Abweichung der gemessenen Gangraten von den zentralen Modenwerten enthält zusätzlich die Paketbreite und die endliche Zeit.

**Wesentliche Grenze.** Der Betrag einer Summe ist im Allgemeinen kleiner als die Summe der Beträge. Die letzte Tabellenzeile zeigt, dass diese Uhr über einen Stoß kein additives Eigenzeitfunktional liefert. Eine Ablesung in mehreren Teilfenstern mit lokaler Quadraturreferenz kann näher an ein solches Funktional heranführen. Eine intrinsische Referenz, eine kontrollierte Umsetzung auf Ω und eine physikalische Kalibrierung stehen aus.
