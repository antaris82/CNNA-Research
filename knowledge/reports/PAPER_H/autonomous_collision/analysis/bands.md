# Zwei positive Moden am festen Kontakt

**CNNA · analytische Vergleichsrechnung für D2, F und H mit Anschluss an CL-294 · 21. Dezember 2026**

Ein einmal festgelegter Kontakt zweier gekoppelter Leitungen kann einen ankommenden Impuls reflektieren, das zweite Paket in Bewegung setzen und beide Vergleichsuhren verändern. Die **relative** Geschwindigkeit kehrt sich bei der Streuung exakt um. Trotzdem stimmen die Summen der spektralen Impulse und Energien vor und nach dem Stoß im selben Gitterrahmen im Allgemeinen nicht überein. Diese Unterscheidung ist für die Deutung als kinetische Energie entscheidend.

Die Aussagen dieses Textes folgen aus der angegebenen Schaltung durch analytische Rechnung. Die Ebenenwellen dienen der Herleitung. Abschnitt 4 konstruiert normalisierbare Pakete. Abschnitt 8 behandelt die davon getrennten numerischen Kontrollen.

## 1. Träger und dynamische Annahme

Für beide Anregungen verwenden wir den zuvor untersuchten Schritt aus [Uhren und Bewegung](https://github.com/antaris82/CNNA-Research/blob/4cab064a4f38e98a6d171d4e042125f934fd6088/knowledge/reports/PAPER_H/relational_motion/CLOCK_MOTION.md). Mit $P_i\ge2$, $\lambda_i=(P_i-1)/P_i^3$, $a_i=1-8\lambda_i(1-\lambda_i)$ und $m_i=\sqrt{1-a_i^2}$ ist der Zellrotor

$$
C_i=\begin{pmatrix}a_i&-m_i\\m_i&a_i\end{pmatrix}.
$$

Auf ihm folgt die Verschiebung der ersten Komponente nach rechts und der zweiten nach links. Das positive Band hat

$$
\omega_i(k)=\arccos(a_i\cos k),\quad 0<\omega_i<\pi,\qquad
E_i=\sin\omega_i,\quad p_i=a_i\sin k,\quad
v_i=\partial_k\omega_i=p_i/E_i,\quad T_i=m_i/E_i.
$$

$T_i$ ist die Phasenantwort der früheren Nachbardrehung. Ein physisch eingebauter zusätzlicher Uhrmechanismus bleibt zu konstruieren.

**Zusatzwahl.** Wir verwenden eine gemeinsame Amplitude für die beiden Adressen $x,y$ mit vier Richtungskomponenten $RR,RL,LR,LL$. Diese Produktstruktur erlaubt Korrelationen zwischen beiden Adressen. Sie ist eine zusätzliche Modellwahl gegenüber einer direkten Summe zweier Einzelzustände. Für gleiche Parität setzen wir $c=(x+y)/2\in\mathbb Z$ und $j=(y-x)/2\in\mathbb Z$. Wir wählen den Ordnungssektor $j\ge1$ und die quadratsummierbaren Amplituden auf diesem Halbgitter. Die folgenden Gatter sind reell. Komplexe Größen können durch zwei reelle Quadraturen dargestellt werden.

In jedem Schritt wirkt zuerst $C_1\otimes C_2$ an jeder Adresse. Dann gelten die folgenden Verschiebungen.

| Kanal nach der Drehung | Kanal und Adresse im nächsten Schritt |
|---|---|
| $RR$ | $RR$ bei $(c+1,j)$ |
| $LL$ | $LL$ bei $(c-1,j)$ |
| $LR$ | $LR$ bei $(c,j+1)$ |
| $RL$ mit $j>1$ | $RL$ bei $(c,j-1)$ |
| $RL$ mit $j=1$ | $\rho\,LR$ bei $(c,1)$, einmal fest gewähltes $\rho\in\{-1,1\}$ |

Alle Zielkanäle haben genau einen Vorgänger. Die Verschiebung ist eine vorzeichenbehaftete Permutation, also zusammen mit der Drehung umkehrbar und normerhaltend. Es gibt keinen extern geschalteten Eingriffszeitpunkt. Ein besetzter innerer Rand löst die Umleitung aus. Mit dem freien Produkt auf dem ganzen Gitter existiert eine unmittelbare Gegenkontrolle ohne Umleitung und damit ohne Stoß.

**Was hier gewählt wurde.** Der Ordnungssektor und die Undurchlässigkeit seines Randes sind vorgegeben. Die Streugeschwindigkeiten und der Vergleich der Uhrengänge werden daraus berechnet. Die Koordinaten, die Kontaktregel und ihre physikalische Auswahl aus einem übergeordneten Ω-Gesetz bleiben offen. Die Kontaktregel ist lokal in den gewählten Gitterkoordinaten. Eine räumliche Lokalität im unkodierten Ω ist damit noch nicht gezeigt.

## 2. Der zweite Ausgang aus den Phasen

Im Inneren hat eine freie Produktmode die Form

$$
e^{iKc+i\ell j-iWn}\,u_1\otimes u_2,\qquad
K=k_1+k_2,\quad \ell=k_2-k_1,\quad W=\omega_1+\omega_2 .
$$

Die zeitunabhängige Randregel ist invariant unter Verschiebungen von $c$. Wir suchen Lösungen mit demselben $K$ und $W$ modulo $2\pi$. Im positiven Band ist $0<W<2\pi$, also liegt $W$ eindeutig fest. Die Erhaltung dieser Phasen wird unten direkt durch eine Lösung der Bewegungsgleichung nachgewiesen.

Schreibe $k_1=k$, $k_2=K-k$ und $F(k)=\omega_1(k)+\omega_2(K-k)$. Wegen der strikten Monotonie von $z/\sqrt{1+z^2}$ in $z=p/m$ hat

$$
F'(k)=v_1-v_2
$$

das Vorzeichen von

$$
(A+B\cos K)\sin k-B\sin K\cos k,\qquad A=a_1/m_1,\quad B=a_2/m_2 .
$$

Für $A+B e^{iK}\ne0$ wächst $F$ daher von $\phi=\arg(A+B e^{iK})$ bis $\phi+\pi$ streng und fällt auf dem anderen Halbkreis streng. Zu jedem Eingang mit $v_1>v_2$ gibt es genau einen weiteren Ausgang im positiven Band mit $F(k')=F(k)$ und $v_1'<v_2'$. Die Umkehrabbildung ist dieselbe Konstruktion. Mitlaufende Eingänge an den Extrema haben keinen getrennten zweiten Zweig. Im Ausnahmefall $A=B,\ K=\pi$ modulo $2\pi$ gilt $F\equiv\pi$ und $v_1=v_2$ für jede Zuordnung. Dieser Fall liefert keine anlaufende Begegnung.

Für gleiche Breiten ist der zweite Ausgang wegen der Symmetrie $k_1'=k_2,\ k_2'=k_1$. Für unterschiedliche Breiten ist die einfache Vertauschung im Allgemeinen unzulässig.

## 3. Gemeinsame Reflexion und exakte Randlösung

Wähle die Vertreter der Winkel so, dass $k_1+k_2=k_1'+k_2'$ exakt gilt. Schreibe

$$
k_1=\theta_1+d,\quad k_1'=\theta_1-d,\quad
k_2=\theta_2-d,\quad k_2'=\theta_2+d,
$$

und entsprechend für die Frequenzen mit Mittelwerten $\Omega_i$ und entgegengesetzten Halbdifferenzen $\varepsilon,-\varepsilon$. Für den zweiten Zweig ist $\sin d\ne0$. Es gilt $|\varepsilon|<\pi/2$. Subtraktion der beiden Cosinusgleichungen liefert

$$
\sin\Omega_i\,\sin\varepsilon=a_i\sin\theta_i\,\sin d.
$$

Damit folgt **für beide Teilnehmer derselbe Faktor**

$$
\frac{p_i+p_i'}{E_i+E_i'}=q,\qquad
q=\frac{\cos d\,\sin\varepsilon}{\sin d\,\cos\varepsilon}.
$$

Die linke Seite ist ein gewichtetes Mittel zweier Geschwindigkeiten mit Betrag kleiner als eins. Mit $\eta_i=\operatorname{artanh}v_i$, $Q=\operatorname{artanh}q$ und $(E_i,p_i)=m_i(\cosh\eta_i,\sinh\eta_i)$ folgt

$$
\eta_i'=2Q-\eta_i,\qquad
\eta_1'-\eta_2'=-(\eta_1-\eta_2).
$$

Somit wechselt die relative Geschwindigkeit $(v_1-v_2)/(1-v_1v_2)$ exakt das Vorzeichen. Der relative Takt $T_1T_2/(1-v_1v_2)$ bleibt gleich. Die beiden einzelnen $T_i$ können sich dabei ändern. Die Umkehr der Differenz folgt aus der Dispersion und den beiden Phasenbedingungen.

**Randgleichung.** Wähle die normierten positiven Eigenvektoren

$$
u_i=(r_i,i e^{ik_i}s_i),\qquad r_i=\sqrt{(1+v_i)/2},\qquad s_i=\sqrt{(1-v_i)/2}.
$$

Die Gleichung für den auslaufenden Kanal $LR$ bei $j=1$ ist die einzige Abweichung vom freien Schritt. Für $z=u_1\otimes u_2$ ist die Komponente $RL$ direkt nach der Drehung $e^{-i(W+\ell)}z_{RL}$. Die fehlende Randgleichung reduziert sich damit nach Entfernen eines gemeinsamen Phasenfaktors auf den Rest

$$
D=e^{i\ell}z_{LR}-\rho z_{RL}=i e^{ik_2}(s_1 r_2-\rho r_1s_2).
$$

Eine einlaufende Mode und die zweite Mode mit Amplitudenverhältnis $\mathcal R=-D/D'$ erfüllen den Rand exakt. Für $\delta=\eta_1-\eta_2$ gilt

$$
|D|^2=\frac{\cosh\delta-\rho}{2\cosh\eta_1\cosh\eta_2},\qquad
|v_1-v_2|=\frac{|\sinh\delta|}{\cosh\eta_1\cosh\eta_2}.
$$

Bei getrennter Relativbewegung ist der Nenner $D'$ von $\mathcal R$ daher von null verschieden. Die Umkehr von $\delta$ beweist

$$
|\mathcal R|^2=\frac{|v_1-v_2|}{|v_1'-v_2'|}.
$$

Dieses Verhältnis ist der Faktor für die Umrechnung des Flusses. Ein Wert oberhalb eins verletzt die Normerhaltung nicht.

## 4. Normalisierbare Pakete und freie Weiterbewegung

Die Variablen $K,\ell$ sind die Fourierkoordinaten des gewählten Paritätssektors. Lokal gilt $k_1=(K-\ell)/2,\ k_2=(K+\ell)/2$. Wähle eine glatte kompakt getragene Amplitude $f(K,\ell)$ innerhalb einer offenen Karte, in der beide Zweige getrennt und eindeutig sind. Wir verlangen, dass die Beträge der beiden Geschwindigkeitsdifferenzen auf dem Träger mindestens $\nu>0$ betragen. Für feste $K$ gilt

$$
\partial_\ell W=(v_2-v_1)/2,\qquad
J=\left|\frac{\partial\ell'}{\partial\ell}\right|
=\frac{|v_1-v_2|}{|v_1'-v_2'|}=|\mathcal R|^2.
$$

Die Superposition der Randlösungen aus Abschnitt 3 besteht auf dem Halbgitter exakt aus der Einschränkung zweier freier Pakete. Das einlaufende Paket hat Fourieramplitude $f$ und das auslaufende Paket in seinen eigenen Variablen $f'=\mathcal R f/J$ am zugeordneten Punkt $(K,\ell')$. Beide werden mit dem Maß $dK\,d\ell/(2\pi)^2$ in ihren jeweiligen Variablen transformiert. Der Variablenwechsel ergibt $\int |f'|^2=\int |f|^2$. Diese Aussage benutzt getrennte freie Zustände auf dem ganzen Gitter.

**Abschätzung der unerwünschten Anteile.** Bei $n=N>0$ hat das einlaufende Integral für $j\ge1$ die Phasenableitung $j-N\partial_\ell W\ge j+\nu N/2$. Dasselbe gilt für den auslaufenden Beitrag bei $n=-N$. Fasse Spinor und Amplitude in $g$ zusammen und verwende jeweils die eigene Wellenzahl. Partielle Integration bei festem $K$ begrenzt die Norm des Integrals in $\ell$ durch

$$
\frac{\|\partial_\ell g\|_1+(2/\nu)\|\partial_\ell^2 W\|_\infty\|g\|_1}{j+\nu N/2},
$$

wobei die Normen in $\ell$ mit dem normierten Maß genommen werden und die Ableitungen auf dem Träger beschränkt sind. Die Randterme verschwinden durch kompakten Träger. Ist $C$ eine gemeinsame obere Schranke der Zähler, so ergibt die Fourier-Normgleichheit in $c$ und Summation über $j\ge1$ für diesen Anteil eine **quadrierte** Norm von höchstens $2C^2/(\nu N)$. Die jeweils erwünschte Komponente verliert auf $j\le0$ ebenfalls eine gegen null gehende Norm, wie dieselbe Rechnung mit umgekehrten Vorzeichen zeigt.

Folglich nähert sich die exakte Lösung in Norm für $n\to-\infty$ dem einlaufenden und für $n\to+\infty$ dem auslaufenden freien Paket. Wer bei $-N$ nur das eingeschränkte einlaufende Paket startet, erhält nach $2N$ Schritten höchstens die Summe der beiden unerwünschten Normanteile als Fehler gegenüber dem eingeschränkten Ausgangspaket. Die umkehrbare Zeitentwicklung vergrößert den anfänglichen Fehler nicht. Dieses Argument belegt die Streuung für die genannten eingehenden Zustände. Eine Vollständigkeit sämtlicher Streu- und Randzustände wird nicht benötigt.

In den freien Paketen liefern $i\partial_{k_i}$ und die Phasenfaktoren die Bahnsteigungen $v_i$. Bei einem Bandträger, auf dem $|v_i-v_i^*|\le\sigma$, ist für ein normiertes glattes freies Paket $\psi$ der Ausdruck $\|(x_i/n-v_i^*)\psi_n\|$ höchstens $\sigma+\|x_i\psi_0\|/|n|$. Dies folgt durch Produktableitung mit $x_1=c-j,\ x_2=c+j$. Für die gestreute Lösung lassen sich so die Wahrscheinlichkeiten außerhalb eines Geschwindigkeitsfensters über beschränkte Ortsprojektionen vergleichen. Keine dieser Schranken garantiert eine beschränkte Paketbreite auf beliebig lange Zeit.

## 5. Der Unterschied zum elastischen Stoß im festen Gitterrahmen

Bezeichne die Summen der spektralen Größen mit $S_E,S_p$. Weil jede Mode ihre Schale $E_i^2-p_i^2=m_i^2$ behält, ergibt die Gleichung für $q$

$$
\Delta E_i=q\,\Delta p_i,\qquad
(S_E')^2-(S_p')^2=S_E^2-S_p^2.
$$

Die zweite Identität folgt auch direkt aus der unveränderten relativen Rapidität bis auf Vorzeichen. Für die Schwerpunkt-Rapidität $Y=\operatorname{artanh}(S_p/S_E)$ und die entsprechende auslaufende Größe $Y'$ gilt $Y'=2Q-Y$. Der gewöhnliche nichttriviale elastische Ausgang unter Erhaltung beider Summen hätte $\eta_i^{\rm el}=2Y-\eta_i$. Die exakte Abweichung ist daher ein **gemeinsamer** Rapiditätsversatz

$$
\eta_i'-\eta_i^{\rm el}=Y'-Y
=2\operatorname{artanh}\frac{S_p'-S_p}{S_E'+S_E}.
$$

Ein unabhängiger dritter Beobachter kann diese Verschiebung grundsätzlich feststellen. Ein nachträglicher Wechsel des Bezugssystems für beide Ausgänge würde die Bilanz im ursprünglichen Labor nicht erklären.

**Strikte Sperre.** Erhaltung von $S_p$ würde auch $S_E$ erhalten. Betrachte $z_i=a_i e^{ik_i}=\cos\omega_i+i p_i$. Ihr Produkt ist durch $K$ fixiert. Der Realteil ihrer Summe ist $S_E\cot(W/2)$ und der Imaginärteil $S_p$. Bei Erhaltung beider Summen wäre das ungeordnete Wurzelpaar des Polynoms $z^2-(z_1+z_2)z+z_1z_2$ fest. Für $a_1\ne a_2$ ordnen die verschiedenen Beträge die Wurzeln eindeutig zu. Damit bliebe jede Mode unverändert. Für $a_1=a_2$ ist zusätzlich Vertauschung möglich.

Bei ungleichen Breiten und getrennten Zweigen ist also $\Delta S_p\ne0$. Ausnahmsweise bleibt $S_E$ allein konstant, genau wenn $q=0$. Dann ist entweder $\cos d=0$, was $W=\pi$ erzwingt, oder $\sin\varepsilon=0$, was die beiden Wellenzahlen umkehrt und $K=0$ oder $\pi$ modulo $2\pi$ erzwingt. Umgekehrt ist für $W=\pi$ der um $\pi$ verschobene Zweig die zweite Lösung. Bei $K=0$ oder $\pi$ ist es die Richtungsumkehr.

Diese Sperre gilt unter den beiden auf dem Produktgitter erhaltenen Phasen, festen Breiten und genau zwei positiven asymptotischen Moden. Sie schließt zusätzliche Abstrahlung, innere Anregungen oder andere autonome Schritte nicht aus. Das exakt erhaltene Normquadrat der gemeinsamen Amplitude ist eine weitere, von $S_E$ verschiedene Größe.

## 6. Kontrollierter Übergang

Sei $W\le\pi/2$. Dann gilt für die Hauptwerte $|k_i|\le\omega_i$, ebenso nach dem Stoß. Die erhaltenen Wellenzahlsummen sind in diesem Bereich als reelle Zahlen gleich. Also $|d|\le\min(\Omega_1,\Omega_2)\le W/2$ und $|\varepsilon|\le |d|$ wegen $|\partial_k\omega_i|\le1$. Addition der Cosinusgleichungen ergibt

$$
\Delta S_p=2\tan d\cos\varepsilon(\cos\Omega_2-\cos\Omega_1),\qquad
\Delta S_E=2\sin\varepsilon(\cos\Omega_2-\cos\Omega_1).
$$

Mit $|\cos\Omega_2-\cos\Omega_1|\le W(W-2|d|)/2$ und $|d|(W-2|d|)\le W^2/8$ folgt

$$
|\Delta S_E|\le W^3/8,\qquad
|\Delta S_p|\le W^3/(8\cos(W/2)).
$$

Da $S_E+S_E'\ge4W/\pi$ ist der gemeinsame Versatz im Betrag höchstens $2\operatorname{artanh}(\pi W^2/(32\cos(W/2)))$. Auch die Abweichungen bei $v_i=\tanh\eta_i$ und $T_i=1/\cosh\eta_i$ gegenüber dem elastischen Vergleich sind daher gleichmäßig $O(W^2)$. Hier sind die Eingangsgrößen des Vergleichs die spektralen Größen desselben Gitterzustands.

## 7. Gegenproben und Messbedeutung

Für $k_1=0{,}5,\ k_2=0$ und $P_1=16,\ P_2=8$ ergibt sich $W\approx1{,}019847$.

| Größe | Eingang 1 | Eingang 2 | Ausgang 1 | Ausgang 2 |
|---|---:|---:|---:|---:|
| $k$ | 0,500000 | 0 | −0,113098 | 0,613098 |
| $\omega$ | 0,551067 | 0,468780 | 0,266843 | 0,753004 |
| $v$ | 0,888912 | 0 | −0,415501 | 0,750664 |
| $T$ | 0,458078 | 1 | 0,909593 | 0,660684 |
| $E$ | 0,523597 | 0,451798 | 0,263687 | 0,683833 |

Der Geber kehrt seine Bewegung um. Die Zweigphase des Ziels steigt um rund $0{,}284224$ und sein modales Vergleichsmaß $T_2$ sinkt. Die Werte sind zentrale Modenwerte, denen man sich durch Konzentration des Fourierträgers nähern kann. Der spektrale Energieverlust des Gebers übersteigt den Gewinn des Ziels um rund $0{,}027874$. Bei vertauschten Breiten $P_1=8,\ P_2=16$ wächst die spektrale Energiesumme dagegen um rund $0{,}019749$. Der Unterschied hat kein allgemeines Vorzeichen.

| Verfeinerungsfaktor $s$ | $\Delta S_E$ | $\Delta S_p$ | gemeinsamer Rapiditätsversatz |
|---:|---:|---:|---:|
| 1 | −0,02787360 | −0,06166438 | −0,06415835 |
| 2 | −0,00399202 | −0,00847647 | −0,01654451 |
| 4 | −0,00052304 | −0,00110403 | −0,00422206 |
| 8 | −0,00006659 | −0,00014064 | −0,00106790 |
| 16 | −0,00000839 | −0,00001774 | −0,00026863 |

Hier werden beide Breiten mit $s$ multipliziert und $k_1$ durch $s$ dividiert. Die Tabelle kontrolliert die Abschätzung aus Abschnitt 6. Diese Skalierung ist eine getroffene Wahl.

**Ablesegrenze durch Parität.** Die Tabelle enthält die Einzelmodenwerte der Phasenantwort. Die frühere Nachbardrehung auf nur einem der beiden Teilnehmer wechselt beim Verschieben um eine Adresse die relative Parität. Ihr Generator hat nach Einbettung des hier gewählten gleichparitätigen Sektors in das volle Gitter dort für sich allein Erwartungswert null. Wer die Uhren in genau dieser Schaltung realisieren möchte, muss diese Grenze beachten.

Ein auf beiden Richtungsports derselben Zelle zugängliches Vergleichssignal ist $2\langle R_i,L_i\rangle$ mit Summation über die Adresse und die Richtungsbelegung des Partners. Die beiden Quadraturen folgen aus Summen- und Differenzablesungen mit relativen Phasen null und $\pi/2$. Auf dem freien Produktspinor ist der Wert $i T_i e^{ik_i}$. Beim getrennten normierten Paket erhält man im Grenzfall der freien Bewegung $i\langle T_i e^{ik_i}\rangle$ durch Fourierorthogonalität und die Normschranke aus Abschnitt 4. Für einen Träger $|k_i-k_i^*|\le h_i$ gilt durch Projektion auf die Mittelrichtung und $1-\cos t\le t^2/2$

$$
0\le \langle T_i\rangle-|\langle T_i e^{ik_i}\rangle|\le h_i^2\langle T_i\rangle/2.
$$

Der Kontrast ist eine lokale Auslesung mit anschließender Summation. Um ihn als fortlaufend gemessene Dauer zu interpretieren, fehlt eine dynamische Uhr.

## 8. Reproduktion und Fehlerkontrolle

Der Lauf von bands.py mit der Python-Standardbibliothek prüft 558 nicht entartete Eingangspaare und beide Vorzeichen des Kontakts, außerdem flache Fasern, Grenzfälle und Verfeinerungen. In 12 130 skalaren Prüfungen war das größte absolute Residuum kleiner als $2{,}3\cdot10^{-13}$. Die Fälle sind rechnerische Kontrollen, keine unabhängigen Messungen.

Ein zweiter Test verwendet ausschließlich die Faser $K=0{,}5$ mit $P_1=16,\ P_2=8$. In der Relativkoordinate ist das Paket durch die Amplitude $\exp(-2h^2/(1-h^2))$ für $|h|<1$ mit $h=(k_1-0{,}5)/0{,}17$ gegeben, sonst null. Die Schwerpunktkoordinate ist in diesem Test delokalisiert. Das analytische Argument in Abschnitt 4 erlaubt zusätzlich eine glatte Lokalisierung in $K$.

Die direkte Iteration startet mit dem diskretisierten einlaufenden Paket zum Zeitpunkt $-N$ auf $1\le j\le3N$ und benutzt $2N$ freie Drehungen mit der festen Randregel. Der vorhergesagte Ausgang geht ausschließlich in den nachträglichen Vergleich ein. Auf $1\le j\le N$ reicht das Anfangsfenster wegen der Schrittweite eins. Für diese inneren Zellen begrenzt die Summe der gemessenen frühen und späten unerwünschten Normanteile den Fehler. Für die übrigen Zellen verwendet der Test die Summe der Normen beider Endprofile dort. Alle angezeigten Abweichungen sind durch die Eingangsnorm dividiert.

| $2N$ | $\rho$ | Quadraturpunkte | relative Abweichung in der Zustandsnorm |
|---:|---:|---:|---:|
| 192 | +1 | 383 | 0,01589725 |
| 384 | +1 | 383 | 0,00225607 |
| 768 | +1 | 383 | 0,00016682 |
| 768 | −1 | 383 | 0,00016614 |
| 768 | +1 | 767 | 0,00016682 |

Die erste geforderte Genauigkeit von $10^{-3}$ wurde nach 384 Schritten verfehlt. Bei 768 Schritten wird sie für beide Vorzeichen erreicht. Die relative Änderung des Normquadrats blieb in diesen fünf Läufen unter $6\cdot10^{-14}$. Der Quadraturvergleich kontrolliert die Zahlen praktisch. Die allgemeine Normkonvergenz beruht auf der analytischen Fehlerrechnung.

**Offene Beweispflicht.** Der nächste Test muss die verwendete Produktkodierung und die Umleitung aus einer gemeinsamen Ω-Kopplung rechtfertigen, die differentielle Zeitantwort im selben bewegten Paket tatsächlich ablesbar machen und den vom Geber abgegebenen Arbeitsbetrag messen. Phasenübertragung, normerhaltende Streuung und eine physikalische Arbeitsbilanz sind getrennt zu prüfen.
