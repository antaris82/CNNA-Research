# Taktversatz und Schwerpunkt des Kontaktumsatzes

**Unabhängige Gegenrechnung zu delay.py, 21. Dezember 2026.** Vorzeichen und Gewicht der Formel in shift_factor stimmen unter den folgenden Voraussetzungen. Die Formel betrifft das volle Zeitfenster eines glatten Streupakets. Der Code prüft eine endliche Näherung.

## Welches Signal wird verschoben?

Für festes $K=0{,}5$ sei $k=k_1,\ k_2=K-k,\ \ell=K-2k$ und $W=\omega_1(k)+\omega_2(K-k)$. Auf dem Träger des einlaufenden Pakets gilt $s=W'(k)=v_1-v_2>0$. Der zweite Zweig hat $s'=v_1'-v_2'<0$. Die Shiftphase im Eingang lautet $+i\Delta\omega_1(k)$. Ein positiver Wert von $\Delta$ stellt die erste freie Entwicklung zurück. Das freie einlaufende Paket hat im Mittel einen größeren Abstand zum Kontakt.

Die umgelenkte Intensität im Schritt $t$ ist genau die Belegung des Kanals $LR$ bei $j=1$ unmittelbar **nach** dem Schritt, da dieser Kanal nur durch die Randumleitung gefüllt wird. Für das exakte Streupaket ist seine Amplitude bis auf konstante Normierung

$$
A_t(\Delta)=\int f(k)B(k)e^{i\Delta\omega_1(k)}e^{-i(t-N)W(k)}\,dk,\qquad
B=e^{i\ell}z_{LR}+\mathcal R e^{i\ell'}z_{LR}'.
$$

Mit $u=W(k)$ ist das Fourierprofil $g(u)=f(k)B(k)/s(k)$. Auf dem glatten, von mitlaufenden Moden getrennten Träger liefert der Fourieroperator $-i\,\partial_u$ das Gewicht $t-N$. Parseval und die Produktableitung von $g e^{i\Delta\omega_1}$ ergeben daher für den Schwerpunkt $\bar t=\sum_t t|A_t|^2/\sum_t|A_t|^2$

$$
\bar t(\Delta)-\bar t(0)
=\Delta\frac{\int w(k)\,v_1(k)/s(k)\,dk}{\int w(k)\,dk},
\qquad w=|f|^2\frac{|B|^2}{s}.
$$

Zwei Faktoren $1/s$ kommen aus der quadrierten Fourieramplitude. Der Rückwechsel $du=s\,dk$ hebt einen auf. Die Phase von $B$ kann die Grundzeit verschieben. Sie fällt in der Differenz heraus. Der Eingang ist hier $f=\exp[-2h^2/(1-h^2)]$ mit $h=(k-0{,}5)/0{,}07$ für $|h|<1$, sonst null.

## Gegenrechnung ohne reflektierte Mode

Setze $L=e^{i\ell}z_{LR}$, $R=z_{RL}$, $\mathcal R=-(L-\rho R)/(L'-\rho R')$ für $\rho=\pm1$. Dann ist $B=\rho(RL'-LR')/(L'-\rho R')$. Mit $\eta_i=\operatorname{artanh}v_i$, $\delta=\eta_1-\eta_2>0$ und $H=\cosh\eta_1\cosh\eta_2$ gilt

$$
(L,R)=\frac{i e^{ik_2}}{2\sqrt H}(e^{-\delta/2},e^{\delta/2}).
$$

Die exakte Umkehr $\delta'=-\delta$ gibt $|RL'-LR'|^2=\sinh^2\delta/(4HH')$ und $|L'-\rho R'|^2=(\cosh\delta-\rho)/(2H')$. Damit ist

$$
\frac{|B|^2}{s}=\frac{\cosh\delta+\rho}{2\sinh\delta}.
$$

Diese Fassung verwendet ausschließlich die ankommenden Geschwindigkeiten. Die unabhängige Quadratur mit $h=i/4000$ für $-3999\le i\le3999$ stimmt bei allen sechs Faktoren für $\Delta$ bis auf $2\cdot10^{-14}$ mit shift_factor bei 2 047 Punkten überein. Das ist eine numerische Vergleichsgenauigkeit ohne zertifizierte Rundungsschranke.

| Breiten | $\rho$ | Faktor | $\bar t(192)-\bar t(0)$ |
|---|---:|---:|---:|
| 16, 8 | +1 | 1,003752157 | 192,720414 |
| 16, 8 | −1 | 1,000620446 | 192,119126 |
| 8, 8 | +1 | 1,007985462 | 193,533209 |
| 8, 8 | −1 | 1,000452472 | 192,086875 |
| 8, 16 | +1 | 1,029139857 | 197,594853 |
| 8, 16 | −1 | 1,002727340 | 192,523649 |

## Räumlicher Schwerpunkt und verbleibende Grenzen

Für die freien Profile gilt $j=i\partial_\ell$. Aus $\partial_\ell\omega_1=-v_1/2$ und $d\ell/d\ell'=s'/s$ folgt bei derselben Beobachtungszeit

$$
\Delta\langle j\rangle_{\rm ein}=\frac{\Delta}{2}\langle v_1\rangle_f,\qquad
\Delta\langle j\rangle_{\rm aus}=\frac{\Delta}{2}\langle v_1 s'/s\rangle_f.
$$

Die Mittelwerte verwenden das normierte Gewicht $|f|^2 dk$. Die Flussnormierung der Reflexion überträgt dieses Gewicht in den freien Ausgang. Die Vorzeichen entsprechen größerem Anfangsabstand und kleinerem Endabstand bei positiver Verzögerung. Mit separater Bisektion des zweiten Zweigs und 7 999 Quadraturpunkten folgen als Bandmittel

| Breiten | $\langle v_1\rangle_f$ | $\langle v_2\rangle_f$ | $\langle v_1'\rangle_f$ | $\langle v_2'\rangle_f$ | Versatz von $j$ je $\Delta$, ein / aus |
|---|---:|---:|---:|---:|---:|
| 16, 8 | 0,888598 | 0 | −0,414105 | 0,750528 | +0,444299 / −0,582470 |
| 8, 8 | 0,687088 | 0 | 0 | 0,687088 | +0,343544 / −0,343544 |
| 8, 16 | 0,687088 | 0 | 0,280417 | 0,810699 | +0,343544 / −0,265600 |

Die zweite Eingangsbewegung mittelt sich durch die Symmetrie des Bandgewichts auf null. Das Verhältnis der gemittelten Geschwindigkeiten würde in allen drei Fällen den Zeitfaktor eins ergeben. Die Zeitablesung gewichtet dagegen die örtliche Kanalbelegung. Beim Beispiel $8,16$ mit $\rho=+1$ ist $\int w/\int|f|^2\approx1{,}2741$. Mehrfacher Randumsatz ist zulässig. Der Schwerpunkt dieser Zeitreihe ist daher keine Ersteintrittszeit.

Bei $s\to0$ kann das Umrechnen von $k$ nach $W$ singulär werden. Die Beispiele bleiben davon getrennt. Der endliche Lauf schneidet die Eingangsverteilung bei $2N$ ab, lässt den frühen reflektierten Anteil weg und beobachtet nur $1\le t\le2N$. Bei höchstens einer Zelle Reichweite pro Schritt ist die obere Grenze $4N+4$ ausreichend. Zeitliche Restanteile müssen gerade für das erste Moment mit dem Faktor $|t|$ kontrolliert werden. Kleine Normfehler allein sichern keine kleine Zeitabweichung. Die endliche Fourierquadratur und die Breite des Pakets sind getrennt zu prüfen. Bei festem $K$ bleibt der gemeinsame Ort $c$ delokalisiert. Der Versatz betrifft die Vorbereitung bei unveränderter Schaltung. Ein dynamisch hervorgebrachter Energieeintrag oder eine Beschleunigung allein durch die Wahl einer Zeitkoordinate folgt daraus nicht.

## Endliche Kontrolle

Bei $N=768$ verfehlte die naive Annahme eines Effekts von $192\pm2$ Schritten für die Kombination $8,16,+1$ die tatsächliche Kontaktverschiebung. Auch gegen die gewichtete Vorhersage blieb bei dieser ersten Auflösung ein maximaler Rest von etwa 0,012 Schritten. Der zweite Lauf verwendete $N=1536$, 639 Stützstellen, drei Breitenpaare, beide Randvorzeichen und je $\Delta=-192,0,+192$. Die 18 normierten Eingänge werden mit demselben festgelegten Schritt pro Breitenpaar und Vorzeichen entwickelt. Im Zeitfenster von 3072 Schritten betrug die größte Abweichung der gemessenen benachbarten Schwerpunktdifferenzen von obiger Prognose weniger als $3{,}1\cdot10^{-5}$ Schritte. Der größte Fehler des Normquadrats war kleiner als $3{,}4\cdot10^{-13}$.

Bei festem Breitenpaar und Randvorzeichen änderten sich die sechs Mittelwerte des späten Fensters 2689 bis 3072 bei Änderung von $\Delta$ jeweils um weniger als $10^{-7}$. Verglichen wurden beide Transportströme, die Beträge der beiden lokalen Quadraturmittel pro Schritt sowie die relative Strom- und Interferenzanzeige der gegenläufigen Kanäle. Diese letzten Anzeigen sind vor der Zeitmittelung auf ihr gemeinsames Gewicht normiert. Die geänderte spektrale Phase multipliziert im einzelnen reflektierten Zweig die ganze Ausgangsamplitude mit einem Faktor vom Betrag eins. Die freie asymptotische Verteilung der Wellenzahlen bleibt deshalb analytisch dieselbe. Die Ortsverteilung und der Zeitpunkt der Begegnung können sich dabei ändern. Eine Überlagerung verschiedener kohärenter Eingänge zu demselben Ausgang müsste gesondert behandelt werden.
