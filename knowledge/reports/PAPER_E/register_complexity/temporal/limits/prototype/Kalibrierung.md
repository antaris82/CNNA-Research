# Welche Information braucht ein Detektor?

**Fortsetzung CL-308 bis CL-310.** Die [Lean-Studie zu lokaler Kalibrierung und Kontaktzeit](local/README.md) formalisiert den Schwellenvergleich und untersucht die Ausgaberegel getrennt von der Registerdynamik. Der folgende Text dokumentiert den früheren Stand von CL-307. Die [neue Prüfanleitung](local/HANDOFF.md) grenzt beide Prüfumfänge ab.

**Ergänzung zu CL-304, CL-305 und CL-307.** Die hier ausgeführten Rechnungen sind analytische Folgerungen in der reellen Darstellung. Die unabhängige Prüfung und die Lean-Sätze auf `7f6ea7ba` betreffen den Ausgangsstand. Insbesondere die Verschärfung in Abschnitt 4 ist kein Satz des geprüften Lean-Pakets.

## 1. Drei verschiedene Aussagen

Die kalibrierte Portbahn liefert $w_A(k)=x_k^2/2$, $w_B(k)=y_k^2/2$ und $w_A(k)+w_B(k)=T$. Die erhaltene Größe $T=\|q\|^2/2$ ist die Summe der beiden Blockgewichte. Die Energie des markierten Zustands ist $2T+1$. Eine Umrechnung in Joule steht aus.

Für die folgenden Rechnungen sei $T>0$. Jede Seite beginnt bei null, verarbeitet dieselben Blockgrenzen und entnimmt alle bei ihrer festen Schwelle $T_i>0$ verfügbaren ganzen Einheiten. Mit $W_i(k)=\sum_{j<k} w_i(j)$ ergibt das

$$
N_i(k)=\lfloor W_i(k)/T_i\rfloor,\qquad d_i(k)=N_i(k+1)-N_i(k).
$$

Bei zu kleinen Schwellen kann $d_i>1$ werden. Wir unterscheiden

- **Koinzidenzfreiheit** $d_A(k)d_B(k)=0$,
- **genau eine Einheit** $d_A(k)+d_B(k)=1$,
- **dieselbe Folge** einschließlich Zuordnung zu Kanal und Kontakt wie bei $T_A=T_B=T$.

Auf der Idealbahn $q=(1,-1)$ ist $T=1$. Block 0 bleibt still. Ab Block 1 ist bei Einheitsschwellen genau eine Einheit fällig. Denn $W_A(k)+W_B(k)=k$ und $W_A(k)$ ist für $k\ge1$ nie ganzzahlig. Bei $k=1$ ist der Wert $1/2$, ab $k=2$ greift die Irrationalitätsaussage der [Zeitstudie](../../Analysis.md). Die Abrundungen ergeben in Summe $k-1$. Die Energieerhaltung allein erzwingt diese Rundung und den Zeitpunkt der Ausgabe nicht.

Mit $T_A=2T$ und $T_B=3T$ bleiben Koinzidenzen auf dieser Bahn ausgeschlossen. Die Zählstände sind die ganzzahligen Quotienten der ursprünglichen Stände durch 2 bzw. 3. Es bleibt nur jede zweite A- und jede dritte B-Marke. Das Gegenbeispiel hat zusätzliche Leerblöcke und andere Einzelraten. Die bloße Abwesenheit von Koinzidenzen identifiziert die Schwellen nicht.

## 2. Die Skala aus einem einzigen Arm

Die Lean-Definition [Signal](Detector.lean) bestimmt $T$ aus der anfänglichen Portkarte. [identified_signal](Readout.lean) verwendet benachbarte **Paare** von Registerantworten und den Marker. Damit ist eine Annahme über verfügbare Daten verbunden. Die folgende Rechnung untersucht, welche davon über einen zeitaufgelösten Kanal ersetzbar sind.

Schreibe $w_k=w_i(k)$ und $F_k=F_i(q_k)$ für **einen** festen Arm. Bei $c=-3/4$, $d=\sqrt7/4$ liefert die Rotation mit $c^2-d^2=1/8$ für $z_k=w_k-T/2$ die Gleichung $z_{k+2}-z_{k+1}/4+z_k=0$. Das folgt etwa durch Einsetzen von $x_{k+1}=cx_k-dy_k$ und $y_{k+1}=dx_k+cy_k$. Somit gilt auf jeder solchen Bahn

$$
\boxed{7T=8w_k-2w_{k+1}+8w_{k+2}}.
$$

Mit der in [Primitive.lean](Primitive.lean) gegebenen Form $F_A(x,y)=[d(y^2-x^2)+2cxy]/(2\sqrt7)$ und $F_B=-F_A$ erhält man durch Einsetzen von $R^{-1}q_{k+1}$ außerdem

$$
7F_{k+1}=4(w_k-w_{k+1}),\qquad
7F_0=w_0-5w_1+4w_2 .
$$

Die zweite Identität folgt aus $F_1-F_0=w_0-T/2$ und der ersten Skalenformel. Für unnormierte Registerdaten $A_k$ oder $B_k$ ist zuerst durch $2G$ zu teilen. Bleiben die Messfehler der normierten Gewichte betragsmäßig unter $\eta$, so bleiben die Fehler von $T$ und $F_0$ unter $18\eta/7$ bzw. $10\eta/7$. Das ist noch keine Fehlerschranke für eine diskontinuierliche Schwellenentscheidung.

Drei Werte reichen also zur Kalibrierung. Für $k\ge 2$ kann der Arm $F_k=4(w_{k-2}-w_{k-1})/7+w_{k-1}-T/2$ aus seiner Vergangenheit bestimmen. Aus $F_0,T$, der relativen Parität $\epsilon_k$ und $F_k$ folgt der Versatz $D_i(k)=\epsilon_kT+F_k-F_0$. Die Ablesung verwendet zusätzlich das eigene aktuelle Gewicht für den Frühkontakt und den Blockabschluss. Bei unbekannter Skala stehen alle Kalibrierdaten erst nach den ersten drei Gewichten bereit. Frühere Marken lassen sich dann nachträglich bestimmen. Für die Idealpräparation ist $T=1$ vorab bekannt.

Damit folgt aus der Abhängigkeit von einer gemeinsamen Erhaltungsgröße kein laufender Nachrichtenaustausch. Erforderlich bleiben die kalibrierte Rotation, die passenden Zeitabschnitte, eine Startreferenz sowie für den direkten Test der Paritätszugriff. Die geschützten Register sehen den Marker selbst nicht. Ein räumlich getrennter Aufbau mit eigener Uhr, lokaler Erzeugung dieser Daten, irreversiblen Einträgen und kontrollierter Rückwirkung ist damit noch nicht konstruiert.

## 3. Welche Abweichung verträgt eine endliche Messreihe?

Sei $C$ der kumulierte Eingang am frühen oder späten Kontakt eines Arms. Für den frühen Kontakt im Block $k$ gilt $C=W_i(k)+(81/337)w_i(k)$, für den späten $C=W_i(k+1)$. Sei $n$ der dort gewünschte kumulierte Stand. Sämtliche Stände eines endlichen Versuchs bleiben genau dann gleich, wenn für jeden Arm separat

$$
L_i=\max_C\frac C{n+1}<T_i\le U_i=\min_{C:\,n>0}\frac Cn .
$$

Die obere Grenze entfällt, wenn es keinen positiven Stand gibt. Die halboffenen Seiten folgen aus $nT_i\le C<(n+1)T_i$. Die strikten Kontaktabstände der Idealbahn liefern $L_i<1<U_i$ auf jedem endlichen Horizont. Eine kleine unabhängige Variation beider Schwellen bleibt somit möglich. Das bedeutet keine einheitliche Toleranz für unendlich viele Blöcke.

[Die exakte Rechnung](calibration_check.py.txt) vergleicht im Körper $\mathbb Q(\sqrt7)$ jeweils alle Kontakte seit Block 0. Die Tabelle gibt die Grenzen auf neun Nachkommastellen **abgeschnitten** wieder. Entscheidungen im Programm verwenden volle Genauigkeit.

| Blöcke einschließlich Start | $L_A$ | $U_A$ | $L_B$ | $U_B$ |
|---:|---:|---:|---:|---:|
| 8 | 0,946241218 | 1,011454111 | 0,880501717 | 1,040319085 |
| 64 | 0,999497427 | 1,000864139 | 0,998689437 | 1,000494993 |
| 512 | 0,999993191 | 1,000011289 | 0,999988814 | 1,000000978 |
| 2 049 | 0,999999639 | 1,000000502 | 0,999999497 | 1,000000360 |

Die getrennten Schwellen $T_A=1+3\cdot10^{-7}$, $T_B=1-3\cdot10^{-7}$ liefern für alle 2 049 Blöcke dieselben Früh- und Spätmarken. Ein zweiter Test mit $T_A=9/10$, $T_B=9/8$ hält die asymptotische Summenrate eins ein. Bereits nach drei Blöcken lauten die Stände $(0,1)$ statt $(0,2)$. In 2 049 Blöcken gibt es dann 92 Blöcke mit Ausgaben auf beiden Seiten. Die Zahlen sind Modellrechnungen, keine Labortoleranzen.

Auch für die endlichen Born-Präparationen $q_j\to(1,-1)$ kann jeder Arm formal seine eigene Schwelle $T_{i,j}=2w_i(q_j)$ aus dem ersten Gewicht einstellen. Dann gilt $T_{i,j}\to 1$. Für jedes feste Kontaktpaar $(C,n)$ konvergieren $C_j-n T_{i,j}$ und $(n+1)T_{i,j}-C_j$ zu strikt positiven Grenzen. Ein endliches Maximum der benötigten Verfeinerungsindizes genügt für alle Kontakte. Das erweitert die Argumentation von [unit_cell](Calibration.lean) analytisch. Der Faktor 2 setzt Kenntnis der symmetrischen Grenzpräparation voraus. Er wird hier als Kalibrierung gewählt.

## 4. Zwei beliebige feste Schwellen auf der Idealbahn

**Analytischer Satz.** Bei den Voraussetzungen aus Abschnitt 1 gilt für die Idealbahn

$$
\big(\exists k_0\ \forall k\ge k_0:\ d_A(k)+d_B(k)=1\big)
\quad\Longleftrightarrow\quad T_A=T_B=1 .
$$

Der Lean-Satz `necessary_scale` setzt bereits eine gemeinsame Schwelle und die genaue Gesamtzahl für alle positiven Horizonte voraus. Der folgende Beweis erlaubt zwei unbekannte Schwellen und beliebig viele anfängliche Abweichungen. Er benutzt die gewöhnliche reelle Darstellung und die Dichte irrationaler Rotationen. Er gilt für volle Einheiten ohne Kappung auf ein Bit.

**Beweis.** Die Rückrichtung steht in Abschnitt 1. Setze $a=1/T_A$, $b=1/T_B$. Die Voraussetzung gibt $N_A(k)+N_B(k)=k+C$ für alle großen $k$ mit einem festen ganzzahligen $C$. Aus $W_i(k)=k/2+O(1)$ folgt $a+b=2$. Schreibe $\beta=a/2\in(0,1)$ und wie in [der Zeitstudie, Abschnitt 2](../../Analysis.md)

$$
\theta=\arccos(-3/4),\quad \alpha=\theta/\pi,\quad
D(t)=\frac{\cos\theta-\cos(2\pi t-\theta)}{\sqrt7},\quad
W_A(k)=k/2+D(k\alpha),\quad W_B(k)=k/2-D(k\alpha).
$$

Hier bezeichnet $D$ den zentrierten Zufluss, $\alpha$ eine irrationale Rotationszahl. Die beiden Bezeichnungen gelten nur in diesem Beweis. Für $t=\{k\alpha\}$ und $r=\{k\beta\}$ ist der Summenfehler

$$
N_A(k)+N_B(k)-k=\lfloor r+aD(t)\rfloor+\lfloor-r-bD(t)\rfloor .
$$

Die Bahn auf dem Zweitorus kehrt beliebig spät in jede Umgebung des ersten Punkts $(\alpha,\beta)$ zurück. Denn Differenzen weit auseinanderliegender Indizes einer konvergenten Teilfolge geben Verschiebungen gegen null. Dort ist $D(\alpha)=0$ und $0<\beta<1$. Beide Abrundungen sind lokal konstant und ihre Summe ist $-1$. Also ist $C=-1$.

Angenommen $a\ne1$. Es reicht, einen Häufungspunkt $(t,r)$ mit $r+D(t)\in\mathbb Z$ und $D(t)\ne0$ anzugeben. Denn dann sind die Argumente der beiden Abrundungen von der Form $h+\delta$ und $-h+\delta$ mit $h\in\mathbb Z$ und $\delta=(a-1)D(t)$. Wegen $|D|\le\sqrt7/4$ und $0<a<2$ gilt $0<|\delta|<1$. Der Summenfehler wäre daher in einer ganzen Umgebung entweder $0$ oder $-2$. Das widerspricht $C=-1$. Für $r$ kann lokal jeder reelle Vertreter benutzt werden, da sich ganzzahlige Verschiebungen in der Summe aufheben.

Sind $1,\alpha,\beta$ über $\mathbb Q$ linear unabhängig, liegt die Bahn dicht. Für jeden von null verschiedenen ganzzahligen Frequenzvektor $(u,v)$ verschwindet das Mittel der geometrischen Folge $\exp(2\pi i k(u\alpha+v\beta))$. Durch die Produktversion der in der Zeitstudie bewiesenen Approximation mit trigonometrischen Polynomen wird jede offene Rechteckumgebung mit positiver Häufigkeit getroffen. Wähle $t=\alpha/2$ und $r=-D(t)$ modulo eins.

Andernfalls gibt es eine primitive Relation $\ell\beta=m\alpha+j$ mit $\ell>0$ und ganzzahligen $\ell,m,j$. Gesucht ist ein innerer Punkt $0<t<1$ mit $f(t)=mt+\ell D(t)\in\mathbb Z$ und $D(t)\ne0$. Es gilt $f(0)=0$, $f(1)=m$. Bei $t_*=\alpha/2\in(3/8,1/2)$ gilt $D(t_*)=-\sqrt7/4<-5/8$.

- Für $m\ge2$ nimmt $f$ im Inneren den Wert 1 an.
- Für $m=1$ gilt $f(t_*)<0$, also liegt eine Nullstelle zwischen $t_*$ und 1.
- Für $m\le-1$ gilt $f(t_*)<-1$. Für $m=0$ gilt dies wegen $\ell\ge2$ ebenfalls. In beiden Fällen wird der Wert $-1$ zwischen 0 und $t_*$ erreicht.

Die einzige innere Nullstelle von $D$ ist $\alpha$. Für $m\ne0$ ist $m\alpha$ irrational, für $m=0$ ist der gesuchte Wert $-1$. Der gefundene Punkt erfüllt folglich $D(t)\ne0$. Setze $w=f(t)$. Wegen $\gcd(\ell,m,j)=1$ gibt es ganze $s,h$ mit $sj+mh\equiv-w\pmod\ell$. Wähle eine unbeschränkte Teilfolge mit $n\alpha\to(t-s\alpha+h)/\ell$ modulo eins. Für $k=\ell n+s$ folgt modulo eins

$$
k\alpha\to t,\qquad k\beta\to (mt+mh+sj)/\ell\equiv-D(t).
$$

Damit ist der benötigte Häufungspunkt auch im zweiten Fall gefunden. Es bleibt $a=b=1$. $\square$

## 5. Reichweite

Gleiche Skalen können an getrennten Orten vorab eingestellt oder aus je einer geeigneten Gewichtsfolge erschlossen werden. Der Satz erklärt, wie eng die Bedingung für dauerhaft genau eine Einheit ist. Er legt keine physische Einstellung der Schwellen fest. Auch mit korrekten Skalen verändert eine Verzögerung von B die Koinzidenzen bei denselben Grenzraten, wie [Latency](README_Counter.md) zeigt. Die beobachteten Einzelraten und die Unterdrückung von Dreifachzählungen bei [Guerreiro et al., Tabelle I](https://arxiv.org/pdf/1204.1712) verlangen zusätzlich eine Herleitung von Trigger, Zeitfenster und Verlusten. Die logischen Rollen dieser Voraussetzungen sind im [Experimentvergleich](Vergleich.md) getrennt.
