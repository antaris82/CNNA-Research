# Paper E und F · Wann wird quadratische Energie zur Trefferhäufigkeit?

**Forschungsnotiz vom 18. Dezember 2026 · Arbeitsstand für die Gegenprüfung**

Geprüfte Quellen sind [CNNA-Research, main dd2b09a](https://github.com/antaris82/CNNA-Research/tree/dd2b09afb49fa73f218adb1ad090f681a082a5fb) und der [Paper-F-Entwurf b17b9d5](https://github.com/antaris82/CNNA-Research/tree/b17b9d542c35fbc89c035da53dc1caa162f574a0/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN). Die für diese Notiz benutzten nativen Module sind auf beiden Ständen gleich. Die Katalogprüfung erfolgte auf der rekonstruierten Forschungsdatenbank des Entwurfs. CL‑57, 91, 95, 98, 104 und 109 stehen dort auf „closed“. CL‑127 bis 129 sind offene Arbeitspunkte des Entwurfs. Dieser Status ersetzt keine Prüfung des vorliegenden Arguments.

**Erkenntnisstatus.** Die zitierten Lean-Sätze sind Quellbefunde. Die nummerierten Herleitungen dieser Notiz sind eigene mathematische Folgerungen in der reellen Interpretation und bedingte Vergleichsmodelle. Es gab keinen neuen Lean- oder Kernel-Lauf. Die Begleitrechnung prüft Einzelfälle mit rationaler Arithmetik sowie Grenztrends numerisch. Es gibt keine Identifikation der Modellenergie mit einem physikalischen Hamiltonoperator und keine Annahme eines unteilbaren Elektrons.

## 1 · Was sich tatsächlich verbinden lässt

[Paper E](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/knowledge/reports/PAPER_E_ENERGY_WEIGHTED_CHANNELS.md) liefert für eine binäre kalibrierte DRP-Präparation mit gemeinsamem positivem Gewinn $G$ die Energien $Ga^2,Gb^2$. Für die folgenden Rechnungen sei $a^2+b^2=1$ und $(a,b)=(\cos\alpha,\sin\alpha)$. Die gesuchten Häufigkeiten heißen A und B.

[CL‑109](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/C109Feeder.lean#L187) liefert an seinem eigenen normierten Eingang $(x,y)$

$$
E_L=\frac{(x+y)^2}{2},\qquad E_R=\frac{(x-y)^2}{2},\qquad E_L+E_R=x^2+y^2=1.
$$

Der Kreuzterm fällt in der Summe weg. In der Differenz bleibt $E_R-E_L=-2xy$. Dieser Teil der Pythagoras-Bilanz trägt die Phaseninformation. Der Entwurf [QuadraticEnergyDraft](https://github.com/antaris82/CNNA-Research/blob/b17b9d542c35fbc89c035da53dc1caa162f574a0/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/QuadraticEnergyDraft.lean#L79) isoliert genau diesen Kontrast.

**Schnittstelle.** Wir speisen in der Vergleichsrechnung dieselben reellen Koeffizienten $(a,b)$ in die rotierende CL‑109-Karte ein. Die feste Achsenwahl, die gemeinsame Orientierung und die Verfügbarkeit einer mitlaufenden Referenz sind explizite Modellannahmen. Die unrotierte A-Achse erzeugt in CL‑109 zunächst zwei halbe Registerenergien. Die A- und B-Labels bezeichnen deshalb die zu kalibrierenden Ausgänge der nachfolgenden Auswertung. Ein Gleichheitssatz über die physische Präparation der beiden Apparaturen fehlt.

Drei Größen müssen getrennt werden.

- Eine geschützte Registerenergie kann über viele Takte bestehen.
- Eine Zählrate misst einen mittleren Beitrag pro Zeit oder pro Auslösegelegenheit.
- Eine Wahrscheinlichkeit pro Präparation setzt eine Zuordnung von Zählungen zu einzelnen Durchläufen voraus. Dafür braucht man insbesondere die Null- und Doppelereignisse.

## 2 · Ein diskreter Takt liefert das erforderliche Phasengewicht

Für die Arität $P\ge2$ setze

$$
\lambda=\frac{P-1}{P^3},\quad h=4\arcsin\sqrt{\lambda},\quad
c=\cos h=1-8\lambda(1-\lambda),\qquad D=1-c^2.
$$

Der native Einzelschritt hat in komplexer Schreibweise den Faktor $-e^{-ih/2}$, der Doppelschritt $e^{-ih}$. Es gilt $0<h<\pi/2$, $\sin^2 h=D\le16/P^2$ und $h\sim4/P$. Die komplexe Schreibweise kürzt die reelle Rotation ab. Quellen sind [CL‑104 TwoTick](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/CL104TwoTick.lean#L56), [CL‑109 Clock](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/C109Clock.lean#L577) und [CL‑109 Main](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/C109Main.lean#L37).

Für die Referenz $(1,-1)/\sqrt2$ ist die linke Energie nach $2j$ Einzelschritten $R_j=\sin^2(jh)$. Das folgt durch Einsetzen in das Registergesetz. Die Differenz aufeinanderfolgender gerader Takte ist exakt

$$
R_{j+1}-R_j=\sin h\,\sin u_j,\qquad u_j=(2j+1)h.
$$

Am dazwischenliegenden **ungeraden** Einzeltakt hat das Signal den Kontrast

$$
s_j=E_R-E_L=\sin(u_j-\beta),\qquad \beta=2\alpha .
$$

Das globale Minuszeichen verschwindet beim Quadrieren. Mit $a=1,b=0$ ist der Referenzkontrast genau $\sin u_j$. Man kann also beide benötigten Kontraste am selben ungeraden Takt berechnen. Ein Vergleich der alternativen Auslesungen setzt ihre störungsfreie gemeinsame Verfügbarkeit noch voraus. Bei festem Referenzstart ist $R_j=1-\cos^2(jh)$ durch die [rationale Spur](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/C109Trace.lean#L94) rational.

**Neue Hypothese über das Ablesen.** Das Gewicht eines Taktes sei der positive Referenzzuwachs $d_j=[R_{j+1}-R_j]_+$ mit $[x]_+=\max(x,0)$. Diese Größe lässt sich aus der Rotation berechnen. Dass die tatsächliche Messapparatur so abtastet, ist offen.

[Kein positiver Rücklauf](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/CR1aefTrace.lean#L252) schließt $h/\pi\in\mathbb Q$ aus. Für festes $P$ und jeden ganzzahligen Fourierindex $k\ne0$ verschwindet das Taktmittel von $e^{iku_j}$ durch die geometrische Summenformel, weil $e^{2ikh}\ne1$. Trigonometrische Approximation und obere und untere stetige Schranken ergeben die Gleichverteilung für Riemann-integrierbare Beobachtungen. Nach Gewichtung mit $d_j$ und Normierung entsteht daher

$$
d\mu(u)=\tfrac12\sin u\,du,\qquad 0<u<\pi.
$$

Das gilt im Langzeitmittel bereits bei festem $P$. Der Beweis benutzt die konkrete Nichtperiodizität der Rotation. Die Aussagen von [CL‑57](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/JointTorus/CL57Torus.lean#L195) betreffen andere explizite Rotationen. Eine Annahme unabhängiger Zufallsphasen entfällt.

Die positive Variation wächst langfristig wie $N\sin h/\pi$. Sie ist ein mögliches Zeitmaß. Sie kann keine Summe disjunkter einmalig verbrauchter Teile einer anfänglichen Einheitsenergie sein. Als gesonderte Kontrolle ergibt der [binär-ternäre Port](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean#L206) bei [Rückführung in dieselbe Rotation](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0191/GenesisFoilRotationMoments.lean#L106) mit $x'=-3x/4+7y/32$, $y'=-2x-3y/4$ bei Start $(1,0)$ und Reserve $7y^2/64$ in acht Schritten eine kumulierte positive Reserveabgabe von $413245/262144>1$. Die Gesamtenergie $x^2+7y^2/64$ bleibt eins.

## 3 · Bedingter Satz über die Born-Raten

Beide Kanäle besitzen dasselbe nichtnegative, beschränkte Antwortgesetz $K$. Jeder Kanal hat Zugriff auf seine eigene normierte Energie und nutzt den Wert $2E_i-1$. Damit lauten die lokalen Argumente $s$ und $-s$. Der Kalibriermaßstab eins muss beiden Kanälen zugänglich sein. Die zusammengesetzten Phasenfunktionen seien Riemann-integrierbar. Eine Normierungsbedingung pro Takt wird nicht verlangt.

$$
A(\beta)=\tfrac12\int_0^\pi\sin u\,K(\sin(u-\beta))\,du,\quad
B(\beta)=\tfrac12\int_0^\pi\sin u\,K(-\sin(u-\beta))\,du .
$$

Schreibe $T=A+B$ und $C=A-B$. Dann gilt für jede solche Kennlinie

$$
\boxed{C(\beta)=C(0)\cos\beta.}
$$

**Beweis.** Setze $G(v)=K(\sin v)-K(-\sin v)$. Die beiden Faktoren $\sin(v+\beta)$ und $G(v)$ wechseln bei Addition von $\pi$ das Vorzeichen. Ihr Produkt ist $\pi$-periodisch. Nach der Substitution $v=u-\beta$ dürfen wir daher wieder über $[0,\pi]$ integrieren. Der Term mit $\cos v\,G(v)$ verschwindet unter $v\mapsto\pi-v$. Der andere Term ist $C(0)\cos\beta$.

Ist der Gegenkanal auf der A-Achse dunkel, also $B(0)=0$, und ist der **absolute** Durchsatz $T(\beta)=T(0)>0$, so folgt

$$
\boxed{\frac{A(\beta)}{T(\beta)}=\frac{1+\cos\beta}{2}=a^2,\qquad
\frac{B(\beta)}{T(\beta)}=b^2.}
$$

Das liefert einen exakten Fehlertest auch ohne ideale Kalibrierung, sofern $T(\beta)>0$ gilt.

$$
\frac{A(\beta)}{T(\beta)}-a^2=
\frac{\cos\beta}{2T(\beta)}
\bigl[T(0)-T(\beta)-2B(0)\bigr].
$$

Die Quadratik der Antwort wurde nicht verlangt. Die Gesamtrate muss vor jeder nachträglichen Normierung gemessen werden. Auch ein mittlerer Durchsatz von eins erlaubt an sich eine Mischung aus Null- und Doppelereignissen.

### Nur zwei Kalibrierungen bei monotoner Kennlinie

Sei $K$ zusätzlich monoton nicht fallend. Aus $B(0)=0$ folgt $K(s)=0$ auf $[-1,0)$. Unter $\mu$ ist $X=|\cos u|$ gleichverteilt auf $[0,1]$. Bei der balancierten Präparation $\beta=\pi/2$ ist die Gesamtantwort daher im Mittel $\int_0^1 K(x)\,dx$. Die Achsenantwort beträgt nach der Substitution $x=1-X$

$$
T(0)=\int_0^1 K(\sqrt{2x-x^2})\,dx .
$$

Es gilt $\sqrt{2x-x^2}>x$ im gesamten offenen Einheitsintervall. Jede echte Zunahme von $K$ im Inneren gibt eine positive Integraldifferenz. Dazu wählt man eine Stelle der Zunahme und ein Intervall, dessen Punkte durch $x\mapsto\sqrt{2x-x^2}$ über diese Zunahme hinweggeführt werden. Folglich erzwingt bereits $T(0)=T(\pi/2)>0$ eine konstante positive Antwort $K(s)=k$ für $0<s<1$.

Damit trägt für $0<|s|<1$ genau eine Seite zur Rate bei. Ist $K$ die tatsächliche deterministische Ja/Nein-Antwort pro Gelegenheit, folgt dort genau ein Ja. Beschreibt $K$ lediglich eine mittlere Intensität, folgt diese Aussage über einzelne Versuche nicht. Eine bei null stetige Kennlinie kann die idealen Bedingungen mit positiver Rate nicht erfüllen.

Die Werte an $s=0$ und $|s|=1$ sind durch diese Mittelwerte nicht vollständig bestimmt. Zum Beispiel hat $\alpha=h/2$ am ersten ungeraden Takt $s=0$ bei $d_0>0$. Ein symmetrisches binäres Gesetz erzeugt dort null oder zwei Antworten. Für $\alpha=mh$, $m\in\mathbb Z$, schließt die Irrationalität von $h/\pi$ solche Takte aus. Diese dichte Teilfamilie ersetzt keinen Satz über alle Präparationen.

## 4 · Warum die Uhr entscheidend ist

Für die abgeleitete Stufe und $0\le\beta\le\pi$ wird A genau für $u>\beta$ aktiv, bis auf Gleichstände. Damit ist unter jeder atomfreien Phasenverteilung auf der steigenden Halbwelle $p_A(\beta)=\mu((\beta,\pi))$. Im Rahmen dieser Stufe ist Born für alle Winkel äquivalent zu $\mu(du)=\tfrac12\sin u\,du$. Das liefert einen direkten Test der Uhr.

| Abtastung auf $0<u<\pi$ | Lokale Antwort | A-Anteil bei $\alpha=\pi/6$ | Gesamtrate relativ zur Achse |
|---|---|---:|---:|
| Positiver Referenzzuwachs | Stufe $1_{s>0}$ | $3/4$ | $1$ |
| Gleich viele Takte pro Winkel | Stufe | $2/3$ | $1$ |
| Positiver Referenzzuwachs | Rampe $[s]_+$ | $0{,}848192$ | $0{,}717996$ |
| Gleich viele Takte pro Winkel | Rampe | $3/4$ | $1$ |

Bei der letzten Kombination ergibt $\int_0^\pi[\sin(u-\beta)]_+du=1+\cos\beta$ für $0\le\beta\le\pi$ und entsprechend $1-\cos\beta$ für B. Die erste und vierte Kombination haben die gleiche Born-Kurve. Ihr **Zeitprofil** unterscheidet sie. Bei balancierter Präparation beträgt der Anteil der gesamten Aktivität vor $u=\pi/4$ im ersten Modell $(1-1/\sqrt2)/2\approx14{,}64\,\%$, im vierten $1/(2\sqrt2)\approx35{,}36\,\%$. Das ergibt einen direkt überprüfbaren Unterschied.

**Zusätzliche Ausschlussprobe.** Verwendet die Referenz genau denselben nichtnegativen quadratintegrierbaren Phasenkern $g$ wie der Signalarm, ist die A-Rate proportional zur Autokorrelation $L(\beta)=\int_0^{2\pi}g(u)g(u-\beta)\,du$. Dunkelkalibrierung bedeutet $L(\pi)=0$. Damit können auf fast jeder Sechserfolge $x_i=g(u+i\pi/3)$ gegenüberliegende Werte niemals beide positiv sein. Zusammenhängende positive Abschnitte im Kreis haben Länge höchstens drei. Auf jedem Abschnitt gilt $ab+bc\le(a^2+b^2+c^2)/\sqrt2$, auch bei kürzeren Abschnitten durch Nullergänzung. Summation und Integration ergeben $L(\pi/3)\le L(0)/\sqrt2<3L(0)/4$. Ein identischer Referenz- und Signalkern scheitert bereits bei $\alpha=\pi/6$ an der absolut kalibrierten Born-Rate.

## 5 · Erst zählen oder erst die Kanäle auflösen?

Die [native Zählerbilanz](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0183/GenesisDRPCountBridge.lean#L69) liefert für nichtnegative rationale Einträge $v_j$ und Anfangsrest $0\le r_0<1$

$$
C_N+r_N=r_0+\sum_{j<N}v_j,\qquad 0\le r_N<1 .
$$

Die Abweichung der Zählung von der Eingangsmasse ist kleiner als eins. Die Anwendung auf die folgenden Zeitprotokolle ist eine neue Konstruktion.

**A · Zwei Zähler nach der Auflösung.** Für eine ideale Stufe und ohne Gleichstände gehen die Beträge $d_j$ an den entsprechend aktiven Kanal. Die Zählerreste brauchen weder gleich noch komplementär zu sein. Weil $d_j<1$ gilt, kann pro Takt höchstens ein Zähler springen. Viele Takte bleiben leer. Da die Gesamtmasse wächst, verschwinden beide Zählerfehler relativ dazu. Damit folgt bei festem $P$ im Langzeitlimit die Born-Verteilung der ganzen Zählungen. Vorausgesetzt ist hier die Umsetzung der Kennlinie in einen Zählereingang. Der Vorzeichentest für allgemeine reelle Signale ist konstruktiv gesondert zu rechtfertigen.

**B · Ein gemeinsamer Zähler vor der Auflösung.** Ein Zähler erhält $d_j/q_P$ und erzeugt bei jeder ganzen Einheit eine Auslösegelegenheit. Erst dann werden beide lokalen Antworten abgelesen. Für $\sin h\le q_P$ gibt es höchstens einen solchen Termin pro Doppeltakt. Das sagt noch nichts über die Anzahl antwortender Kanäle an diesem Termin.

Wähle für den Vergleich $N=\lfloor\tau P^2\rfloor$ mit festem $\tau>0$. Es gibt $\Theta(P)$ ansteigende Referenzabschnitte. Pro vollständigem Abschnitt ist die Gesamtmasse $1-O(h^2)$, weil der nächste Gitterpunkt an jedem Extremum höchstens $h/2$ entfernt liegt. Der Verlust aller vollständigen Abschnitte zusammen ist $O(P h^2)=O(1/P)$.

- Bei **fester Einheit $q_P=1$** und festem $0<r_0<1$ entsteht daher von einem Referenzminimum aus in jedem vollständigen Anstieg für große $P$ eine Gelegenheit bei $R=1-r_0+o(1)$. Die Phasen bleiben nahezu gleich. Bei $0\le\alpha\le\pi/2$ liefert die ideale Stufe A genau dann asymptotisch immer, wenn $a^2>r_0$, und nie, wenn $a^2<r_0$. Der Grenzfall der Gleichheit bleibt ausgespart. Ein einziger gemeinsamer Zähler kann die Born-Kurve also zerstören.
- Bei **feiner Einheit $q_P\to0$** mit $q_P\ge\sin h$ verschwindet dieser Effekt. Auf jedem zusammenhängenden Teilintervall weicht die mit $q_P$ zurückskalierte Zahl der Termine um weniger als $q_P$ von der zugehörigen Masse ab. Pro Anstieg hat die Stufe höchstens einen inneren Wechsel. Der Fehler an einem Wechsel ist höchstens $O(h)$, weil $|d(\sin^2 t)/dt|\le1$. Über $M$ vollständige Perioden ergibt sich ein relativer Fehler $O(q_P+h+1/M)$ einschließlich unvollständiger Randperioden. Die Wahl $q_P=4/P$ ist rational und durch $D\le16/P^2$ zulässig. Sie ist eine zusätzliche Auflösung des Zählers. Ihre physische Entstehung wurde nicht hergeleitet.

**Rechenkontrolle.** Für $\tau=\pi/8$, $\alpha=\pi/6$ und Referenzstart null ergibt sich folgende Entwicklung. Die Spalten messen den Anteil A.

| $P$ | Positive Masse | Gemeinsamer Zähler $4/P$, Rest 0,3 | Einheit 1, Rest 0,3 | Einheit 1, Rest 0,9 |
|---:|---:|---:|---:|---:|
| 16 | 0,760644 | 0,741935 | 1 | 0 |
| 64 | 0,751622 | 0,767123 | 1 | 0 |
| 256 | 0,750018 | 0,753998 | 1 | 0 |
| 1024 | 0,749997 | 0,750952 | 1 | 0 |

Bei $P=1024$ gibt es 411 774 Doppeltakte. Die beiden getrennten Einheitszähler aus A ergeben bei Anfangsrest 0,3 je Zähler 384 und 128 Zählungen. Die feine gemeinsame Uhr erzeugt 131 071 Termine. Die absoluten Gesamtzahlen sind verschieden. Das Rechenbeispiel begründet keine Gleichsetzung eines Termins mit einem Teilchen.

## 6 · Die zwei Zeitskalen und der Energieabfluss

Die [Sehnenzeit](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilChordClock.lean#L126) gibt eine schnelle Rotation bei $O(P)$ Doppeltakten. [CL‑95](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SiblingBeat/SiblingBeat.lean#L245) liefert für zwei Geschwister in positiver Orientierung pro Doppeltakt die relative Phase

$$
\delta_P=4\left[\arcsin(1/P)-\arcsin\!\big(\sqrt{1-2/P}/P\big)\right],\qquad P^2\delta_P\longrightarrow4 .
$$

Nehmen wir als kontrollierte zusätzliche Kopplung an, der Signalwinkel werde relativ zur Referenz zu $\alpha_j=\alpha+j\delta_P$.

- Bei $P\ll N\ll P^2$ gibt es viele schnelle Umläufe bei verschwindender relativer Phasendrift. Das ist ein Fenster für die ursprüngliche Born-Verteilung beim Zählen nach der Auflösung oder mit feiner gemeinsamer Uhr.
- Bei $N=\lfloor\tau P^2\rfloor$ ist die Änderung innerhalb eines schnellen Umlaufs $O(1/P)$. Die Stufengrenze verschiebt sich um denselben Betrag. Das kostet pro Umlauf höchstens $O(1/P)$ Referenzmasse. Die Mittelung der verbleibenden Perioden ist eine Riemannsumme. Im Grenzwert folgt

$$
\frac1\tau\int_0^\tau \cos^2(\alpha+4t)\,dt
=\frac12+\frac{\sin(2\alpha+8\tau)-\sin(2\alpha)}{16\tau}.
$$

Bei $\alpha=0,\ \tau=\pi/8$ ergibt sich $1/2$ statt des synchronen Wertes eins. Die feine Uhr liefert bei $P=1024$ numerisch 0,501125. Das ist ein Test der vorausgesetzten Kopplung. Die tatsächliche gemeinsame Dynamik beider Uhren ist offen.

### Was CL‑104 zusätzlich einschränkt

[CL‑104](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/CL104Outlet.lean#L474) liefert die einmalig ausgetragene Masse $1-s^N$ mit $s=c^2$. Bei höchstens $P$ Doppeltakten ist sie höchstens $P(1-s)\le16/P$. Beim gezielten, annähernd einseitigen [CL‑109-Auslesetakt](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/C109Main.lean#L166) wäre somit unter synchroner Zuordnung erst ein verschwindender Anteil ausgetragen. Bei $N=\lfloor\tau P^2\rfloor$ ist der Grenzwert $1-e^{-16\tau}$.

Für die **direkte Registerenergie** des achsenpräparierten Vergleichs aus Paper F mit Phaseninkrement $\omega$ ist das zweite Moment der geometrischen Massen $m_j=(1-s)s^j$

$$
J_2=\frac{1-s}{1-se^{2i\omega}},\qquad \overline E_L=\frac{1+\operatorname{Im}J_2}{2}.
$$

Bei $\omega=-h$ folgt $\overline E_L\to1/2$. Bei $\omega=\delta_P$ folgt $J_2\to16/(16-8i)$ und $\overline E_L\to7/10$. Hier wird eine direkte Energie gemittelt. Die Stufenstatistik aus Abschnitt 3 verwendet eine andere Beobachtung. [CR7656](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0212/CR7656Necessity.lean#L77) zeigt sogar, dass die wirkliche Rotations- und Outlet-Auslesung bereits im zweiten Schritt auseinanderlaufen.

### Ein zweiter bedingter Weg zur Linearität der Zählung

Es gibt eine Alternative ohne Phasenkomparator. Angenommen, jede orthogonale zeitliche Abgabe der Größe $u$ liefert denselben nichtnegativen, monoton nicht fallenden Zählbeitrag $F(u)$, unabhängig von $P$, Zeit, Reserve und anderen Abgaben. Diese Beiträge seien additiv über die zeitlichen Moden. Für die vollständige Achsenpräparation sei $S_P=\sum_{j\ge0}F(m_j)\to1$. Dann folgt zwingend

$$
\lim_{u\downarrow0}\frac{F(u)}{u}=1 .
$$

**Beweis.** Setze $d=1-s\sim16/P^2$, $b=-\log s\sim d$ und $I(x)=\int_0^x F(v)\,dv/v$. Monotonie auf den Intervallen $[ds^{j+1},ds^j]$ gibt $b[S_P-F(d)]\le I(d)\le bS_P$. Die Endlichkeit einer solchen Reihe und Monotonie erzwingen $F(0+)=0$. Also $I(d)/d\to1$. Die Werte $d_P$ fallen schließlich gegen null und $d_{P+1}/d_P\to1$. Einschließen zwischen aufeinanderfolgenden Werten ergibt $I(x)/x\to1$ auf der ganzen positiven Halbseite bei null. Für jedes $\ell>1$ gilt

$$
\frac{I(x)-I(x/\ell)}{\log\ell}\le F(x)\le
\frac{I(\ell x)-I(x)}{\log\ell}.
$$

Division durch $x$, anschließend $x\downarrow0$ und $\ell\downarrow1$, liefert die Behauptung. Folglich gilt für beliebige $0\le t_j\le1$ sogar gleichmäßig $\sum_j F(t_jm_j)=\sum_jt_jm_j+o(1)$. Bei festem Anteil $t_j=a^2$ folgt die Born-Rate. Bei variierenden Anteilen bleibt die Zeitgewichtung erhalten. Ohne die gemeinsame Kennlinie scheitert der Schluss. Das achsenkalibrierte $F_P(u)=(2-d)u^2/d$ ergibt für festen Anteil $t$ die Rate $t^2$. Ein Detektor mit Gedächtnis kann schon die Additivität verletzen.

## 7 · Eine zeitunabhängige Gegenprüfung der Quadratik

[Der bisherige Eindeutigkeitssatz](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0189/GenesisDRPRateRigidity.lean) nimmt quadratische Raten an. [Die Ensembletests](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L54) untersuchen konkrete Gleichheiten quadratischer Beobachtungen. Man kann daraus einen schärferen bedingten Test formulieren.

Sei $f$ die nichtnegative mittlere A-Zählung auf dem **vollen reellen Einheitskreis**, bei durchgehend identischem Präparations- und Zeitprotokoll. Die Achsen seien auf 1 und 0 kalibriert. Für je zwei gleichgewichtete Dreierlisten von Einheitsvektoren gelte

$$
\sum_{j=1}^3 u_ju_j^\top=\sum_{j=1}^3 v_jv_j^\top
\quad\Longrightarrow\quad
\sum_{j=1}^3f(u_j)=\sum_{j=1}^3f(v_j).
$$

Dann ist $f(a,b)=a^2$. Diese Betriebsbedingung muss für tatsächliche Zählungen separat nachgewiesen werden.

**Beweis.** Fülle kürzere Listen beidseitig gleich auf. Dann hängt $f$ nur von $r=(a^2-b^2,2ab)$ ab. Diese Abbildung trifft den ganzen Einheitskreis. Schreibe $F(r)=f(a,b)$. Für Gegenpunkte gilt $F(r)+F(-r)=1$, also $0\le F\le1$. Jeder Vektor $d$ der abgeschlossenen Scheibe mit Radius zwei ist eine Sehne $r-s$. Wegen der Paarbedingung ist $H(d)=F(r)-F(s)$ wohldefiniert. Für $d_1+d_2=d_3$ mit allen drei Vektoren in der Scheibe gilt $r_1+r_2+s_3=s_1+s_2+r_3$. Die Dreierbedingung liefert lokale Additivität von $H$. Aus $|H|\le1$ folgt $|H(d)|\le1/n$ für $\|d\|\le2/n$. Also ist $H$ stetig und durch rationale Skalierung und Grenzübergang linear auf der Scheibe. Damit $F(r)=1/2+\ell\cdot r$. Die Achsenkalibrierung gibt $\ell_1=1/2$, die Positivität $\|\ell\|\le1/2$. Folglich $\ell_2=0$.

Für **gleichgewichtete Paare** allein gilt das nicht. Eine von null verschiedene Summe zweier Kreispunkte bestimmt bereits das ungeordnete Paar. Gegenpunkte erfordern lediglich die Komplementgleichung. Die alternative Rate $g(t)=t^2/(t^2+(1-t)^2)$, $t=a^2$, besteht alle diese Paartests. Die beiden Dreiergruppen

$$
\{(1,0),(1/2,\pm\sqrt3/2)\},\qquad
\{(0,1),(\sqrt3/2,\pm1/2)\}
$$

haben beide die Matrixsumme $3I/2$. Bei zwanzig Wiederholungen und komplementären Zählerresten $1/40,39/40$ erzeugt die quadratische Rate 30 und 30 A-Zählungen, die Alternative 24 und 36. Alle vier Abläufe sind pro Schritt exklusiv. Die Alternative verändert ausdrücklich die Zählereingänge. Dieser Test unterscheidet die beiden Gesetze. Ein einzelner bestandener Dreiertest beweist keine universelle Bedingung.

## 8 · Was über den ersten stabilen Eintrag folgt

Die Ergebnisse des vorhandenen Codes sprechen gegen die Identifikation „positive stabile Registerenergie gleich einzelner Treffer“.

1. [Geschützte DRP-Register](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L66) bleiben bei nichtverschwindendem Gewinn und zwei von null verschiedenen Koeffizienten beide besetzt.
2. In [GenesisEntryObstruction](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0159/GenesisEntryObstruction.lean#L149) erzeugt eine Einheitspräparation bei anfangs dunklen Schnitten und leeren Speicherplätzen im selben ersten Schritt die Beiträge $4/9$ und $1/9$. Der Rest ist $4/9$. Beide geschriebenen Beiträge bleiben in den mitwandernden Speicherplätzen erhalten. Das ist ein Gegenbeispiel für diese mathematische Klasse. Die Präparation ist kein nachgewiesenes einzelnes Elektron.
3. [GenesisRecordFeedback](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0160/GenesisRecordFeedback.lean#L21) zeigt für das betreffende autonome Modell, dass das Hinzufügen einer alten Speichermarke künftige frische Ablesungen unverändert lässt. Eine Hemmung müsste bereits im aktiven Teil der Dynamik stattfinden. [Die Metastabilitätsabschätzung](https://github.com/antaris82/CNNA-Research/blob/dd2b09afb49fa73f218adb1ad090f681a082a5fb/PHASE_III/Phase3_0185/GenesisDRPMetastability.lean#L225) beschränkt die Auslösung unter ihren Reserveannahmen durch $q^2\le4M E_{\rm train}$. Die nötige Schranke für das tatsächlich zum zweiten Kanal gelangende Signal fehlt.

Der Entwurf [SequentialEnergyDraft](https://github.com/antaris82/CNNA-Research/blob/b17b9d542c35fbc89c035da53dc1caa162f574a0/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/SequentialEnergyDraft.lean#L36) präzisiert den Entzug für einen anderen konkreten Schreiber. Wenn die zweite Leserichtung $v$ den alten Speicherplatz nicht sieht, lautet ihre Amplitude nach dem Schreiben des normierten Modus $w$ auf Quelle $X$

$$
\langle v,X\rangle-\langle w,X\rangle\langle v,w\rangle .
$$

Für $v=w$ verschwindet sie unter den dortigen Voraussetzungen. Für $v\perp w$ bleibt sie unverändert. Im allgemeinen Fall kann ihr Quadrat durch den Kreuzterm sogar wachsen. Eine dunkle Wiederholung des ersten Lesers erzwingt somit keine Dunkelheit eines räumlich anderen Lesers.

### Kann man durch geschicktes Warten exklusive Energien bekommen?

Für eine gemeinsame CL‑109-Rotation sei $(x,y)$ das gedrehte Bild der ersten Achse. Bei den zwei Achsenpräparationen sind die linken Energien $W=1/2+xy$ und $1-W$. Bei den um $45^\circ$ gedrehten beiden Spiegelpräparationen sind sie $V=x^2$ und $1-V$. Aus $x^2+y^2=1$ folgt exakt

$$
W(1-W)+V(1-V)=1/4 .
$$

Beide gleichgewichteten Paare haben dieselbe summierte Matrix zweiter Momente. Nenne die Verteilungen der ausgewählten Phasen für die beiden Paare $\mu$ und $\nu$, jeweils gemittelt über die zwei Präparationen. Die mittleren Produkte der Registerenergien seien $\eta_W$ und $\eta_V$. Für $\operatorname{TV}(\mu,\nu)=\sup_S|\mu(S)-\nu(S)|$ folgt

$$
\eta_W+\eta_V\ge\frac{1-\operatorname{TV}(\mu,\nu)}4 .
$$

Denn $0\le 4V(1-V)\le1$ und die beiden Integrale dieser Funktion unterscheiden sich höchstens um die totale Variation. Bei identischer Phasenstatistik ist die Summe genau $1/4$. Sollten beide Paare im Grenzwert einseitige Energie zeigen, müssten ihre ausgewählten Phasenverteilungen asymptotisch vollständig unterscheidbar werden. Das gilt auch bei präparationsabhängigen Wartezeiten, sofern die ausgewählte Phase die gemeinsame Rotation festlegt. Die Schranke betrifft Energieprodukte. Sie beschränkt keine gesonderten nichtlinearen Klickregeln.

**Erweiterung auf verborgene Uhren.** Sei für jeden vollständigen Uhrzustand die Abbildung der Präparation auf die ganze geschützte Ausgangshistorie linear. Eine Seite gelte als aktiv, sobald irgendwo in dieser Historie ein stabiler von null verschiedener Eintrag steht. Sei die Verteilung der Uhrzustände für beide Achsen und ihre Überlagerung dieselbe. Wenn die Achsen mit Anteilen $p_A,p_B$ jeweils nur ihre korrekte Seite aktivieren, dann gilt für $ab\ne0$

$$
\Pr(\text{beide Seiten aktiv})\ge\max(0,p_A+p_B-1).
$$

Auf dem Schnitt der beiden erfolgreichen Achsentests bleibt durch Linearität in der Überlagerung auf jeder Seite deren eigener von null verschiedener Teil bestehen. Die Schnittwahrscheinlichkeit liefert die Schranke. Die Eintrittszeiten dürfen verschieden sein. Eine zustandsabhängige Unterbrechung der weiteren Dynamik oder eine nichtlineare Ereignisdefinition fällt aus dem Beweis heraus.

**Letzte Zirkularitätskontrolle.** Gewährt man sogar die Born-Randwahrscheinlichkeiten für zwei binäre Antworten, dann folgt nur $\Pr(0)=\Pr(2)$, wenn ihre Summe eins ist. Allgemein gilt für die Anzahl $N$ aktiver Plätze und den rechnerischen Rest $r=1-\mathbb E N$

$$
\Pr(N=0)-r=\mathbb E[(N-1)_+].
$$

Wer den Rest schon als Wahrscheinlichkeit für keinen Treffer deutet, hat Mehrfachtreffer damit ausgeschlossen. Genau diese Gleichsetzung muss eine physikalische Theorie rechtfertigen.

## 9 · Prüfziel für die nächste Formalisierung

Zuerst ist die algebraische Gleichung zwischen gerader Energiedifferenz und ungeradem Kontrast direkt an den nativen Koordinaten zu beweisen. Dann ist aus der gemeinsamen Dynamik zu bestimmen, ob sie eine steigende Referenz auswählt, wann sie zählt und ob der Zähler vor oder nach der Kanalauflösung wirkt. Bei wiederholter gleicher Präparation sind Anfangsrest, relative Phase, erster und zweiter stabiler Eintrag sowie die ungelöschten Gegenkanäle zu protokollieren. Der Vergleich von Achse und Balance muss den absoluten Durchsatz enthalten. Die frühe Aktivität aus Abschnitt 4 trennt zwei trotz gleicher Born-Kurve verschiedene Mechanismen.

Der härteste noch offene Schritt bleibt eine Zuordnung von genau einer Präparation zu genau einem stabilen Ereignis im selben dynamischen Modell. Die hier bewiesenen Vergleichssätze legen überprüfbare notwendige und hinreichende Bedingungen in abgegrenzten Klassen fest. Sie entscheiden weder die physische Einteilchenpräparation noch eine fundamentale Zufälligkeit.

**Reproduktion.** Die Begleitdatei CNNA_EF_Zeitkontrollen.py läuft mit Python 3 und NumPy. Die 450 rationalen Schritte prüfen die Registeralgebra in rationalen Rotationskoordinaten, die Abflussbilanz und den Zählerrest. Die Phasenintegrale und großen Zeittabellen verwenden Gleitkommazahlen. Die numerischen Ausgaben sind Kontrollwerte.
