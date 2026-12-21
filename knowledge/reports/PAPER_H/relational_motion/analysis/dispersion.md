# Bewegte Uhren in zwei gekoppelten Transportrichtungen

**Stand 21.12.2026. Analytisches Vergleichsmodell für Paper H mit Anschlüssen an D2, E und F.** In diesem Modell kann eine lokale Änderung der Taktfolge einen dauerhaften gerichteten Transport auslösen. Zwei im Ruhezustand gleich kalibrierte Vergleichsuhren zeigen bei Bewegung verschiedene Gangraten. Eine davon erfüllt das relativistische Verhältnis exakt als lineare Antwort. Ruheeichung bedeutet in diesem Text $k=0$. Auch bei $k=\pi$ ist die Gruppengeschwindigkeit null. Dort hat die Zelluhr die Rate $-1$. Die aus dem gewöhnlichen Zellrotor abgelesene Uhr erfüllt es im Allgemeinen erst im langwelligen Grenzfall. Die Herleitungen dieses Textes sind reelle und komplexe Rechnungen außerhalb des Lean-Beweiskerns.

## 1. Vom vorhandenen Schritt zur zusätzlichen Verschaltung

Gelesener Projektstand ist 6e9267614d8673556c64823b155b793314ef9fb5. Die Phasenangaben beziehen sich auf PHASE_III/.

- Phase3_0092/WaveCore.lean beweist mit cnnaWaveGenerator_skew und cnnaWaveGenerator_square Schiefsymmetrie und das negative spektrale Quadrat. Die Variable k in cnnaWaveA ist dort ein Cayley-Parameter. Sie liefert keine Identifikation mit der unten verwendeten Wellenzahl.
- Phase3_0172/GenesisBilateralBuffer.lean liefert mit ff_buffer_arm_gram und ff_buffer_arms_orthogonal orthogonale Leitungen. In GenesisLateralNamed.lean ergeben ff_lateral_limit_arrows, ff_lateral_limit_energy und ff_lateral_limit_inverse den bilateralen Schieber. Die Ausgangsmoden tragen die Indizes $j\ge0$, die Eingangsmoden den Index $-1-j$. Zwei getrennte Armpaare erlauben zwei gegenläufige Richtungen.
- Phase3_0212/CL104TwoTick.lean liefert cl104_a_closed und cl104_beta_sq. Verwende $P=b+2$, $\lambda=(P-1)/P^3$, $\alpha=4\arcsin\sqrt{\lambda}$, $a=\cos\alpha=1-8\lambda(1-\lambda)$, $m=\sin\alpha=|\beta|$. Die Orientierung einer Achse wird so gewählt, dass $m>0$. Es gilt $0<a<1$, $0<m<1$. Das Zeichen $m$ bezeichnet vorerst einen Mischungskoeffizienten.
- Interfaces/LocalGlobalBridge/Rootless_Global/G639HaarAmbientRotation.lean enthält r174AmbientRotation_onFrame und r174AmbientRotation_pair. Für endlich belegte Leitungen genügen je Schritt endlich viele dieser Drehungen. Ein Paket mit Träger in $[-J,J]$ benötigt nach $n$ gewöhnlichen Schritten nur die Zellen in $[-J-n,J+n]$. Ein zusätzlicher Nachbarpuls kann eine weitere Zelle erfordern.

**Hinzugefügt** werden die gemeinsame Nummerierung der beiden Leitungen, ihre räumliche Interpretation, eine Drehung auf jeder gleich nummerierten Zelle bei jedem Schritt und die Wahl einer Vergleichsuhr. Die einseitige Ablage einer einzigen Quelle hat diese wiederholten Zellkopplungen nicht. Im reellen abgeschlossenen Leitungsraum setzt sich die isometrische Vorschrift für endlich getragene Vektoren durch Dichtheit fort. Für eine konstruktive Näherung genügt eine Schranke für die ausgelassene Norm, da die Evolution den Normfehler exakt erhält. Ein nativer Nachweis der unendlichen Kopplung auf dem gesamten Ω-Träger sowie die Auswahl des Schritts aus Ω stehen aus. Die komplexen Rechnungen sind auch auf zwei reellen Quadraturen möglich.

Setze die Zellenweite und einen Vergleichsschritt jeweils auf eins. Für die Zelle $j$ gilt

$$
R'_{j+1}=aR_j-mL_j,\qquad L'_{j-1}=mR_j+aL_j .
$$

Die Vorschrift erhält die Summe der beiden Kanalenergien über alle Zellen und hat eine explizite Umkehrung durch Rückschieben und Gegendrehung. Mit $\widehat\psi(k)=\sum_j e^{-ikj}\psi_j$ ist ihr Symbol

$$
W(k)=\begin{pmatrix}e^{-ik}&0\\0&e^{ik}\end{pmatrix}
\begin{pmatrix}a&-m\\m&a\end{pmatrix},\qquad \cos\omega=a\cos k,\quad 0<\omega<\pi .
$$

Die letzte Gleichung folgt aus Spur und Determinante. Sie ist eine Konsequenz der Schaltung. In knowledge/reports/PAPER_H/CLOCKS.md wird dagegen eine Zielfrequenz bei der Wahl der Aritäten vorgegeben. Die Wahl der Schaltung bleibt auch hier zu begründen.

## 2. Drei unabhängige Ablesungen

Das Spektralpaar ist $e^{\mp i\omega}$. Definiere die zentrale zeitliche Differenz $H=(W^\dagger-W)/(2i)$ und setze $p=a\sin k$. Dann

$$
H=\begin{pmatrix}p&-im e^{-ik}\\im e^{ik}&-p\end{pmatrix},\qquad
H^2=(m^2+p^2)I,\qquad E=\sin\omega=\sqrt{m^2+p^2}.
$$

Auf dem Zweig $e^{-i\omega}$ ist die Gruppengeschwindigkeit $v=\partial_k\omega=p/E$. Sie entspricht der Differenz der Besetzungen der Richtungen im normierten Eigenvektor. Der größte Betrag ist $a$ bei $|k|=\pi/2$. Für die beiden ungemischten Verschiebungen beträgt die Signalgrenze eine Zelle je Schritt. Ein exakt lokalisierter Einzelzustand gehört im Allgemeinen beiden Zweigen an.

**Nachbaruhr.** Die zusätzliche reelle Drehung um $\delta$ auf jedem disjunkten Paar $(R_j,L_{j-1})$ hat das Symbol $\exp(-i\delta B)$ mit

$$
B(k)=\begin{pmatrix}0&-ie^{-ik}\\ie^{ik}&0\end{pmatrix}.
$$

Zwei konstante Schaltungen mit entgegengesetztem Vergleichswinkel liefern die Signale $\omega_\delta,\omega_{-\delta}$. Aus der Spur von $\exp(-i\delta B)W$ ergibt sich

$$
\cos\omega_\delta=a\cos k\cos\delta-m\sin\delta,\qquad
\lim_{\delta\to0}\frac{\omega_\delta-\omega_{-\delta}}{2\delta}
=\frac{m}{E}=\sqrt{1-v^2}.
$$

Das ist eine im Ruhezustand auf eins kalibrierte relative Gangrate. Die Messvorschrift verwendet weder die Geschwindigkeit noch eine vorgegebene Lorentztransformation. Der Grenzwert vergleicht zwei infinitesimal verschieden gekoppelte Entwicklungen. Ein einzelner isolierter Rotor enthält damit noch keine zweite, physisch realisierte Uhr.

**Zelluhr.** Ersetze stattdessen $\alpha$ in der ursprünglichen Zellrotation durch $\alpha\pm\delta$. Dann ergibt die gleiche Differenzmessung $\partial_\alpha\omega=m\cos k/E$. Bei $k=0$ stimmen beide Uhren überein. Bei $k=\pi/2$ zeigt die Zelluhr null, die Nachbaruhr $m$.

**Mitbewegte Phase.** Entlang des Schwerpunkts eines schmalen Pakets ist die natürliche Trägerphase pro Schritt $\omega-kv$. Ihr Verhältnis zur Ruhephase beträgt $(\omega-kv)/\alpha$. Bei $k=\pi/2$ ist dies $\pi(1-a)/(2\alpha)$, im Allgemeinen verschieden von $m$. Die Phase ist eine lokale Bandablesung unter Verwendung des fortgesetzten Phasenzweigs. Ein normalisierbares Paket benötigt eine endliche Bandbreite.

**Fehler der Messung.** Beide Winkelvariationen erfüllen $\cos f=A\cos\delta-C\sin\delta$ mit $A^2+C^2\le1$. Für $b^2=1-A^2-C^2$ gilt $|f'|\le1$, $f''=b^2\cos f/\sin^3 f$ und $|f'''|\le3/\sin^2 f$. Denn $b^2\le\sin^2 f$. Für $|\delta|\le m/2$ ist $\sin f\ge m/2$. Die symmetrische Differenz weicht daher höchstens um $2\delta^2/m^2$ von der Gangrate ab.

Bei gleicher normierter Präparation im positiven Band mit $|k-k_0|\le\eta$ gilt für die Nachbaruhr sogar

$$
\left|\langle W_{-\delta}^n\psi,W_\delta^n\psi\rangle-
 e^{-2in\delta m/E(k_0)}\right|
\le4|\delta|/m+2n|\delta|\left(2\delta^2/m^2+\eta/m\right).
$$

Hier ist $W_\delta=e^{-i\delta B}W$. Für den ursprünglichen Eigenvektor beträgt die Norm seines Anteils im jeweils falschen Band höchstens $|\delta|/m$. Dazu projiziert man die Differenz der beiden Schritte mit Norm höchstens $|\delta|$ auf dieses Band. Der Abstand der beteiligten Eigenwerte ist $2\sin((f+\omega)/2)\ge m$. Der akkumulierte Phasenvergleich kostet zusätzlich höchstens die angegebene Differenzenabweichung und die Variation von $m/E$ mit Ableitung vom Betrag höchstens $1/m$. Das liefert die Schranke mit einem Faktor zwei für jedes der beiden verglichenen Signale. Um beispielsweise eine endliche Schwebung mit $n|\delta|=O(1)$ zu beobachten, reichen $|\delta|/m\to0$ und $\eta/m\to0$.

## 3. Bewegungsbeginn durch eine örtlich verschiedene Taktfolge

Eine räumlich gleichförmige Änderung des Vergleichswinkels ergibt bei $k=0$ weiterhin $\partial_k\omega_\delta=0$, solange die Bänder getrennt bleiben. Eine reine Umnummerierung der Takte verändert die Bahn nur in ihrer Parametrisierung.

Nimm nun $\psi_0=(1,i)/\sqrt2$ an Zelle null. Die Energie bleibt unter dem freien Schritt spiegelsymmetrisch, weil die räumliche Spiegelung zusammen mit $(R,L)\mapsto(-L,R)$ mit $W$ vertauscht und den Start nur um eine Phase ändert. Eine einzelne **örtliche** Zusatzdrehung $\delta$ nach dem ersten Schritt auf dem Paar $(R_1,L_0)$ bricht diese Symmetrie. Ein zusätzlicher Nachbarrotortakt kann durch $\delta=\alpha$ gewählt werden. Danach läuft wieder ausschließlich $W$. Diese einmalige Störung ist eine vorgegebene Intervention.

Schreibe $s=\sin\delta$, $c=\cos\delta$. Bis auf eine irrelevante globale Phase erhält man nach dem Eingriff

$$
\widehat\psi_1(k)=\frac{(ce^{-ik},\,ie^{ik}+s)}{\sqrt2},
\qquad X_1=-s^2/2,
$$

wobei $X_n$ das erste Moment der normierten Energie im Ortsraum bezeichnet. Es gilt für jedes feste $P$

$$
\lim_{n\to\infty}\frac{X_n}{n}=-(1-m)s^2,\qquad
\lim_{n\to\infty}\frac{\mathrm{Var}_n}{n^2}
=(1-m)-(1-m)^2s^4>0 .
$$

**Beweis.** Der Ortsoperator ist $i\partial_k$. Der Geschwindigkeitsoperator für einen Schritt ist $A=iW^\dagger\partial_kW$ mit Norm eins. Sein banddiagonaler Anteil ist $V=vH/E$, da die Eigenphasen entgegengesetzte Ableitungen besitzen. In der Summe über $n-1$ freie Schritte ist die Norm des verbleibenden außerdiagonalen Terms höchstens $1/m$ nach der geometrischen Summenformel mit Quotient $e^{2i\omega}$. Folglich weicht $X_n/n$ von $\langle V\rangle_{\psi_1}$ höchstens um $(|X_1-\langle V\rangle_{\psi_1}|+1/m)/n$ ab. Auf dem endlich unterstützten Zustand konvergiert auch der durch $n$ geteilte zurücktransportierte Ortsoperator angewandt auf diesen Zustand in Norm gegen $V\psi_1$.

Direkte Multiplikation liefert $\widehat\psi_1^\dagger H\widehat\psi_1=mc\cos k+a\sin k(-s^2+s\sin k)$. Im Integral von $pH/E^2$ gegen den Zustand verschwinden die ungeraden Anteile. Das Mittel von $p^2/E^2$ über die Periode ist $1-m$, weil das Mittel von $1/(m^2+a^2\sin^2 k)$ durch $u=\tan k$ auf einem Quadranten gleich $1/m$ ist. Für das zweite Moment gilt $V^2=v^2I$ und $\|\widehat\psi_1\|^2=1-s\sin k$. Also erhält man das oben angegebene Ergebnis.

Bei der am Ursprung gespiegelten Zusatzdrehung auf $(R_0,L_{-1})$ kehrt sich der Drift um. Weder die Gesamtnorm noch der Erwartungswert von $H^2$ ändern sich in diesem Beispiel. Letzterer ist vor und nach dem Puls $m^2+a^2/2$. Für einen einzelnen nativen Zusatztakt $\delta=\alpha$ geht die Geschwindigkeit wie $-16/P^2$ gegen null, wenn $P$ wächst. Ein endlicher Drift im Grenzfall braucht eine eigene Skalierungsbegründung. Das Ergebnis ist ein gerichteter Transport nach einmaliger lokaler Taktänderung. Die wachsende Varianz schließt hier eine starre kompakte Anregung aus.

## 4. Trägheitsmaß und Grenze der Energieinterpretation

Auf dem positiven Zweig gilt

$$
\omega''(k)=\frac{a m^2\cos k}{E^3},\qquad
\omega(k)-\alpha=\frac{a}{2m}k^2+O_\alpha(k^4)
=\frac12\frac{m}{a}v^2+O_\alpha(v^4).
$$

Dies folgt bei festem $0<\alpha<\pi/2$ durch Ableiten und lokales Invertieren bei $k=0$. Das reziproke Krümmungsmaß $m/a$ beschreibt im Bereich kleiner Wellenzahlen, wie stark sich $v$ bei Änderung von $k$ ändert. Eine abweichende, ebenfalls exakt messbare spektrale Beziehung ist

$$
E-m=\frac{p^2}{E+m}=m\left(\frac1{\sqrt{1-v^2}}-1\right).
$$

Sie betrifft den positiven Eigenwert des zentralen Differenzenoperators. Die Phase $\omega$ ist dagegen der Generator des gewählten diskreten Frequenzzweigs. Die beiden Kennzahlen $m$ und $m/a$ unterscheiden sich bei endlicher Skala. Weder ist dadurch die physikalische Masseneinheit festgelegt noch ist ein Kraftgesetz bewiesen. Die Normenergie des CNNA-Trägers lässt sich durch Multiplikation des gesamten Zustands mit einer Konstanten erhöhen, ohne die normierte Bahn zu ändern. Eine spektrale Erhöhung allein legt keine Richtung fest, da $k$ und $-k$ dieselbe Frequenz besitzen. Eine physikalische Arbeitseinspeisung bräuchte eine konkrete Wechselwirkung samt Rückstoß und Bilanz.

Ein Test bei endlicher Skala macht die Grenze sichtbar. Für $k=\pi$ sind beide Gruppengeschwindigkeiten null, obwohl $\omega=\pi-\alpha$ anstelle von $\alpha$ vorliegt. Außerdem ist $|p|\le a$. Die formale Hyperbel in $(E,p)$ hat für diesen Schritt nur einen beschränkten Ausschnitt. Eine vollständige Lorentzgruppe auf allen Zuständen folgt daraus nicht.

## 5. Kontrollierter gemeinsamer Grenzfall

Sei $h=\sqrt{\alpha^2+k^2}\le1$. Dann gelten

$$
0\le h^2-E^2\le h^4/2,\quad E\ge h/2,\quad
|\omega-h|\le h^3,\quad |v-k/h|\le 2h^2,\quad |m/E-\alpha/h|\le4h^2/3 .
$$

Für die erste Ungleichung verwende $0\le x^2-\sin^2 x\le x^4/3$ und $\sin^2\alpha\sin^2 k\le\alpha^2 k^2$. Wegen $\cos\omega>0$ gilt $E\le\omega\le\pi E/2$ und $0\le\omega-E\le\omega^3/6$. Damit ist $|\omega-h|\le\max(h-E,\omega-E)\le h^3$. Aus $|p-k|\le |k|^3/6+\alpha^2|k|/2\le h^3/2$ und $h-E\le h^3/2$ folgen die angegebenen Quotientenabschätzungen. Damit beträgt die Abweichung der mitbewegten Phasenuhr von der Nachbaruhr höchstens $5h^3/\alpha$. Die Zelluhr weicht um höchstens $k^2/2$ ab.

Für $P\to\infty$ mit $k=\alpha u$ bei beschränktem $u$ folgt

$$
\frac{\omega}{\alpha},\,\frac E\alpha\longrightarrow\sqrt{1+u^2},\qquad
v\longrightarrow \frac{u}{\sqrt{1+u^2}},\qquad
\frac{\omega-kv}{\alpha},\;\partial_\alpha\omega,\;\frac mE
\longrightarrow\frac1{\sqrt{1+u^2}} .
$$

Die drei unabhängig definierten Gangraten stimmen also bis zu Fehlern der Ordnung $\alpha^2$ überein. Das ist eine gemeinsame Grenzkinematik für genügend kleine Wellenzahlen bei festgehaltenem Verhältnis und in der gewählten Leitung. Die Identifikation räumlicher Distanz, eine dynamische Herstellung der Vergleichsuhren, deren universelle Synchronisation und die Übertragung auf die anderen Sektoren der Theorie sind offen.

## 6. Reproduzierbare Gegenprüfungen

Das begleitende Programm dispersion.py benötigt nur die Python-Standardbibliothek. In 1 456 numerischen Einzelprüfungen werden unter anderem die Matrix, Bandgeschwindigkeit, beide differenziell gelesenen Uhren, Überlappungen von neun diskreten Fourierkomponenten und die Ortsraumentwicklung ohne Randkontakt geprüft. Die Anzahlen bezeichnen Prüfprädikate, keine unabhängigen Versuche. Bei $P=4$ und $\delta=\alpha$ ergibt die direkte freie Entwicklung nach der ersten Störung $X_{768}/768\approx-0{,}13716850$ gegenüber dem Grenzwert $-0{,}13725058$. Der gespiegelte Eingriff liefert den entgegengesetzten Wert. Diese Rechnungen dienen der Kontrolle der Herleitungen. Der Ansatz beansprucht keine externe Priorität und keine neue empirische Bestätigung.
