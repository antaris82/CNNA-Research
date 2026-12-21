# Welche Phase überlebt im Gedächtnis?

**Ergebnis.** Auf der Skala von $P^2$ Doppelschritten gelangt ein endlicher Anteil der Anfangsenergie ins Gedächtnis. In zwei festen orthogonalen Auslesekanälen nähert sich die Aufteilung dann für jede Anfangsrichtung derselben Halbierung. Eine mitlaufende Referenz der Arität $P+k$ lässt auf genau dieser Skala einen berechenbaren Restkontrast stehen. Dazu müssen die Referenz und die Art der Auslesung verfügbar sein. Keine der beiden Rechnungen liefert ein individuelles exklusives Ereignis.

## Was aus dem Code stammt

Gelesener Stand `6e9267614d8673556c64823b155b793314ef9fb5`. Die nachfolgenden Herleitungen sind mathematische Rechnungen über den reellen Zahlen. Die angegebenen Lean-Deklarationen kennzeichnen die Anschlussstellen und ihre Voraussetzungen. Ein Kernel-Replay dieses gesamten Texts liegt nicht vor.

| Datei | Geprüfte Aussage |
|---|---|
| `PHASE_III/Phase3_0212/CL104TwoTick.lean` | `cl104_two_tick`, `cl104_a_closed`, `cl104_beta_sq` liefern den Doppelschritt und dessen Einheitsidentität. |
| `PHASE_III/Phase3_0212/C109Feeder.lean` und `C109Clock.lean` | `c109_feeder_register_energies` hat die Energien $(x+y)^2/2,(x-y)^2/2$. `c109_doubled_clock` behandelt einen ausgesuchten Ausleseschritt. Die Akkumulation aller Schritte ist eine andere Observable. |
| `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilClassicalFlow.lean`, `FoilChordClock.lean` und `CommonReferenceClock.lean` | `adjacentResponse_even_power` gibt die negative Orientierung. `chord_norm` misst die Sehne. `ff_ew_common_relative_phase` bildet die Phase des Vergleichsindex minus die des Basisindex auf der schnellen Uhr. |
| `PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean` und `CL160NativeOutletLimit.lean` | `outletMass`, `outletPhase`, `outletFiniteMoment` und `outlet_finite_moment_closed` kodieren die gewichtete geometrische Summe. `native_scaled_emission_limit` liefert die 16. `diagonal_register_limit` verlangt unter anderem die Nennerkonvergenz `hd` gegen $(16,-8)$ und `LongWindow`. |

**Einordnung.** Die geometrische Summe und das spezielle Moment $(4/5,2/5)$ sind im Code vorhanden. Im Folgenden werden für die explizite Vergleichsphase die Nennerbedingung nachgerechnet, beliebige feste Indexabstände und endliche skalierte Fenster behandelt und Fehler über alle Horizonte kontrolliert. Dies prüft die mathematische Verbindung von Paper E zu Paper F. Die physikalische Deutung als autonom erzeugte Messung in Paper H bleibt gesondert nachzuweisen.

## Welche Teile jetzt in Lean bewiesen sind

Die neuen Module verwenden den nativen Typ `TreeR QStar`. Das Symbol `r173RotationNorm` bezeichnet das **Quadrat** des Betrags. Der Analysetext verwendet für den Betrag die übliche Schreibweise $|H|$. Die beiden Module wurden gezielt mit `leanchecker` aus ihren Importen wiedergegeben. `#print axioms` weist bei ihren 27 öffentlichen Sätzen ausschließlich `propext` und `Quot.sound` aus.

| Modul und Satz | Reichweite |
|---|---|
| `src/MomentGap.lean` mit `denominator_norm`, `moment_norm_identity`, `moment_norm_strict` | Exakte Norm des Nenners für jede Einheitsphase, Identität für `MomentSpec` und strikte Abschwächung bei positivem Quadrat des Imaginärteils und $0<r<1$. |
| `rotor_moment`, `rotor_finite_norm_identity`, `rotor_finite_norm_bound`, `rotor_uniform_bound` | Für die feste Achse gilt $(1+3r)\lvert H_N\rvert^2\le (1-r)(1+r^N)^2\le4(1-r)$ in jedem endlichen Fenster. Für ein Lösungsmoment $v$ von `MomentSpec` gilt $(1+3r)\lvert v\rvert^2=1-r$. |
| `src/FixedLimit.lean` mit `emission_eq`, `norm_le_eight_over_arity_sq`, `dyadic_norm`, `fixed_moment_zero` | Für $P=b+2$ und jedes $N$ gilt $\lvert H_N\rvert^2\le(8/P)^2$. Ab $b\ge2^{k+3}$ also $\lvert H_N\rvert^2\le 2^{-2k}$. Der Index hängt nur von der Präzision ab. |
| `fixed_register_gap_zero`, `fixed_register_half_mass`, `moving_initial_long_half` | Für jede Fensterwahl und auch mit $b$ variierender Einheitsanfangsrichtung geht die C109-Registerdifferenz gegen null. Wenn die abgegebene Masse gegen $m$ geht, erhalten beide Kanäle im Grenzwert $m/2$. Bei `LongWindow` ist $m=1$. |

Die Aussagen über das scharfe asymptotische Vorzeichen und den Vorfaktor, die nahezu gleiche Referenzgeschwindigkeit, die erste dauerhafte Mehrheit und die physikalischen Bedingungen der Auslesung bleiben in diesem Teil analytische Rechnungen. Die einheitliche dyadische Schranke für die feste Achse erfordert keine Entscheidung über die Nullheit einer unbekannten reellen Zahl.

## Ein Schritt und was er voraussetzt

Schreibe $P=b+2\ge2$ für die operative Arität und $n$ für die Zahl der Doppelschritte. In der komplexen Schreibweise einer reellen Ebene gilt

$$
\lambda_P=(P-1)/P^3,\quad
\theta_P=-4\arcsin\sqrt{\lambda_P},\quad
a=\cos\theta_P=1-8\lambda_P(1-\lambda_P),\quad
r=a^2,\quad \varepsilon=1-r=\sin^2\theta_P .
$$

Die Formel folgt durch Quadrieren der Einzeldrehung mit Koordinaten $(2\lambda_P-1,2\sqrt{\lambda_P(1-\lambda_P)})$. Es gilt $0<\lambda_P\le1/8$, $1/8\le a<1$, $0<r<1$. Das Vorzeichen des Sinus folgt aus der Orientierung, nicht aus dem Kosinus allein.

**Vorzeichenkonvention dieses Abschnitts.** Die native Amplitude ist $\beta=-\sqrt\varepsilon$. Für die folgenden Energieformeln wechseln wir das Vorzeichen von Eingang und Ausgang zugleich. Damit ist der hier geschriebene positive Kopplungsfaktor mit der nativen Drehung verträglich. Bei vorgegebenem kohärentem Eingang muss man den Vorzeichenwechsel mitführen.

**Modellannahme.** Aus $x_0=e^{i\alpha}$ werden $x_{n+1}=a e^{i\theta_P} x_n$ und ein vor der Drehung geschriebener Eintrag $y_n=\sqrt\varepsilon\,x_n$. Verschiedene Alter liegen orthogonal, beide Komponenten werden getrennt gespeichert. Der Schritt lässt sich energieerhaltend mit einem ankommenden Wert $w$ realisieren,

$$
(x,w)\longmapsto
\big(e^{i\theta_P}(a x-\sqrt\varepsilon\, w),\,
      \sqrt\varepsilon\,x+a w\big).
$$

Die beiden Spalten sind orthonormal. Ein bilateraler Schiebespeicher führt jeweils den nächsten eingehenden Wert zu und transportiert die abgegebenen Werte weg. Bei leerem Eingang ergibt sich genau die Rekursion. Ein anderer Eingang oder eine Rückführung ändert sie. Diese spezielle Kopplung, die Anfangsbelegung und die Wahl der beobachteten Kanäle sind zusätzliche Daten. Die Zahl der Verzweigungen in Ω legt sie allein nicht fest. Ein nach der Drehung geschriebener Eintrag $\sqrt\varepsilon\,e^{i\theta_P}x_n$ ändert die Anfangsphase um $\theta_P$. Die Wahl $\sqrt\varepsilon\,x_{n+1}$ würde dagegen die Bilanz verletzen.

## Die genaue Auslesung

Sei $Q$ die Referenzarität. In der Richtung Signal minus Referenz ist $\Delta=\theta_P-\theta_Q$. In der Richtung der gemeinsamen Referenzuhr ist $\Delta=\theta_Q-\theta_P$. Für eine feste Ausleseachse setze $\Delta=\theta_P$. Schreibe $\phi$ für den Anfangswinkel der jeweils gewählten Differenz relativ zur ersten Messachse, einschließlich eventueller Versätze beim Einschreiben. Werden beide Phasen erst nach einer Drehung verglichen, ist $\phi$ um $\Delta$ zu erhöhen.

$$
\begin{aligned}
L_N&=\varepsilon\sum_{n=0}^{N-1}r^n\cos^2(\phi+n\Delta),&
R_N&=\varepsilon\sum_{n=0}^{N-1}r^n\sin^2(\phi+n\Delta),\\
M_N&=L_N+R_N=1-r^N,&
D_N&=L_N-R_N=\Re(e^{2i\phi}H_N),\\
H_N&=\varepsilon\frac{1-(r e^{2i\Delta})^N}{1-r e^{2i\Delta}} .
\end{aligned}
$$

Damit sind $L_N,R_N=(M_N\pm D_N)/2$. Die Verdopplung der Phase entsteht beim Quadrieren. Mit C109 und Anfangsvektor $(1,0)$ gilt $\phi=-\pi/4$, also $D_N=\Im H_N$. Der Betrag $|H_N|$ ist der größte absolute Unterschied bei frei variierter Anfangsphase. Der normierte Kontrast $|H_N|/M_N$ ist nur für $N>0$ definiert. Bei $N=1$ beträgt er exakt eins.

Ein festes Register reicht für die mitlaufende Messung nur aus, wenn die beiden Komponenten jedes Alters noch als Amplituden zugänglich sind. Dann kann man das Alter $n$ mit $e^{-in\theta_Q}$ auswerten, gegebenenfalls komplex konjugieren und anschließend quadrieren. Bereits aufsummierte zwei Energien reichen dafür im Allgemeinen nicht. Eine alternative autonome Realisierung dreht beim Altern jede gespeicherte Ebene konstant um $\theta_Q$. Beim Auslesen nach $N$ Schritten hat der Beitrag $n$ dann den Winkel $\alpha+(N-1)\theta_Q+n(\theta_P-\theta_Q)$. Vor dem Moment steht der zusätzliche Faktor $e^{2i(N-1)\theta_Q}$. Eine mitlaufende Endachse entfernt ihn. Ohne diese Korrektur kann der Betrag stabil bleiben, während die Aufteilung oszilliert. Diese Konstruktion mischt die beiden Gedächtnisbahnen. Sie setzt ihre individuelle Unveränderlichkeit außer Kraft.

## Feste Achse und alle Horizonte

Durch Dreiecksungleichung und Ausmultiplizieren des Nenners folgt für jedes $N\ge0$

$$
|H_N|\le\min\left\{M_N,\,
\frac{\varepsilon(1+r^N)}{\sqrt{\varepsilon^2+4r\sin^2\Delta}}\right\}.
$$

Für $\Delta=\theta_P$ ergibt sich

$$
|H_N|\le (1+r^N)\sqrt{\frac{\varepsilon}{1+3r}}
\le 2\sqrt{\frac{\varepsilon}{1+3r}}\le\frac{8}{P}.
$$

Die letzte Abschätzung folgt aus $\varepsilon\le16\lambda_P$. Der asymptotische Vorfaktor ist scharf. Es gilt $P\sqrt\varepsilon\to4$. Wähle $N$ als nächste ganze Zahl zu $\pi/(2|\theta_P|)$. Dann $N\sim\pi P/8$, $r^N\to1$ und $e^{2iN\theta_P}\to-1$. Daher

$$
\lim_{P\to\infty} P\sup_{N\ge0}|H_N|=4,\qquad
\lim_{P\to\infty}P|H_\infty|=2 .
$$

Für die ursprünglichen Koordinaten und $x_0=1$ ist der unendlich akkumulierte Unterschied sogar $\Re H_\infty=\varepsilon(1+2r)/(1+3r)$. Das folgt durch Erweitern mit dem konjugierten Nenner. Die imaginäre Komponente $r\sin(2\theta_P)/(1+3r)$ hat eine andere Größenordnung.

## Zwei Uhren aus demselben Schritt

Die Sehne $h_P=|e^{i\theta_P}-1|=4\sqrt{\lambda_P(1-\lambda_P)}$ erfüllt $a=1-h_P^2/2$ und $\varepsilon=h_P^2(1-h_P^2/4)$. Deshalb zählt die Phasenuhr $Nh_P$ und die Abgabeuhr $N\varepsilon$. Für festes $P$ sind beide diskret und proportional, doch der Umrechnungsfaktor $\varepsilon/h_P$ geht gegen null.

| Fenster bei wachsendem $P$ | Geschriebene Energie $M_N$ | Feste Achse |
|---|---|---|
| $N/P\to c>0$ endlich | $M_N\sim16c/P$ | $H_N/M_N\to e^{-4ic}\sin(4c)/(4c)$ |
| $P\ll N\ll P^2$ | $M_N\sim16N/P^2\to0$ | $|H_N|/M_N\to0$ |
| $N/P^2\to\tau\in(0,\infty)$ | $1-e^{-16\tau}$ im Grenzwert | beide Kanäle jeweils die Hälfte |
| $N/P^2\to\infty$ | $M_N\to1$ | beide Kanäle jeweils $1/2$ im Grenzwert |

Die erste Zeile folgt aus der Riemannsumme für $\int_0^1e^{-8icu}\,du$, da $r^n$ dort gleichmäßig gegen eins geht. Für die übrigen Zeilen genügen die uniforme Schranke und $-P^2\log r\to16$. Insbesondere ist der normierte Kontrast für $N\gg P$ klein. Das gilt keineswegs gleichmäßig bis zum ersten Schritt. Eine gemeinsame kontinuierliche Zeit mit einer festgelegten physikalischen Einheit folgt aus diesen beiden Skalierungen noch nicht.

## Benachbarte Referenz und scharfe Unterscheidung

Setze $Q=P+k\ge2$ mit festem ganzzahligem $k$ und $\Delta=\eta(\theta_Q-\theta_P)$, $\eta\in\{1,-1\}$. Taylorentwicklung von Quadratwurzel und Arkussinus bei $1/P=0$ gibt

$$
\theta_P=-4/P+2/P^2+O(P^{-3}),\qquad
P^2\Delta=4\eta k+O_k(P^{-1}).
$$

Daraus folgen $P^2(1-r e^{2i\Delta})\to16-8i\eta k$ und für $\tau=N/P^2$

$$
F_{\eta,k}(\tau)=\frac{2}{2-i\eta k}\big(1-e^{-(16-8i\eta k)\tau}\big),
\qquad H_N=F_{\eta,k}(\tau)+O_k(P^{-1}).
$$

**Explizite Fehlerkontrolle.** Setze $v=-P^2\log r$, $w=2P^2\Delta$, $d=\varepsilon/(1-r e^{2i\Delta})$, $d_*=2/(2-i\eta k)$. Es gilt $H_N=d(1-e^{-(v-iw)\tau})$ exakt. Integration der Exponentialfunktion auf dem Verbindungssegment der beiden Exponenten und $\sup_{t\ge0}t e^{-mt}=1/(em)$ für $m>0$ ergeben für alle $N$

$$
|H_N-F_{\eta,k}(N/P^2)|
\le 2|d-d_*|+
\frac{|d_*|\sqrt{(v-16)^2+(w-8\eta k)^2}}{e\min(v,16)} .
$$

Für $M_N$ genügt $|v-16|/(e\min(v,16))$. Die rechten Seiten sind endlich aus den gewählten Parametern auswertbar. Bei $N=\lfloor tP^2\rfloor$ tritt für den Vergleich mit $F_{\eta,k}(t)$ höchstens $16/P^2$ hinzu, weil $|F'_{\eta,k}|\le16$. Bei $t=\infty$ verwendet man direkt den Rest $|H_N-d|=|d|r^N$.

* Für $k=0$ gilt exakt $H_N=M_N$. Die gesamte Anfangsabhängigkeit bleibt erhalten. Eine Achse, die nur einen Kanal belegt, ist hier bereits auf die Eingangsrichtung abgestimmt.
* Für $k=1$ und $\eta=1$ ist $d_*=(4+2i)/5$. Damit ist die Nennerannahme aus CL160 für diese konkrete Phase im reellen Vergleichsmodell erfüllt. Bei C109, Anfangsvektor $(1,0)$ und langem Fenster erhält man $(7/10,3/10)$. Für $\eta=-1$ werden die Werte vertauscht. Auf den ursprünglichen Koordinatenachsen statt C109 sind es $(9/10,1/10)$. Die Zahlen sind Energieanteile.
* Für beliebiges festes $k$ ist der maximale normierte Langzeitkontrast $2/\sqrt{4+k^2}$. Die Wahl des relativen Anfangswinkels bestimmt, welcher Anteil davon sichtbar wird.
* Sind $P,Q\to\infty$ und $|P-Q|\to\infty$, verschwindet $|H_N|$ gleichmäßig in $N$. Denn $\theta_P=f(1/P)$ mit $f(u)=-4\arcsin(u\sqrt{1-u})$ und $f'(0)=-4$. Nach dem Mittelwertsatz ist $|\sin\Delta|$ asymptotisch $4|P-Q|/(PQ)$. Die allgemeine Schranke ist folglich $O(Q/(P|P-Q|))=O(1/P+1/|P-Q|)$. Selbst $Q/P\to1$ genügt daher nicht. Das Beispiel $Q=P+\lfloor\sqrt P\rfloor$ unterscheidet die beiden Uhren.

## Gegenprobe zur Einzelauswahl

Mit $t_n=\phi+n\Delta$ und $B_N=\varepsilon\sum_{n<N}r^n\sin t_n\cos t_n$ ist die Determinante der zweidimensionalen Gram-Matrix durch Ausmultiplizieren

$$
L_N R_N-B_N^2
=\frac{M_N^2-|H_N|^2}{4}
=\varepsilon^2\sum_{0\le i<j<N}r^{i+j}\sin^2((j-i)\Delta)
\ge\varepsilon^2 r\sin^2\Delta\qquad(N\ge2).
$$

Bereits die ersten zwei Einträge erzwingen bei $\sin\Delta\ne0$ in **jeder** festen Auslesebasis zwei strikt positive Summen. Die Untergrenze darf mit $P$ verschwinden. Bei exakt mitlaufender Referenz ist die Matrix dagegen vom Rang eins, sobald Energie abgegeben wurde. Auch dann hängen die Portanteile von der Ausrichtung ab. Die Reduktion auf zwei Summen kann Phaseninformation verbergen, obwohl eine anders gewählte Auswertung desselben Amplitudenspeichers sie noch erfasst.

**Offene Beweispflicht.** Der Sechsarm-Schritt realisiert diese Abgabe bei leerem Zulauf für einen gewählten Rotor. Weiter herzuleiten sind die Auswahl dieses Schritts, die Zulaufbedingung, die mitlaufende Referenz und die Verfügbarkeit des gewählten Zugriffs. Eine Regel für einen exklusiven, stabilen und einzeln beobachtbaren Eintrag mit empirisch geprüfter Häufigkeitsverteilung fehlt in diesem Modell. Der Nachweis einer gedämpften Interferenzsumme allein trägt diese Folgerung nicht.


## Wann reicht ein Vorsprung für eine dauerhafte Mehrheit?

Hier wird die Idee von `FirstEvent.locked_iff_majority` aus `src/FirstEvent.lean` für **reelle** Gewichte direkt nachgerechnet. Der Lean-Satz über natürliche Zahlen lässt sich hier nicht unmittelbar instanziieren. Voraussetzung ist, dass nur noch nicht geschriebene Energie verteilt werden kann und frühere Summanden erhalten bleiben. Das schließt die oben besprochene Mischung bereits gespeicherter Kanäle bei starrer Endachse aus.

Schreibe $s_N=r^N$, $d=\varepsilon/(1-r e^{2i\Delta})$ und $D_\infty=\Re(e^{2i\phi}d)$. Ein Vorsprung übersteht jede mögliche spätere Aufteilung der Restenergie genau dann, wenn $|D_N|>s_N$, äquivalent zu $\max(L_N,R_N)>1/2$. Bei Gleichheit ist ein Gleichstand noch erreichbar. Die geometrische Summe ergibt

$$
|D_N-D_\infty|\le |d|s_N,\qquad |d|\le1.
$$

Bei $D_\infty=0$ gibt es daher nie eine robuste Mehrheit. Bei $D_\infty\ne0$ gibt es sie nach endlich vielen Schritten. Für $|d|<1$ gilt

$$
s_N<\frac{|D_\infty|}{1+|d|}
\quad\Longrightarrow\quad |D_N|>s_N
\quad\Longrightarrow\quad s_N<\frac{|D_\infty|}{1-|d|}.
$$

Damit folgt aus $-\log r\sim16/P^2$ für den ersten robusten Schritt $N_*$ bei fester Achse und Anfangsvektor $(1,0)$

$$
N_* \sim
\begin{cases}
P^2\log(P)/16 & \text{für die C109-Ports, da } |D_\infty|\sim 2/P,\\
P^2\log(P)/8 & \text{für die ursprünglichen Achsen, da } |D_\infty|\sim12/P^2 .
\end{cases}
$$

Die endliche Entscheidung kann also bei jeder hinreichend großen Arität existieren und auf jedem festen Fenster $N\le tP^2$ im Grenzübergang verschwinden. Ohne positive untere Schranke für $|D_\infty|$ ergibt sich keine allgemeine Frist. Die bedingte mathematische Alternative ist kein Entscheidungsverfahren für die Nullheit beliebiger reeller Eingaben.

Für den Vergleich $k=1,\eta=1$ auf C109 gilt dagegen $N_*/P^2\to t_*$, wobei

$$
\frac25 e^{16t_*}=1+\frac45\sin(8t_*)+\frac25\cos(8t_*),
\qquad t_*\approx 0{,}09545207 .
$$

Das ist die Gleichung $\Im F_{1,1}(t_*)=e^{-16t_*}$. Die linke Kanalenergie im Grenzmodell hat die Ableitung $8e^{-16t}(1+\sin(8t))$, steigt strikt von null auf $7/10$ und durchquert $1/2$ genau einmal. Die rechte bleibt unter $1/2$. Die uniforme Fehlerkontrolle und die Monotonie der endlichen Summen schließen den ersten Durchgang zwischen beliebig nahe gelegenen Zeiten beiderseits von $t_*$ ein. Die Dezimalzahl ist eine numerische Bisektion. Eine dauerhafte Mehrheit in einer gewählten Auslesung ist mit zwei gleichzeitig positiven Registern vereinbar.
