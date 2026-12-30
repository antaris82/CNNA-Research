# Welche Richtung erbt die komplexe Struktur von Ω?

**CNNA · Forschungsnotiz für A.2 und C.1 · 30. Dezember 2026**

Basis der nativen Prüfung ist [1f91a212](https://github.com/antaris82/CNNA-Research/tree/1f91a2127cb34fcc04724cb8ab4554310972d50e). Der Bezugstext ist [A.2R16, §8.1](https://github.com/antaris82/CNNA-Research/blob/6e37090cf3bb15df38602b7bb014c483576c91b8/papers/A.2/CNNA_A2R16_EN.tex#L1920-L1929). Die Notiz und die zehn Lean-Module sind ein isolierter Prüfentwurf. Sie ändern weder das Manuskript noch den Integrationsstand.

## 1. Ergebnis und Reichweite

Eine Kante und ihr Nachfolger lassen sich bereits an der Wortstruktur von Ω unterscheiden. Auf dem reellen Kantenraum bleibt diese Richtung im Polarfaktor messbar. Für das in A.2 festgelegte $K=S-S^*$ und den $j$-ten Nachfolger $f_j(e)$ einer Einheitskante $e$ gilt

$$
\boxed{\quad \frac{8}{5\pi}\,w_j
\ \le\ \langle f_j(e),J_0 e\rangle
\ \le\ \frac{8}{3\pi}\,w_j\quad}
\qquad (w_j\ge0).
$$

Für $w_j>0$ ist der Eintrag strikt positiv. Für die in A.2 verwendete Wirkung von $i=-J_0$ ist er strikt negativ. Bei $w_j=0$ verschwindet er. Die beiden rationalen Zahlen $4/5$ und $4/3$ aus dem Quellcode sind die exakten Extrema der benachbarten **rohen Schichteinträge**. Die optimalen Schranken für eine einzelne feste Gewichtsfolge können enger sein.

Die Verbindung zur Algebra liefert einen zweiten Satz. Auf derselben orientierten Ω-Ebene zerfällt jedes reelle quadratische Polynom mit bezeugter Invertierbarkeit des Leitkoeffizienten in zwei komplexe Linearfaktoren mit Vorfaktor. Die Konstruktion braucht keine Vorzeichenentscheidung. Schon bei $X^2+c$ hätte eine allgemeine dreifache Klassifikation der Diskriminante genau die logische Stärke von LPO.

| Aussage | Stand dieser Arbeit |
|---|---|
| Wortoperationen, positive Nachbareinträge, endliche Wold-Koeffizienten, Verschwindung bei gleicher Höhe | Nativ bewiesen. Die Wold-Aussagen verwenden eine angegebene Isometrie mit Adjungiertem und bei Kantenbezug dessen Koordinatengesetz. |
| Beschränkter Polarfaktor auf dem ganzen Kantenraum, Normierung, Kantenformel | Analytisch hergeleitet in den Abschnitten 3–5. Der native Vorzeichensatz für den Grenzwert hat explizite Konvergenzhypothesen. |
| Quadratische Faktorisierung, Wurzelkriterien und logische Äquivalenzen | Nativ bewiesen. Die Abschnitte 6–7 erläutern die Sätze. |
| Beliebiger Grad auf gegebenen Cauchy-Namen | Konstruktive mathematische Herleitung in §8. Native Polynomdivision und Auswahllemma, ausführbare rationale Näherungen. Die vollständige Lean-Formalisierung des Existenzsatzes steht aus. |

## 2. Die drei Vorzeichenfragen

Für die Achse $0$ setzt `omegaDescend` gemäß der [primitiven Definition](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L823-L846) die Operation am Kopf zuletzt um. Es gilt

$$
d(v,c::w)=\operatorname{step}(d(v,w),c),\qquad
\operatorname{parent}(d(v,c::w))=d(v,w),\qquad
\operatorname{incoming}(d(v,c::w))=c .
$$

Die [Höhenformel](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L1192-L1226) lautet $h(d(v,w))=h(v)+|w|$. Der absolute Ursprung ist entbehrlich. Für die Kante $e=(v,c)$ sind $h(e)=h(v)$, $f_j(e)=(\operatorname{step}(v,c),j)$ und $b(e)=(\operatorname{parent}(v),\operatorname{incoming}(v))$. Die Gleichungen $b(f_j(e))=e$ und $f_{e.2}(b(e))=e$ gelten nativ.

1. **Richtung der Inzidenz.** Die Operationen und ihre Reihenfolge geben einen Vorgänger, Nachfolger und einen Höhenzuwachs. Bei geordnetem Einfügen zweier Kinder kann die gleiche endgültige DtN-Antwort zu entgegengesetzten Vorzeichen der historischen Paarung gehören. Der [bestehende Satz](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0174/GenesisDtNOrientation.lean#L340-L354) enthält die gleiche Endantwort, verschiedene Zwischenantworten und die beiden Werte $+1,-1$.
2. **Orientierung eines Operators.** Sind Nachfolger, Gewichte und $K=S-S^*$ festgelegt, bestimmt $K=J_0H$, $H\ge0$, bei dichtem Bild von $H$ die Orientierung eindeutig. Die umgekehrte Differenz hat den Polarfaktor $-J_0$. Schon $D e=(-1)^{h(e)}e$ liefert $DSD=-S$. Auch die Quadrate der Gewichte legen ihre Vorzeichen nicht fest. Die Nichtnegativität der Gewichte und die in A.2 zusätzlich vorgeschriebene Präfixmasse müssen als solche ausgewiesen bleiben.
3. **Vorzeichen eines freien Koeffizientenausdrucks.** Für jedes reelle $d$ hat $X^2-d/4$ Diskriminante $d$. Die gleiche Ω-Ebene trägt etwa $X^2-1,X^2,X^2+1$ mit Diskriminanten $4,0,-4$. Die Wörter können bei einer konkreten Koeffizientenkonstruktion zusätzliche Vorzeichenbeweise liefern. Eine allgemeine Diskriminantenentscheidung folgt aus ihrer Reihenfolge allein nicht.

Der lokal normierte Kommutator, die Vorwärtsorientierung und der globale Polarfaktor haben verschiedene Definitionen. [`p3mForwardSpectralJ`](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0013/SpectralOrientation.lean#L19-L38) ist das Negative von `r252J`. [`p3bd_global_J_square`](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0054/GlobalProjectorMap.lean#L108-L116) liefert $J^2=-P_{\rm pair}$. Es wäre ein zusätzlicher Satz nötig, um diesen Operator mit $J_0$ oder seine Projektion mit der Identität zu identifizieren.

## 3. Claudes Formel ohne Spektralsatz

[Claudes Fund](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212788862) trifft die skalaren Koeffizienten. [Dots unabhängige Rechnung](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8213059043) verwendet eine Sinustransformation. Hier folgt eine Herleitung aus reellen Reihen und endlichen Summen.

### 3.1 Schichten

Sei $S$ eine Isometrie auf einem reellen Hilbertraum mit $(S^*)^N x\to0$ für alle $x$. Für den konkreten Ω-Shift folgt die Isometrie aus den disjunkten Kindfamilien und $\sum_j w_j^2=1$. Zwei nichtverschwindende Gewichte $w_a,w_b$ an verschiedenen Stellen genügen für $\rho=\sup_j |w_j|\le\sqrt{1-\min(w_a^2,w_b^2)}<1$. Aus $S^* f_j(e)=w_j e$ folgt auf jeder Einheitskante $\|(S^*)^Ne\|\le\rho^N$. Endliche Linearkombinationen sind dicht und die Potenzen kontraktiv. Für die spezielle Präfixregel von A.2 ergeben sich $w_0^2=w_1^2=1/8$ und $w_j^2=(j/(j+1))^2-((j-1)/j)^2$ für $j\ge2$. Diese Wahl lässt die primitiven Leitwerte bei eins.

Setze $T=S^*$, $W=\ker T$, $P=I-ST$. Aus $TS=I$ folgen $P=P^*=P^2$, $TP=0$ und $P|_W=I$. Verschiedene $S^nW$ sind orthogonal. Für $N\ge0$ gilt exakt

$$
P_{<N}=\sum_{n<N}S^nPT^n=I-S^NT^N,\qquad
\sum_{n<N}\|PT^n x\|^2=\|x\|^2-\|T^Nx\|^2.
$$

Damit ist $x\mapsto(PT^nx)_{n\ge0}$ eine surjektive Isometrie auf $\ell^2(\mathbb N_0;W)$ mit Inverser $\xi\mapsto\sum_n S^n\xi_n$. Surjektivität folgt zuerst für endliche Folgen und dann durch Abschluss. Die Abbildung überführt $S$ in den einseitigen Shift $U$. Eine Basiswahl in $W$ entfällt.

Die Reinheit ist wesentlich. Auf der biunendlichen Achse mit fortgesetztem Label $0$ und $w_0=1$, sonst null, bleibt die Norm der Rückwärtsiterierten einer Achsenkante eins. Die Schichten über $W$ erfassen den unitären Anteil dieses Shifts nicht.

### 3.2 Ein rationaler Kern und sein Quadrat

Definiere $h(t)=1/t$ für ungerade ganze $t$ und $h(t)=0$ für gerade $t$, insbesondere für $0$. Der [native Eintrag](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0175/GenesisPolarKernel.lean#L18-L29) ist

$$
r(m,n)=h(m-n)+(-1)^n h(m+n+2),\qquad m,n\ge0.
$$

Setze $C=2\sum_{k\ge0}(2k+1)^{-2}$. Die ersten $N\ge1$ Summanden einschließlich Faktor zwei lassen höchstens $1/(2N)$ übrig, denn $(2k+1)^2\ge4k(k+1)$ für $k\ge1$. Insbesondere ist $C\ge2$ positiv mit explizitem Abstand zu null. Diese Schätzung erlaubt einen Cauchy-Namen für $C$ ohne Kenntnis von $\pi$.

Auf $\ell^2(\mathbb Z)$ betrachte zunächst die Spalten $L e_n=h(\,\cdot-n)$. Die Skalarprodukte sind absolut konvergent nach Cauchy-Schwarz. Zwei Spalten mit ungeradem Abstand haben disjunkte Träger. Bei geradem Abstand $d\ne0$ liefert die endliche Identität

$$
\sum_{\substack{|t|\le M\\t\ {\rm ungerade}}}\frac{1}{t(t-d)}
=\frac1d\sum_{\substack{|t|\le M\\t\ {\rm ungerade}}}
\left(\frac1{t-d}-\frac1t\right)
$$

nach Verschieben nur Randterme. Für $M>|d|$ beträgt der Betrag höchstens $2/(M-|d|)$. Im Grenzwert ist das Skalarprodukt null. Hier werden keine zwei divergenten Reihen getrennt summiert. Eine Spalte hat Normquadrat $C$. Also erweitert sich $L$ von endlichen Folgen mit $\|Lx\|^2=C\|x\|^2$. Wegen der Ungeradheit von $h$ gilt $L^*=-L$ und daher $L^2=-CI$.

Die isometrische Einbettung $F e_n=(e_n+(-1)^n e_{-n-2})/\sqrt2$ kodiert den Rand der Halbgeraden. Die Koordinate $-1$ von $LF e_n$ ist null. Bei $m\ge0$ erhält man $r(m,n)/\sqrt2$, bei $-m-2$ denselben Wert mal $(-1)^m$. Somit ist das Bild von $F$ invariant und $LF=FR$ für die Matrix $R=(r(m,n))$. Es folgen

$$
R^*=-R,\quad R^*R=CI,\quad R^2=-CI,\quad J=C^{-1/2}R.
$$

Für $M>n+1$ genügt die explizite Spaltenschranke $\sum_{m\ge M}r(m,n)^2\le4/(M-n-1)$. Sie folgt aus $|r(m,n)|\le2/(m-n)$ und Teleskopieren. Die Rechnung gilt durch bilineare Expansion endlicher Folgen auch für $W$-wertige Koordinaten.

### 3.3 Warum gerade dieser Polarfaktor?

Das Quadrat allein unterscheidet $J$ und $-J$ nicht. Für $K_U=U-U^*$ definiere $A=-RK_U$. Mit $r(m,-1)=0$ gilt $A_{mn}=r(m,n-1)-r(m,n+1)$. Die Einträge verschiedener Parität verschwinden. Für gleiche Parität gilt

$$
A_{mn}=\frac{2}{1-(m-n)^2}+(-1)^n\frac{2}{1-(m+n+2)^2}.
$$

Die Formel gilt auch für $n=0$, da die zwei Bildterme bei $-1$ einander aufheben. $A$ ist symmetrisch, also $RK_U=K_UR$. Außerhalb der Diagonale gilt $A_{mn}\le0$, denn bei gleicher Parität ist $m+n+2>|m-n|\ge2$. Aus $r(m,0)\ge0$ und $r(m,n)\le0$ für $n\ge m$ folgt für $m<N$

$$
s_m=\sum_{n<N}A_{mn}=r(m,0)-r(m,N-1)-r(m,N)\ge0.
$$

Für Vektoren mit Träger in $[0,N)$ ist daher

$$
\langle x,Ax\rangle=\sum_{m<N}s_m\|x_m\|^2+
\sum_{m<n<N}(-A_{mn})\|x_m-x_n\|^2\ge0.
$$

Beschränktheit und Dichte übertragen dies auf den ganzen Raum. Nun ist $H=-JK_U\ge0$, $JH=K_U$ und $H^2=-K_U^2=K_U^*K_U$. Für $Kx=0$ ergibt Anwenden von $T$ die Gleichung $x=T^2x$, also $x=0$ durch Reinheit. Damit hat das selbstadjungierte $H$ dichtes Bild. Der Polarfaktor ist eindeutig bestimmt.

Zurück auf Ω ergibt sich

$$
\boxed{J_0=C^{-1/2}\operatorname*{s-lim}_{M,N\to\infty}
\sum_{m<M,\,n<N} r(m,n)S^m P T^n}.
$$

Die normierten Schnitte sind $P_{<M}J_0P_{<N}$. Ihr Fehler an $x$ ist höchstens $\|(I-P_{<M})J_0x\|+\|(I-P_{<N})x\|$. Bei nichttrivialem $W$ bleibt der Operatornormfehler mindestens eins, wie ein Einheitsvektor in $S^NW$ zeigt. Die Schnitte haben bei unendlichem $W$ im Allgemeinen unendlichen Rang. Eine beliebige Umordnung der Doppelsumme ist hier nicht gerechtfertigt.

## 4. Normierung aus den dyadischen Halbierungen von D.2

In Dots separatem Belegzweig definiert [AngleRadianSymmetry](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianSymmetry.lean#L95-L131) die Zahl $\pi_{\rm D2}$ über den oberen Halbkreis. Die in [AngleRadian](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadian.lean#L73-L83) tatsächlich skalierte Größe ist die **Ordinate**. Der [Grenzwert](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadian.lean#L222-L242) ist ein verfolgter Cauchy-Turm. Die folgenden Schritte verbinden die Reihenformel analytisch mit dieser Definition. Die D.2-Module sind keine Imports des neuen Beweispakets.

Für $N=2^k$ sei $z_N$ die durch $k$ obere Halbierungen von $-1$ erhaltene Einheit, $z_N^N=-1$, $z_{2N}^2=z_N$. Sie hat Ordnung $2N$, denn diese teilt $2N$ und teilt $N$ nicht. Die Zwischenpotenzen von $1$ bis $-1$ liegen auf dem oberen Halbkreis in dieser Reihenfolge. Das folgt auch induktiv aus der Halbierung der Bogenintervalle durch Multiplikation mit $z_{2N}$. Mit $p_N=N|1-z_N|$ gilt exakt

$$
p_N=2N\,\operatorname{Im}z_{2N},
$$

denn $|1-z^2|=|z^{-1}-z|=2\operatorname{Im}z$ auf dem oberen Einheitsbogen. Sehnensumme und skalierte Ordinate sind somit um genau eine Halbierung versetzt. Es gilt $2\le p_N\le4$ durch Dreiecksungleichung und die Summe der horizontalen und vertikalen Variationen auf dem oberen Halbkreis. Insbesondere konvergiert $p_N$ gegen $\pi_{\rm D2}$.

Die ungeraden Potenzen $\zeta_j=z_N^{2j+1}$ für $0\le j<N$ erfüllen $(1-\zeta_j)\sum_{a<N}\zeta_j^a=2$. Beim Summieren der Betragsquadrate über $j$ verschwinden die gemischten Terme durch endliche geometrische Summen. Es bleiben $N^2$ Diagonalbeiträge. Für gerades $N$ liefert Paaren konjugierter Potenzen

$$
\sum_{j<N}\frac1{|1-\zeta_j|^2}=\frac{N^2}{4},
\qquad
\frac{p_N^2}{4}=2\sum_{\substack{1\le d<N\\d\ {\rm ungerade}}}
\frac{|1-z_N|^2}{|1-z_N^d|^2}.
$$

Für festes $d$ konvergiert der Quotient der Längen gegen $1/d$, weil $1+z_N+\cdots+z_N^{d-1}\to d$. Eine einheitliche Majorante folgt mit $2^a\le d<2^{a+1}$ aus der Monotonie der Sehne auf dem oberen Halbkreis,

$$
\frac{|1-z_N^d|}{|1-z_N|}
\ \ge\ 2^a\frac{p_{N/2^a}}{p_N}
\ \ge\ 2^{a-1}\ \ge\ d/4 .
$$

Nach Weglassen der Terme mit $d>D$ ist der Rest auf der rechten Seite höchstens $32/D$. Das rechtfertigt den Grenzübergang allein durch endliche Abschnitte und eine explizite Restabschätzung. Folglich

$$
\boxed{C=\pi_{\rm D2}^2/4,\qquad C^{-1/2}=2/\pi_{\rm D2}.}
$$

Damit ist die Normalisierung auf zwei Weisen zugänglich. Die rationale Reihe genügt zum Aufbau von $J_0$. Die dyadischen Halbierungen identifizieren ihren Zahlenwert mit dem Bogenmaß. Die Übersetzung der endlichen Einheitswurzelrechnung und der Restabschätzung in die nativen D.2-Typen bleibt offen. Der Beweis setzt keine vorgängige Identifikation einer Lean-Konstante mit `Real.pi` aus Mathlib voraus.

## 5. Ein Test direkt an den Ω-Kanten

Für $e_n=b^n(e)$ und $\alpha_n=\prod_{k<n}w_{(e_k).2}$ gilt $T^ne=\alpha_ne_n$. Setze $a_n=\alpha_n^2$ und $g_n=\|PT^ne\|^2$. Wegen $P=I-ST$ gilt $g_n=a_n-a_{n+1}\ge0$ und $\sum_n g_n=1$. Der Defektoperator erhält die Höhe, weil $T$ sie um eins senkt und $S$ sie um eins hebt. Schon auf Einheitskanten ist

$$
\langle f,Pe\rangle=\mathbf1_{f=e}-
w_{f.2}w_{e.2}\mathbf1_{b(f)=b(e)}.
$$

Für $f=f_j(e)$ kann $\langle T^mf,PT^ne\rangle$ nur bei $m=n+1$ ungleich null sein. Dann ist $T^{n+1}f_j(e)=w_jT^ne$. Der gesamte Eintrag reduziert sich auf

$$
\boxed{\langle f_j(e),J_0e\rangle=
\frac2{\pi_{\rm D2}}w_j\sum_{n\ge0}
\left(1+\frac{(-1)^n}{2n+3}\right)(a_n-a_{n+1}).}
$$

Die Klammer ist gerade $r(n+1,n)$ und liegt zwischen $4/5$ und $4/3$. Die Summe ist ein gewichtetes Mittel. Dadurch folgt die Schranke in §1. Der Schnitt mit $M>N$ und $n<N$ erfasst die Masse $1-a_N$ exakt. Der Fehler im normierten Eintrag beträgt höchstens $8|w_j|a_N/(3\pi_{\rm D2})$, also höchstens $8|w_j|\rho^{2N}/(3\pi_{\rm D2})$. Der quadratische Schnitt $M=N$ enthält bei $N\ge1$ die Terme bis $n=N-2$. Dieser Unterschied am Rand ist für numerische Vergleiche wichtig.

**Verlängerung auf ganze Wörter.** Ist $f$ ein Nachfolger in Abstand $d\ge1$ und $\beta$ das Produkt aller $d$ durchlaufenen Gewichte, bleiben ausschließlich $m=n+d$. An die Stelle von $w_jr(n+1,n)$ tritt $\beta r(n+d,n)$. Für gerades $d$ ist der Eintrag null. Für ungerades $d$ gilt

$$
r(n+d,n)=\frac1d+\frac{(-1)^n}{2n+d+2}>0 .
$$

Damit liefert ein Wort mit positivem Gewichtsprodukt an jedem ungeraden Abstand dasselbe Vorzeichen. Bei geradem Abstand verschwindet die direkte Paarung. Dies ist eine analytische Folgerung. Die native Version im Paket beweist den Einzelschritt und die gleiche Höhe.

**Gegenprobe zur Identifikation der Matrizen.** Für alle $f,e$ mit $h(f)=h(e)$ ist nur $m=n$ möglich. Dann ist $r(n,n)=0$. Jede endliche Wold-Kompression und der starke Grenzwert haben dort Eintrag null. Dagegen hat `ffHistoryRawColumn` für die Geschwister $(v,1),(v,0)$ bei Aufnahme in die endliche Spaltenliste den Eintrag $4/3$. Auch nach Multiplikation mit $2/\pi$ bleibt er ungleich null. **Die alte Spaltenrealisierung auf Geschwistern ist deshalb ein anderer Operator.** Der alte Bericht zum [Vergleichskandidaten](https://github.com/antaris82/CNNA-Research/blob/2dc44a82c4f9e066b179384fe06dc6b4576f478a/candidates/staging/chatgpt/c1-finite-list/REPORT.md) sollte diesen Bestand mit seiner genauen Reichweite ausweisen.

Im neuen Modul `Wold` sind `Shift.isom` und `Shift.adj` die einzigen Felder außer den beiden Abbildungen. Die Definition `Shift.Weighted` verlangt die Kantenkoordinate des Vorwärtsshifts. Daraus folgen `back_unit`, `back_path`, `W_kernel`, `W_projection`, `orthogonal_layers`, `finite_resolution` und `energy_resolution`. `layer_unit` und `cut_child` führen die abstrakte Paarung auf die wirklichen `r163EdgeUnit` zurück. `cut_same_height` beweist die Gegenprobe auf allen Schnitten. `cut_limit_sign` nimmt zusätzlich die Schranke $w_j^2\le1$ für alle $j$, die positive Normierung, $w_j>0$, $a_n\to0$ und die Existenz des angegebenen skalaren Grenzwerts an. Die Implementierung definiert hier keinen globalen Grenzoperator durch Axiom.

Die Energiepaarung macht aus jedem Testvektor ein lineares Funktional auf dem angegebenen Raum. Eine duale Strom-Response mit der Potential-Response gleichzusetzen oder eine neue GF-Rückwirkung anzunehmen, wäre ein zusätzlicher Schritt. Dafür wären eine konkrete Schnittabbildung, ihre Paarung und die Verträglichkeit mit $S,T$ separat nachzuweisen. Das bestehende Mehrstrompaket und die primitiven Leitwerte bleiben unberührt.

## 6. TomS’ Frage auf einer festen Ω-Ebene

[Im Astronews-Thread, Beiträge 273–275](https://www.astronews.com/community/threads/zur-entwicklung-von-artificial-intelligence.12686/post-157261) ist der Leitkoeffizient entscheidend. Für festes $n>0$ lautet die Identität $p(X)=a_n\prod_{k=1}^n(X-r_k)$. Bei $2X^2-2$ ginge ohne die $2$ schon der höchste Koeffizient verloren. Der allgemeine Fundamentalsatz betrifft auch komplexe Koeffizienten. In diesem Abschnitt sind $a,b,c$ reell.

Sei $R=$ `TreeR QStar`, $C=R^2$ mit der vorhandenen [Multiplikation](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/Rootless_Global/G637HaarRotationCoordinates.lean#L12-L23). Die neue Ringinstanz ist auf den Namensraum des Entwurfs beschränkt. Es genügen $u\in R$ mit $au=1$ oder ein konstruktiver Abstandsnachweis `ApartW a`. Dann

$$
d=b^2-4ac,\quad d_+=\frac{d+|d|}{2},\quad
w=(\sqrt{d_+},\sqrt{(-d)_+}),\quad
r_\pm=\frac u2(-b\pm w).
$$

Der [vorhandene Wurzelsatz](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/ConsolidatedR87/MetricComplexRoot.lean#L245-L265) benötigt $0\le\operatorname{Im}z$. Für $z=(d,0)$ liefert Reflexivität genau diesen Beweis. Der Realteil bleibt völlig frei. `positive_formula` identifiziert die vorhandene Wurzel mit der Formel oben. Die Definition des Positivteils wurde als algebraische Formel angeschrieben, um keine zusätzliche Schicht für das Maximum einzuführen.

Nativ gelten $w^2=(d,0)$, $a(r_++r_-)=-b$, $ar_+r_-=c$ und damit die Koeffizientenidentität und für jedes $z\in C$

$$
(az+b)z+c=a(z-r_+)(z-r_-),\quad p(r_\pm)=0.
$$

Der doppelte Fall $r_+=r_-$ ist äquivalent zu $d=0$. Eine reelle Nullstelle existiert genau für $0\le d$. Für $d\le0$ tauscht die Konjugation das Paar, für $0\le d$ lässt sie beide Werte fest. Bei $d=0$ stimmen die Aussagen überein. Für $a=0$ liegt eine lineare oder konstante Aufgabe vor. Bei invertierbarem $b$ ist die Lösung $-c/b$, bei $a=b=0$ und $c=0$ ist jeder Punkt Nullstelle, für $c\ne0$ keiner. Die quadratische Konstruktion wird in diesen Fällen nicht aufgerufen.

Setze auf der aus einem [konkreten Pfad](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_II/RESEARCH_R252_GENERAL_COMPLEX_SUPPORT/R252_PathSupport.lean#L16-L31) gewonnenen Ebene $F_D(x,y)=xU+yV$ und $\rho_D(x,y)=xI+yJ_D$. `action` zeigt $\rho_D(z)F_D(v)=F_D(zv)$, `faithful` zeigt die Treue, `root_operator` das Quadrat und `path_factor` die Faktorisierung auf dieser Ebene für $q<r$, Kind und Pfad. Die Operation $J_D\mapsto-J_D$ ersetzt $\rho_D(z)$ durch $\rho_D(\bar z)$. Bei negativem $d$ ändert sich die Zuordnung der beiden Faktoren, das reelle Polynom bleibt gleich.

Das Minus in $J_D^2=-I$ kann man auch direkt aus dem geordneten Projektorpaar lesen. In einer orthonormalen Basis der Ebene mit $P=\mathrm{diag}(1,0)$ und $Q$ der Projektion auf $(c,s)$ gilt $[P,Q]=cs\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. Das Quadrat ist $-c^2s^2 I$ und die Vertauschung der Reihenfolge negiert den Kommutator. Bei $cs=0$ ist er null und die Normierung auf diesem Block unzulässig. Auf einem aktiven Block mit bezeugter Normierbarkeit entsteht die Wirkung der reellen Clifford-Algebra mit einem Generator vom Quadrat $-1$. Mehrere solche Ebenen allein erzwingen keine Antikommutation verschiedener globaler Generatoren.

## 7. Welche Entscheidungen würden zusätzlich benötigt?

Das Modul `SignLogic.lean` macht die Quantoren explizit. Für die ersten vier Zeilen genügt die Familie $p_c(X)=X^2+c$. Alle Aussagen sind logische Äquivalenzen über `TreeR QStar`. Sie sind keine Behauptung, Lean könne eines der Prinzipien als unbedingten Satz herleiten.

| Universelle Aufgabe | Genau äquivalent zu | Nativer Satz |
|---|---|---|
| $\Delta\ge0\lor\Delta\le0$ liefern | Zwei unvereinbare Boolesche Tests, von denen mindestens einer stets falsch ist, mit Angabe einer solchen Seite (LLPO-Form) | `weak_sign_iff_disjoint` |
| $r_+=r_-\lor r_+\ne r_-$ liefern | WLPO | `multiplicity_iff_wlpo` |
| Reelle Nullstelle vorhanden oder keine vorhanden | WLPO | `real_root_decision_iff_wlpo` |
| $\Delta=0\lor\Delta<0\lor0<\Delta$ liefern | LPO | `strict_sign_iff_lpo` |
| Zu beliebigen reellen $r,s,z$ aus $(z-r)(z-s)=0$ die Disjunktion $z=r\lor z=s$ gewinnen | Dieselbe LLPO-Form | `factor_membership_iff_disjoint` |
| Für alle reellen $a,b,c$ allein aus $a\ne0$ eine komplexe Nullstelle von $aX^2+bX+c$ nachweisen | Markovs Prinzip für Boolesche Pfadtests | `quadratic_ne_iff_markov` |

**Warum diese Unterschiede auftreten.** Sobald die Produktidentität bewiesen ist, liegt die Faktorisierung vor. Eine zusätzliche Klassifizierung der beiden Faktoren kann mehr Information verlangen als ihre Konstruktion.

- Für zwei Tests $p,q$ bedeutet die LLPO-Form, dass bei ausgeschlossenen gleichzeitigen Treffern an beliebigen Stellen entweder $p$ oder $q$ durchweg falsch ist. Sie ist zur Fassung mit höchstens einer Eins äquivalent. Dazu verschachtelt man die Tests auf geraden und ungeraden Plätzen und lässt nur den ersten Treffer stehen. Ein Treffer der anderen Seite ist durch die Voraussetzung ausgeschlossen. Umgekehrt trennt man die geraden und ungeraden Stellen. Das Umschreiben in die Konvention der einzelnen Folge ist hier mathematisch erläutert. Lean benutzt direkt `DisjointTests`.
- Für $w=x+iy$ mit $w^2=d$ gilt $xy=0$. Das disjunktive Nullproduktgesetz würde $x=0\lor y=0$ liefern und damit eine schwache Vorzeichenaussage. Zur Gegenrichtung kodieren die vorhandenen `markovReal`-Zahlen die beiden Tests als $x,y$. Das schwache Vorzeichen von $x^2-y^2$ genügt, um eine ausbleibende Treffermenge auszuweisen. Die Beweise in beiden Richtungen setzen keine allgemeine Entscheidung über Reellengleichheit ein.
- WLPO entscheidet, ob ein Boolescher Test überall falsch ist oder ob dies nicht zutrifft. Die zweite Seite liefert noch keinen Treffer. Die [Gap-Tests](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Foundation/Completions/TreeAnalysis/ApartnessStrength.lean#L130-L179) und die Rückkodierung mit `markovReal` geben die Äquivalenz mit $x=0\lor x\ne0$. Der Doppelwurzeltest verwendet $d=0$. Für die reelle Existenz verwende man vorwärts $d=-x^2$ und rückwärts die Gleichheit $\operatorname{Im}w=0$.
- LPO liefert einen konkreten Treffer oder durchgehendes Ausbleiben. Das entspricht [Null oder positivem Abstand von null](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Foundation/Completions/TreeAnalysis/ApartnessStrength.lean#L345-L370). Da alle reellen Diskriminanten vorkommen, ist dies genau die strenge Vorzeichenklassifikation.
- Markovs Prinzip überführt doppelt negierte Existenz eines Treffers in Existenz. Wer aus $a\ne0$ allein für $aX^2-1$ ein komplexes $z$ mit $az^2=1$ erhält, gewinnt $a\,\operatorname{Re}(z^2)=1$. Die reelle Inverseneigenschaft ist im Bestand äquivalent zu Markovs Prinzip. Umgekehrt reicht diese Inverse für die Konstruktion in §6.

Insbesondere bleibt die Aussage „Bei gegebenem $\Delta<0$ gibt es keine reelle Nullstelle“ konstruktiv zulässig. Über den klassischen reellen Zahlen entspricht dies beim echten quadratischen Polynom der Irreduzibilität. Der allgemeine Test auf Irreduzibilität ist eine gesonderte Aufgabe.

## 8. Beliebiger Grad auf Cauchy-Namen

**Genauer Zieltyp.** Gegeben seien ein fester positiver Grad $n$, ein endliches Tupel benannter komplexer Koeffizienten mit abfragbarer rationaler Fehlergrenze und eine ebenso benannte Inverse des Leitkoeffizienten. Normierung ergibt ein monisches Polynom $p$. Gesucht ist eine Liste von $n$ komplexen Cauchy-Namen mit exakter Produktidentität. Der folgende Beweis nutzt nur endliche Entscheidungen über rationale Daten und explizite Folgen. Die ausgegebene Reihenfolge darf vom Namen abhängen. Das Verfahren ist auf Nachvollziehbarkeit der Konstruktion ausgelegt. Die Schranken für die Laufzeit sind sehr groß.

### 8.1 Rationale Annäherung an einen Nullwert

Sei $p(X)=\sum_{k=0}^n a_kX^k$ zunächst monisch über den gaußschen Rationalen. $|z|$ bezeichnet den euklidischen Betrag und $|z|_1=|\operatorname{Re}z|+|\operatorname{Im}z|$ eine rationale obere Schranke. Wähle rationales $\varepsilon>0$ und setze

$$
B=2+2\sum_{k<n}|a_k|_1,\qquad
U=\sum_{k\le n}|a_k|_1(B+2)^k,\qquad
L=\sum_{k=1}^n k|a_k|_1(B+2)^{k-1}.
$$

Auf dem Kreisgebiet $|z|\le B+2$ begrenzen $U$ und $L$ Betrag und Lipschitzkonstante von $p$. Dies folgt aus der endlichen Zerlegung von $x^k-y^k$. Für $|z|\ge B$ dominiert der Leitterm so stark, dass $|p(z)|\ge |z|^{n-1}(|z|-\sum_{k<n}|a_k|_1)>|p(0)|$. Jeder von null ausgehende Abstieg bleibt deshalb in $|z|<B$.

Nehme einen rationalen Punkt $z$ mit $P=p(z)$ und $|P|\ge\varepsilon$. Setze

$$
t=\min(1,\varepsilon/(4n^2 L)),\qquad
G=\varepsilon t^n/(8n),\qquad
\eta=\min(1/2,G/(4UL)).
$$

Wähle die kleinste Zweierpotenz $N>2n$. Die $N$-ten Einheitswurzeln $\xi_j$ lassen sich durch wiederholtes Halbieren ab $i$ und Multiplizieren darstellen. Kein allgemeiner Polynomwurzelsatz wird hier verwendet. Für

$$
w_j=p(z+t\xi_j)-P=\sum_{k=1}^n b_k t^k\xi_j^k,\quad b_n=1,\quad
d_j=\operatorname{Re}(\overline{P}w_j),\qquad A^2=\sum_{k=1}^n |b_k|^2t^{2k}
$$

verschwinden beim Mitteln alle nichtkonstanten Frequenzen bis $2n$. Insbesondere haben $w_j,w_j^2$ Mittelwert null und $|w_j|^2$ Mittelwert $A^2$. Für die $d_j$ folgt

$$
\operatorname{avg}d=0,\qquad
\operatorname{avg}d^2=|P|^2A^2/2,\qquad
t^n\le A\le Lt,\qquad |w_j|^2\le n A^2 .
$$

Die letzte Ungleichung ist die endliche Cauchy-Schwarz-Ungleichung. Die endlichen Frequenzsummen lassen sich bei Zweierpotenzen paarweise auslöschen, indem man zuerst den größten Zweierfaktor des jeweiligen Exponenten abtrennt.

Setze $D=|P|A/(4n)$, $M=n|P|A$. Dann $d_j\le M$. Gälte $-D\le d_j$ für alle $j$, ergäbe $(d_j+D)(M-d_j)\ge0$ nach Summation $\operatorname{avg}d^2\le DM=|P|^2A^2/4$, ein Widerspruch. Der Kern dieser Abschätzung und die endliche Auswahl aus einem Booleschen Test sind in `CNNA.WordPolar.certified_step` aus der Datei `Descent.lean` bewiesen.

Wie erhält man den Punkt ohne Vergleich irrationaler Zahlen? Erzeuge zu jedem $t\xi_j$ einen rationalen Vektor $v_j$ mit Fehler kleiner $\eta$. Bei $d_j\le-D$ wäre

$$
|P+w_j|^2-|P|^2\le -2D+nA^2
\le-\varepsilon A/(4n)\le-2G .
$$

Die rationale Störung ändert das Betragsquadrat um höchstens $2UL\eta\le G/2$. Der Test $|p(z+v_j)|^2\le |P|^2-G$ ist rational entscheidbar. Jeder Fehlschlag impliziert $-D\le d_j$. Alle Tests können also zusammen nicht fehlschlagen. Eine endliche Suche findet einen Erfolg.

Die Implementierung halbiert mit rational eingeschlossenen Quadratwurzeln und nimmt die unteren Endpunkte für Real- und Imaginärteil der erzeugenden Einheit im ersten Quadranten. Ihr Näherungsbetrag ist höchstens eins. Der Fehler der $j$-ten Potenz ist höchstens $j$ mal der Summe beider Intervallbreiten. Bei wachsender Präzision schrumpfen diese Breiten durch endlich viele stetige Halbierungen gegen null. Eine rationale Intervallsuche endet daher. Die Anzahl der Schritte bis $|p(z)|<\varepsilon$ ist höchstens $\lfloor |p(0)|^2/G\rfloor+1$.

### 8.2 Von einem kleinen Wert zu einer ganzen Faktorenliste

Zu jedem rationalen $\delta>0$ konstruiere ein monisches Produkt $q$ desselben Grades mit rational-komplexen Wurzeln und Koeffizientenfehler jeweils kleiner $\delta$. Für Grad eins ist dies exakt möglich. Sonst finde $r$ mit $|p(r)|<\delta/2$, dann benutze

$$
p(X)=(X-r)b(X)+p(r).
$$

$b$ ist monisch vom Grad $n-1$. Approximiere $b$ induktiv durch ein Produkt mit Koeffizientenfehler kleiner $\delta/(2(1+|r|_1))$. Die Multiplikation mit $X-r$ verstärkt den maximalen Koeffizientenfehler höchstens um $1+|r|_1$. Mit dem Rest folgt die behauptete Schranke. Die formale Listenidentität `divide_step` in `Deflation.lean` gilt über jedem kommutativen Ring. Der Leitkoeffizient wird separat gespeichert. Die Sätze `one_to_all` und `all_to_one` zeigen bei festem Leitkoeffizienten die Äquivalenz zwischen der Existenz einer Nullstelle für jede nichtleere Koeffizientenliste und einer vollständigen Faktorenliste gleicher Länge für jede Liste. Dabei ist die Identität als Gleichheit aller Auswertungen formuliert. Die Liste der übrigen Koeffizienten beginnt mit dem konstanten Glied.

### 8.3 Eine Nullstelle durch alle Stufen verfolgen

Sei $p$ nun ein monisches Polynom mit vorliegenden Namen. Eine einzige Abfrage jedes unteren Koeffizienten mit Fehler höchstens $1/2$ ergibt $\tilde a_i$. Setze $B_0=3+\max_{i<n}|\tilde a_i|_1$. Wähle

$$
e_k=2^{-k-2},\qquad \delta_k=\frac{e_k^n}{4nB_0^{n-1}} .
$$

Approximiere die unteren Koeffizienten zunächst rational mit Fehler höchstens $\delta_k/2$, dann gemäß §8.2 durch ein Produkt $q_k=\prod_{j=1}^n(X-s_{k,j})$ mit weiterem Fehler kleiner $\delta_k/2$. Der gewöhnliche Wurzelradius $1+\max_{i<n}|(q_k)_i|$ ist höchstens $B_0$. Dies folgt aus der geometrischen Summe der niedrigeren Potenzen außerhalb dieses Radius. Bei einer Nullstelle $s$ von $q_k$ gilt somit

$$
|q_{k+1}(s)|\le nB_0^{n-1}(\delta_k+\delta_{k+1})<e_k^n .
$$

Mindestens ein Faktor hat Betrag kleiner $e_k$. Da die $s_{k,j}$ gaußsche Rationale sind, wähle den ersten Treffer durch Vergleich der **quadrierten** Abstände. Beginne mit $s_{0,1}$ und verfolge auf diese Weise genau eine Nullstelle. Der Restweg ab Stufe $k$ ist höchstens $\sum_{\ell\ge k} e_\ell=2^{-k-1}$. Das gibt einen expliziten Cauchy-Namen. Da außerdem $|p(s_k)|\le nB_0^{n-1}\delta_k\to0$, ist sein Grenzwert eine exakte Nullstelle von $p$.

Die synthetische Division durch diesen exakten Faktor benutzt endlich viele Additionen und Multiplikationen auf Namen. Sie liefert wieder benannte Koeffizienten. Wiederhole die Konstruktion endlich oft. Weder ein globales Matching der Zwischenlisten noch ein Mindestabstand verschiedener Wurzeln wird verlangt. Mehrfachwurzeln sind damit eingeschlossen. Die neue Liste muss bei verschiedenen Eingabenamen desselben Polynoms nicht dieselbe Reihenfolge haben.

**Logische Grenze.** Eine auf allen komplexen Zahlen stetige, einwertige Wahl einer Quadratwurzel wäre bereits am Einheitskreis unmöglich. Die Einschränkung auf den Kreis hätte als Quadrat die Identität und damit müsste das Doppelte ihres ganzzahligen Umlaufgrades eins sein. Der hier beschriebene Algorithmus ist eine Konstruktion auf Namen. Für eine Existenzaussage über endliche Listen von Quotienten kann man Repräsentanten durch endliche Quotienteninduktion in eine Proposition einführen. In Lean sind die Realisierung dieser Folge, ihr Modul und der Übergang zu `TreeR` noch zu schließen.

Die Unterscheidung ist in der konstruktiven Literatur zentral. F. Richman behandelt in [Pacific Journal of Mathematics 196 (2000), §5](https://msp.org/pjm/2000/196-1/pjm-v196-n1-p10-p.pdf) die Vervollständigung von Wurzelmultimengen. R. S. Lubarsky und F. Richman besprechen in [Zero Sets of Univariate Polynomials](https://arxiv.org/abs/1510.00732) die Probleme einer punktweisen Wahl ohne abzählbare Auswahl. Die hier verwendeten Cauchy-Namen enthalten eine konkrete Abfragemöglichkeit. Das Argument beansprucht weder einen Satz für beliebige Darstellungen reeller Zahlen noch Priorität für die Methode.

## 9. Was der Rechner geprüft hat

Die lokale Basis entsprach beim letzten GitHub-Abruf am 30.12.2026 dem Hauptzweig `1f91a2127cb34fcc04724cb8ab4554310972d50e`. Der Lauf hat die 1.021 in der Importumgebung identifizierten CNNA-Quellen mit SHA-256 gebunden und aus diesen Quellen in einem leeren separaten Verzeichnis neu gebaut. Danach wurden die zehn neuen Module mit `lake build` und Warnungen als Fehler in einer isolierten Bibliothek gebaut. `leanchecker -v` hat jedes neue Modul separat erfolgreich wiedergegeben.

| Modul | Explizite Deklarationen | Davon Theoreme | Inhalt |
|---|---:|---:|---|
| Quadratic | 28 | 13 | Ring, Wurzelformel, Viète, Linearfaktoren |
| Boundaries | 18 | 18 | Reelle Nullstellen, Mehrfachheit, Konjugation |
| Sector | 15 | 11 | Wortoperationen, Treue und Pfadwirkung |
| Deflation | 10 | 5 | Horner-Listen, Division, ein Faktor zu allen Faktoren |
| Descent | 6 | 4 | Momentenschranke, rationaler Auswahlschritt unter den angegebenen Hypothesen |
| PolarRows | 14 | 10 | Schiefsymmetrie, Rand, Kommutation, Zeilensummen |
| WordSign | 14 | 10 | Höhe, Diskriminantensurjektivität, Gewichte und Grenzwertschranken |
| EdgeKernel | 14 | 8 | Explizite Kantenmatrix und endliche Rechtecke |
| Wold | 30 | 24 | Bedingte Schichtenrechnung auf der nativen Energievervollständigung |
| SignLogic | 16 | 10 | Logische Äquivalenzen |
| **Gesamt** | **165** | **113** | **10 von 10 Kernel-Replays** |

Lean 4.35.0. Alle 165 Ausgaben von `#print axioms` wurden mit der Umgebungsprüfung verglichen. Einschließlich erzeugter Hilfsdeklarationen wurden insgesamt 368 erfasst. Davon sind 160 axiomfrei, 82 verwenden nur `Quot.sound`, 8 nur `propext` und 118 beide. Der Beweisimportpfad enthält keine Mathlib. Die neuen Quellen enthalten weder `sorry` noch `admit`, `native_decide` oder zusätzliche Axiome. Ein erneuter unabhängiger Hostlauf des neuen Pakets ist damit nicht behauptet. Der Lauf betraf die tatsächliche Abhängigkeitshülle, kein Gesamtprojekt-Build.

Die Python-Gegenrechnung arbeitet mit rationalen Brüchen, Paaren und ganzzahligen Quadratwurzelgrenzen. **2.749 Fälle** sind bestanden. Die Zahl bezeichnet konkrete Parameterkombinationen. Mehrere Tests prüfen denselben mathematischen Zusammenhang. Dazu gehören 140 quadratische Fälle, 72 Polynomdivisionen, 45 zertifizierte rationale Abstiegsschritte bis Grad neun, 14 approximative Faktorenlisten, 35 Verfolgungsstufen einschließlich $X^3-\sqrt2$, 1.296 Matrixeinträge, endliche Gram- und Energiesummen, 72 gewichtete Kantenschnitte einschließlich negativer und verschwindender Gewichte sowie die Achsen-Gegenprobe. Der erste Python-Vergleich hatte bei $-K_UR$ die umgekehrte Differenz der Zeilen verwendet. Für $m=n=0$ ist der Wert $+4/3$. Die korrigierte Differenz ist $r(m+1,n)-r(m-1,n)$. Die Lean-Aussage war bereits korrekt.

## 10. Empfehlung für die Reihe

Für eine spätere Erweiterung von A.2 schlage ich den Test an einer einzelnen Kante und das Quadratwurzelbeispiel vor. Die Unterscheidung zwischen festgelegter Richtung und offenem arithmetischen Vorzeichen trägt die Erzählung. Der vollständige Reihenbeweis und die Unterscheidung starker von gleichmäßiger Approximation passen zum Vergleich in C.1. Die logischen Äquivalenzen und der konstruktive Weg für allgemeinen Grad verdienen eine getrennte mathematische Behandlung.

Offen bleiben insbesondere die native Konstruktion des gewichteten Operatorpaars auf der Vervollständigung, die Konvergenz und Beschränktheit der normierten Matrix mit Positivität von $-J_0K$, die formale Identifikation mit dem D.2-Bogenmaß sowie die vollständige Realisierung des Algorithmus aus §8 im Zahlensystem des Projekts. Keiner dieser Schritte ist Voraussetzung für die bereits geprüfte quadratische Faktorisierung auf einer konkreten Sektorebene. Die bestehende Freigabe-, Prüf- und Tag-Entscheidung zu S1 bleibt separat.
