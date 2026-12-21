# CNNA · Wie der Außenraum auf lokale Uhren zurückwirkt

**Untersuchung vom 21. Dezember 2026** · [Quellstand 2a715c2a](https://github.com/antaris82/CNNA-Research/tree/2a715c2a3495aa34b7fbce52966cab082921e9e3) · Forschungsnotiz zur Diskussion von Paper H

## Ergebnis in Kürze

Ein endlicher Ausschnitt beschreibt eine Beobachtung des Gesamtzustands. Ob er sich wie ein isoliertes System entwickelt, ist eine eigene mathematische Frage. Beim freien statischen Minimum ist der äußere Energiebeitrag außerhalb der terminalen Hülle exakt null. Bei reversiblen Sternzügen kann eine später lokal sichtbare Komponente die Grenze in beiden Richtungen passieren. Selbst der **Vorzeichenwechsel eines Rückkehrbeitrags** lässt sich bei unverändertem Beobachtungsfenster vorrechnen.

Ein fester Zähltakt hat in seiner üblichen Metrik keine Lücken, die eine Cauchy-Vervollständigung schließen könnte. Eine kontinuierliche Zeit kann jedoch als Grenzwert **vergleichbarer, beliebig feiner Takte** entstehen. Aus der vorhandenen Sternkompression folgt dafür eine konkrete Möglichkeit. Wir halten die Vierersicht fest, erweitern die Kinderansichten und lesen nach jeweils sechs Zügen. Unter dieser Vorschrift konvergiert auf dem reellen Kantenraum ein gemeinsamer Zeitfluss mit kontrollierbarem Fehler. Bei gleichzeitiger Vergrößerung beider Aritäten greift für Potenzen je eines Sterns ein bewiesener Ausschlusssatz.

**Status.** Abschnitt 1 bis 2 dokumentiert vorwiegend den Bestand. Die neuen Schlussfolgerungen in den weiteren Abschnitten sind mathematische Herleitungen im angegebenen Vergleichsraum und rechnerische Kontrollen. Sie sind keine neuen Lean-Sätze oder physikalischen Messbefunde. Das Protokoll erzeugt einen Kandidaten. Die Auswahl der vier sichtbaren Marken, des Ablaufs und der Zeitnormierung durch Ω selbst ist offen.

## 1. Was die Reduktion erhält

[PrimitiveOmegaCore](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean) definiert `OmegaNode` über eine beidseitige Achse `spine z` und endliche Seitenadressen. Jeder Knoten hat einen Vorgänger und für jede Marke aus `TreeN` einen Nachfolger. `TreeZ` ordnet die Höhe. Beliebig lange Wege sind zugelassen. Ein Knoten in „unendlicher Tiefe“ ist damit nicht definiert. Ein Rand unendlicher Pfade, eine Vervollständigung von Zuständen und die Menge der Knoten sind verschiedene Konstruktionen.

`omega_finite_anchored_stage` bettet jede endliche Liste von Knoten und Kanten bei Achsenmarke null in eine endliche Arität unter einem gemeinsamen Vorfahren ein. Der [Aritätsschnitt](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/GlobalOmega/FiniteSlices/Rootless_Global/G0kFiniteOmegaSlices.lean) behält die unbegrenzte Achse. Für ein endliches Fenster brauchen wir zusätzlich einen Ausgangsknoten und eine Tiefe. [G0m](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/GlobalOmega/FiniteSlices/Rootless_Global/G0mFiniteSliceBoundary.lean) zeigt am Innenknoten die Außenkinder. [G249](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/Interfaces/LocalGlobalBridge/Rootless_Global/G249ResponseClockVersusHeight.lean) trennt Höhe und Response-Abstand. Geschwister können gleiche Höhe und positiven Abstand haben.

Ich verwende Tiefe 3 im Sinn von **drei Kanten ab dem Ausgangsknoten**. Die vier Marken sind 0, 1, 2, 3. Es ergeben sich 85 Knoten und 84 innere Kanten. Außen bleiben die Elternkante, an 21 inneren Quellen je alle weiteren Marken und an den 64 Blättern sämtliche Nachfolger. Eine solche feste Reduktion schöpft Ω auch bei immer größerer Tiefe nicht aus.

Der Verzicht auf eine ausgezeichnete endliche Arität und eine erste Wurzel ist als Konstruktionsmotiv nachvollziehbar. Aus der Forderung, willkürliche Abschneidegrenzen zu vermeiden, folgt keine Eindeutigkeit des gewählten Trägers. Abzählbarkeit, Ordnungsstruktur, Sichtfilter und Kopplung sind jeweils zu begründen. Beispielsweise gibt es keine gleichmäßige, abzählbar additive Wahrscheinlichkeitsverteilung auf allen natürlichen Marken. Gleiche Einzelgewichte summieren sich entweder zu null oder unbegrenzt.

### Drei unterschiedliche Operationen

| Operation | Aussage und Quelle |
|---|---|
| Freies Minimieren bei festen endlichen Terminalwerten | [G0j24](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/Interfaces/LocalGlobalBridge/Rootless_Global/G0j24ExteriorEnergyVisibility.lean) beweist `omegaFiniteFreeResponse_exterior_zero` außerhalb der eingebetteten Hülle. Bei zusätzlich abweichend gebundenen Werten folgt die strikte Energielücke aus [G0j25](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/Interfaces/LocalGlobalBridge/Rootless_Global/G0j25NestedExteriorBackreaction.lean). |
| Ablesen einer endlichen Kantenliste | [G593](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/Interfaces/LocalGlobalBridge/Rootless_Global/G593HaarFiniteEdgeProjection.lean) liefert die orthogonale Projektion $P$ bei einer Liste ohne Duplikate. Diese Projektion verwende ich für die 84 Kanten. |
| Regionale Neuminimierung | $D$ bezeichnet den Haar-Sektor an einem Anker. Schon bei endlicher Arität können seine Moden unendliche Tiefe haben. [ArityCofinality](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0130/ArityCofinality.lean) liefert für jeden festen benannten Zustand und jede gewünschte Genauigkeit einen hinreichenden Anker auf der mitwachsenden Folge `p3dotOut`. |

Der Katalogeintrag P101 und [G0j1](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/Interfaces/LocalGlobalBridge/Rootless_Global/G0j1ArityInfinityGate.lean) sichern die Verträglichkeit eingebetteter endlicher freier Antworten. Sie gestatten keine allgemeine endliche Flusssumme für jedes rationale Potential an einem unendlich verzweigten Knoten.

## 2. Das präzise Kriterium für eine fehlende Wirkung

Sei $U$ ein linearer globaler Schritt, $P$ eine orthogonale Ablesung und $Q=I-P$. Ein lokaler Schritt allein aus dem aktuellen Wert ist für alle Anfangszustände genau dann möglich, wenn $PUQ=0$. Vergleiche dazu $x$ und $Px$. Für eine lokal vorbereitete Eingabe ergibt sich schon beim zweiten Schritt

$$
PU^2P-(PUP)^2=PUQUP .
$$

Für allgemeine Anfangsdaten setze $A=PUP$, $B=PUQ$, $C=QUP$, $F=QUQ$, $x_n=PU^n z$ und $y_0=Qz$. Durch Einsetzen der äußeren Rekursion ergibt sich exakt

$$
x_{n+1}=A x_n+B F^n y_0+\sum_{j=0}^{n-1} B F^{n-1-j} Cx_j .
$$

Bei $n=0$ ist die Summe leer. Das zweite Glied enthält den unbekannten Anfangszustand außerhalb des Fensters. Die Summe ist die Rückkehr schon ausgetretener Komponenten. Eine bloße Projektion zwischen allen Schritten löscht beide. Für einen Fluss gilt entsprechend $P U(s+t)P-P U(s)P U(t)P=P U(s)Q U(t)P$. Diese Gleichung liefert einen direkten Test der lokalen Zusammensetzung.

Im Code ergänzen sich folgende Resultate.

- [CL-215](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean) liefert `existence_iff` bei mitgelieferten Repräsentanten und Cauchy-Modulus für die Ausgaben entlang einer kofinalen Folge. `common_tick` vergleicht bereits geschlossene lokale Schritte bei gleicher globaler Schrittzahl.
- [CL-216](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0218/CL216CompletionDynamics.lean) liefert die nicht expansive Fortsetzung auf dem dichten Kern bei expliziter Überdeckung und benannten Ausgaben. [`orbit_error`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0218/CL216OutputStability.lean) begrenzt die Abweichung durch Anfangsfehler plus Summe der lokalen Fehler. Bei $T/h$ Schritten reicht ein gleichmäßiger Einzelfehler $o(h)$. Eine bloße Schranke $O(h)$ garantiert dies nicht.
- [CL-217](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean) zeigt am reellen Träger, dass Erhaltung der Paarung an **allen** Ankern für **alle** Eingaben nur ein gemeinsames Vorzeichen erlaubt. Ist jeder Zeitschritt ein Quadrat eines solchen Schritts, bleibt nur die Identität. Eine nichttriviale globale kontinuierliche Isometrie muss also wenigstens eine der lokalen Paarungen verändern. Das ist eine notwendige Bedingung, kein Beweis, dass jede einzelne Region jederzeit Energie austauscht.
- [CL-220](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0222/CL220RegionalPredictionLimit.lean) konstruiert für `ffAutoDual` zu jedem endlichen Horizont zwei normierte Präparationen mit denselben bisherigen Marken beider Kanäle aller Alter. Die nächste vorzeichenbehaftete Probe ist $+1$ bzw. $-1$. Der optimale absolute Worst-Case-Fehler beträgt 1. Das betrifft diese Ablesefamilie und keine allgemeine Unvorhersagbarkeit der globalen Dynamik.


## 3. Direkter Test an den 84 Kanten

Ich rechne in der reellen Kantenrealisierung $\ell^2(\mathcal E_\Omega)$ mit jeder orientierten Kante genau einmal und mit einheitlichem Bezugspunkt. Die Vorbereitung $e$ ist die erste ausgehende Kanten-Einheit der effektiven Wurzel. Ein Sternzug ist das vorhandene Wort

$$
W_{q,M}=(2D_q-I)(2E_M-I),\qquad 2\le q<M .
$$

$E_M$ summiert die Projektionen an den $q$ zugelassenen Kindern, je mit Arität $M$. Der rechte Faktor wirkt zuerst. Die Lean-Indizes sind $q-2,M-2$. Dieses Wort ist eine konkrete Wahl. Es ist kein Gesetz, das jeder weiteren Ω-Konstruktion vorgeschrieben wäre.

Die Primäranker sind [`edge_projection`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0220/CL218StarOverlap.lean), [`star_root`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0231/CL229RootLayer.lean) und [`compression`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0220/CL218StarCompression.lean). Die unendlichen Profile stehen in [MIX](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/knowledge/reports/PAPER_H/transport/MIX.md) und [ROW](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/knowledge/reports/PAPER_H/passages/ROW.md). Mit $\rho=(q-1)/q$, $\mu=(M-q)/(q(M-1))$, $g=D_qe$ und $h=E_M g$ gilt

$$
E_Me=0,\quad \|g\|^2=\rho^2,\quad D_q h=\mu g,\quad
We=e-2g,\quad W^*e=e-2g+4h .
$$

Damit ist die volle zweite Amplitude $1-8\rho^2\mu$. Die Differenz zur zwischenzeitlich abgeschnittenen Dynamik ist $4\|Qg\|^2-8\langle Qh,Qg\rangle$. Für einen Weg mit erster Marke $i$ und $d$ weiteren Kanten ist der Koeffizient von $g$ gleich $\rho(\delta_{i0}-1/q)q^{-d}$ auf den zugelassenen Wegen. Für $h$ ersetzt man den radialen Faktor durch die Differenz der Profile zu $q$ und $M$, jeweils null außerhalb ihrer eigenen Markenmenge. Auf der ersten Reihe ist diese Differenz null.

Für das Fenster $b\le q$ mit Tiefe $L$ setze $G_L(z)=\sum_{d=0}^{L-1}z^d$ und $C=\rho^2(\rho^2+(b-1)/q^2)$. Die Summation über die sichtbaren Wege gibt

$$
\begin{aligned}
\|Qg\|^2&=\rho^2-CG_L(b/q^2),\\
\langle Qh,Qg\rangle&=\rho^2\mu-C\big[G_L(b/q^2)-G_L(b/(qM))\big].
\end{aligned}
$$

| Tatsächliche Aritäten | Außenenergie nach einem Zug | Volle zweite Amplitude | Mit Zwischenschnitt | Voll minus geschnitten |
|---|---:|---:|---:|---:|
| $(4,5)$ | $9/256$ | $23/32$ | $4609/6400$ | $-9/6400$ |
| $(5,6)$ | $98944/390625$ | $497/625$ | $2153321/3515625$ | $642304/3515625$ |

Beide Zeilen verwenden dasselbe Fenster $b=4,L=3$ und verschiedene globale Wörter. In der ersten Zeile liegt die verlorene Energie nur unterhalb der Tiefe 3. In der zweiten sind auch seitlich fehlende Marken beteiligt. Die negative Amplitudenkorrektur bedeutet keine negative Energie. Für $(4,5)$ gilt bei beliebiger Tiefe $L\ge1$

$$
\|QWe\|^2=\frac{9}{4^{L+1}},\qquad
\langle e,WQWe\rangle=\frac{27}{16}
\left(\frac{2\cdot5^{1-L}}4-\frac{4^{1-L}}3\right).
$$

Die Differenz wechselt schon zwischen $L=2$ und $L=3$ ihr Vorzeichen. Dieser einzelne Stern koppelt den Vorgänger der Wurzel nicht an. In Abschnitt 5 wird auch diese Richtung berücksichtigt.

## 4. Ein kontinuierlicher Grenzfluss aus der Vierersicht

### 4.1 Ein fester lokaler Stern

Die folgenden Schritte sind **eigene analytische Folgerungen** aus der Sternkompression, der [Kreuzungsabbildung](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0220/CL218CrossingSpan.lean), der [Blockzerlegung](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0223/CL221ParentReturn.lean) und den [scharfen Fehlern](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0227/CL225StarBound.lean). Die untere Arität bleibt jetzt bei 4. Die obere $M>4$ wächst.

Sei $V$ der dreidimensionale Raum der ausgeglichenen Wurzelmoden im Bild von $D=D_4$. Für $v\in V$ setze

$$
\mu_M=\frac{M-4}{4(M-1)},\quad
T_Mv=\frac{\mu_M v-E_Mv}{\sqrt{\mu_M(1-\mu_M)}} .
$$

Wegen $D E_Mv=\mu_M v$ ist $T_M$ eine Isometrie in $\ker D$. Auf $V\oplus T_MV$ wirkt $W_M$ als Drehung mit $J_M v=T_Mv$, $J_MT_Mv=-v$ und

$$
\cos\alpha_M=2\mu_M-1=-\frac12-\frac{3}{2(M-1)},
\qquad \sin\alpha_M=2\sqrt{\mu_M(1-\mu_M)} .
$$

Erweitere $J_M$ durch null. Der aktive Raum reduziert beide Projektionen. Außerhalb davon kommutieren sie, denn $DE_M(\ker D)=V$ und die fremde Komponente liegt orthogonal zu $V$. Dort ist $W_M^2=I$. Die nichtleeren Haarblöcke in $DH$ sind unter beiden Projektionen fest. Das ist der `cons`-Fall von `block_return`, der keine Resonanzbedingung nutzt. Die Wurzelblöcke spannen $V$ auf. Somit gilt auf dem ganzen Raum

$$
\|D(W_M^3-I)\|^2=2-2\cos(3\alpha_M)
=\frac{27 M}{(M-1)^3}.
$$

Für kein endliches $M>4$ verschwindet dieser Defekt. Im Grenzwert entsteht eine Dreier-Rückkehr. Das verletzt [CL-219](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0221/CL219StarSampling.lean) nicht. Dort sind bei endlichen Aritäten nur $(2,3)$ und $(3,9)$ für eine geschlossene Elternablesung bei positivem Takt zugelassen, jeweils in Vielfachen von drei. **Drei Züge sind keine Tiefe drei.**

### 4.2 Der Zeitmaßstab und sein Fehler

Für eine zugelassene erste Marke bezeichnet $R_i(k)$ den Nachlauf unter dem Kind mit Koeffizienten $k^{-d}$ auf jeder der $k^d$ zulässigen Fortsetzungen der Länge $d\ge1$. Dann

$$
\langle R_i(k),R_i(l)\rangle=\frac1{\max(k,l)-1},\qquad
\tau_M=\|R_i(M)\|^2=\frac1{M-1}.
$$

Es ist also möglich, die Tickweite anhand eines bereits vorhandenen Restenergieparameters zu wählen. **Die Identifikation dieses Parameters mit Dauer ist eine zusätzliche Kalibrierung.** Für $N>M$ ist die Energie der Differenz $R_i(M)-R_i(N)$ exakt $\tau_M-\tau_N$.

Die Kinderprojektionen wachsen geschachtelt. Ihr starker Grenzwert $E_\infty$ im Hilbertvergleich definiert $T_\infty$ durch $\mu_\infty=1/4$. Äquivalent kann man die Grenzprofile aus Abschnitt 5 direkt verwenden. Wegen $E_ME_\infty=E_M$ gilt auf $V$

$$
T_M^*T_\infty=\sqrt{1-4/M}\,I,\qquad
\|J_M-J_\infty\|=\sqrt{2-2\sqrt{1-4/M}}.
$$

Die zweite Identität folgt aus den beiden zueinander adjungierten Nebendiagonalblöcken bezüglich $V\oplus V^\perp$. Für $u=3/(M-1)$ ist $\alpha_M=\arccos(-(1+u)/2)$. Bei $M\ge7$ ist die zweite Ableitung nach $u$ zwischen 0 und 1. Somit

$$
0\le \alpha_M-\frac{2\pi}3-\frac{\sqrt3}{M-1}
\le\frac{9}{2(M-1)^2}.
$$

Drei Züge entfernen die Grundrotation auf dem aktiven Teil, sechs entfernen auch das mögliche Minuszeichen auf dem Rest. Setze $M_j=1+6\cdot2^j$. Ein Block von sechs Zügen erhält die Dauer $6\tau_{M_j}=2^{-j}$. Für ganze $n$ und $t_j=n2^{-j}$ gilt

$$
\left\|W_{M_j}^{6n}-\exp(\sqrt3\,tJ_\infty)\right\|
\le \sqrt3\,|t_j-t|+\frac{9|t_j|}{2(M_j-1)}
+\sqrt3\,|t_j|\sqrt{2-2\sqrt{1-4/M_j}}. \tag{1}
$$

Zuerst vergleicht man die Winkel nach $6n$ Zügen. Dann integriert man die Ableitung des Produkts der beiden gegenläufigen Exponentialflüsse. Die umgebenden Isometrien kosten dabei keinen zusätzlichen Faktor. Negative Zählwerte verwenden inverse Wörter. Bei benanntem reellem $t$ genügt eine rationale Näherung bis $2^{-j-1}$, die auf das nächste Gitter gerundet wird. Der Gesamtfehler im Argument ist höchstens $2^{-j}$. Ein exakter Vergleich eines beliebigen reellen Wertes mit einer Gittergrenze entfällt.

Die endlichen Blöcke sind nicht exakt kompatibel. Gleichung (1) gibt die asymptotische Kompatibilität und einen Modulus. Auf dem aktiven Teil bleibt der Abstand eines einzelnen Zuges von der Identität im Grenzwert $\sqrt3$. **Nur die vollständig ausgeführten Blöcke** haben die gezeigte kontinuierliche Zeit. Die Zwischenzustände dürfen nicht stillschweigend derselben stetigen Kurve zugeordnet werden.

Die Grundphase lässt sich auch bei fester unterer Arität 2 in vier Zügen beseitigen. Allgemein muss für einen festen periodischen Block $2\cos\alpha_\infty=4/q-2$ eine algebraische ganze Zahl sein, weil die Phase eine Einheitswurzel wäre. Als rationale Zahl muss sie ganz sein. Bei $q\ge2$ bleiben 2 und 4. Diese eingeschränkte Klassifikation motiviert den Vierertest, ohne eine fundamentale Viererwahl zu erzwingen.


## 5. Alle Wurzeln und der ganze äußere Rest

### 5.1 Zusammensetzen ohne doppelt gezählte Moden

Für jede Wurzel $u$ und jeden ausgeglichenen Einheitsvektor $a=(a_0,\dots,a_3)$ mit $\sum a_i=0$ definiere

$$
r_u(a)=\sum_{i<4}a_i e_{u,i},\qquad h_{u,k}(a)=\sum_{i<4}a_iR_{u,i}(k),\qquad s_u(a)=\sqrt3\,h_{u,4}(a).
$$

$r$ und $s$ sind orthonormal. Ein normiertes Wurzelprofil ist $v=(\sqrt3\,r+s)/2$. Die Kinderprojektion vernichtet $r$ und schickt $h_{u,4}$ auf $h_{u,4}-h_{u,M}$. Diese Differenz ist im breiteren Kindkegel ausgeglichen, während das gleichförmige Profil $h_{u,M}$ zu dessen ausgeglichenen Haarblöcken orthogonal ist. Daraus folgen $T_\infty v=(r-\sqrt3\,s)/2$ und

$$
J_\infty r=-s,\qquad J_\infty s=r .
$$

Für verschiedene Wurzeln sind sogar die abgeschlossenen Spannräume $\mathcal B_u$ der $r_u(a), h_{u,k}(a)$ mit $k\ge4$ orthogonal. Bei disjunkten Kegeln ist dies unmittelbar. Liegt die zweite Wurzel unter der ersten, so hat das Vorfahrenprofil auf jeder gemeinsamen Ebene unter der zweiten Wurzel entweder nur Nullen oder denselben Koeffizienten auf jeder der vier ersten Marken. Die Zahl der gemeinsamen Fortsetzungen pro Marke ist ebenfalls gleich. Die Paarung verschwindet wegen $\sum a_i=0$ auf jeder Ebene. Absolute Summierbarkeit der Produkte folgt aus der Energieabschätzung von Cauchy und Schwarz.

**Folge.** Die geraden Potenzen verschiedener so gewählter Sterne kommutieren schon bei endlichen Breiten. Für einen einzelnen Zug ist das hier nicht behauptet. Auf der orthogonalen Summe der $\mathcal B_u$ setzt man alle lokalen Generatoren gleichzeitig ein, auf ihrem orthogonalen Komplement null. Der resultierende beschränkte schiefadjungierte Operator $J$ erfüllt $J^3=-J$ und

$$
U(t)=I+\sin(\sqrt3\,t)J+[1-\cos(\sqrt3\,t)]J^2 .
$$

Dies ist eine normstetige orthogonale Gruppe im reellen Vergleichsraum. Bei gemeinsamem $M_j$ und gemeinsamer Blockzahl gilt (1) für die gleichzeitige direkte Summe in Operatornorm, denn die Norm ist hier das Supremum der Blocknormen. Ausführungen an nur endlich vielen Orten konvergieren im Allgemeinen lediglich stark. Der gemeinsame Bezugspunkt wird über die Kantenkoordinaten beibehalten.

**Reichweite.** Der gewählte Grenzfluss lässt jede Kante mit Endmarke $\ge4$ fest. Auch die aktiven Orte haben keine beliebige gegenseitige Kopplung. Der Fluss ist auf dem gesamten Raum definiert, beschreibt aber nur einen speziellen Teil seiner möglichen Dynamik. Gemeinsame Marken, Reihenfolge, Wiederholungszahl und Synchronisierung sind Experimentiervorgaben. Gerade deshalb wäre es unzulässig, diese Lösung als ausgezeichnete Zeit von Ω zu deklarieren.

### 5.2 Ein endlicher Algorithmus mit Schranke für den unendlichen Rest

Sei $x$ ein benannter, beliebig genau approximierbarer Energiezustand und $x_f$ ein endliches Kantenpaket mit $\|x-x_f\|\le\eta$. Für jede Kante des Pakets behalte die Quelle und ihre ersten $K$ Vorfahren. Verwende an der Vereinigung $F$ nur einmal je Ort den angegebenen Sechserblock. Für eine Einheitskante kann beim $k$-ten strikten Vorfahren nur das $s$-Profil mitwirken. Seine gesamte quadratische Projektion über eine orthonormale Kontrastbasis ist höchstens $(9/4)16^{-k}$, da die quadrierten Basiswerte je Marke zu $3/4$ summieren. Der Rest ab $k=K+1$ beträgt höchstens $(3/20)16^{-K}$. Für das endliche Produkt $V_{F,j,n}$ folgt mit der rechten Seite $b_j$ von (1)

$$
\boxed{\quad
\|U(t)x-V_{F,j,n}x_f\|
\le \eta + b_j\|x_f\|+2\sqrt{3/20}\,4^{-K}\|x_f\|_1 .
\quad} \tag{2}
$$

Zum Beweis erst den exakten Grenzfluss auf die behaltenen Wurzeln einschränken und danach diese endlichen Blöcke approximieren. So tritt kein mit der Anzahl der Wurzeln wachsender Fehlerfaktor ein. Die 1-Norm betrifft nur das endliche Paket. (2) kontrolliert Präparation, Vorfahren und Zeittakt. Eine numerische Auswertung der weiterhin unendlich tiefen Haarprofile benötigt zusätzlich eine Tiefenschranke, etwa die geometrische Summe für $R_i(k)$ oder die folgende Projektion. Ein reines lokales Messergebnis liefert noch kein $\eta$ für den unbekannten Weltzustand.

### 5.3 Exakte Reduktion bei beliebiger Tiefe

Schreibe $P$ für das vieräre Kantenfenster der Tiefe $L$, $c=\cos(\sqrt3 t)$ und $s=\sin(\sqrt3 t)$. An jedem inneren Ort auf Tiefe $h<L$ erhält man je drei Kontraste. Beim normierten Nachlauf beträgt die außerhalb des Fensters liegende Energie

$$
\tau_h=4^{-(L-h-1)},\qquad \beta_h=\sqrt{1-\tau_h}.
$$

Dies folgt aus $3\sum_{d\ge L-h}4^{-d}$. In der Basis aus dem Reihenprofil und dem normierten sichtbaren Teil des Nachlaufs hat $PU(t)P$ den Block

$$
\begin{pmatrix}c&\beta_h s\\-\beta_h s&1+(c-1)\beta_h^2\end{pmatrix}.
$$

Bei $\beta_h=0$ bleibt nur der Eintrag $c$. Für die drei Ebenen im Beispiel sind die fehlenden Anteile am jeweiligen normierten Nachlauf $1/16$, $1/4$ und $1$. Für die lokale Vorbereitung $r$ am Ausgangsknoten ist die tatsächliche Außenenergie $\tau_0 s^2$, während die Korrektur der vorzeichenbehafteten Rückkehr

$$
\langle r,[PU(2t)P-(PU(t)P)^2]r\rangle=-\tau_0s^2
$$

beträgt. Bei Vierteldrehung und Tiefe 3 erhält man $-1$ statt $-15/16$ für die zweite Amplitude. An der untersten sichtbaren Reihe ergibt sich $-1$ statt $0$. Diese Auslöschung in der Zwischenablesung kann eine vollständige Rückkehr verdecken.

**Vorfahren.** Sei $Z_d=2^{-d}\sum_{|w|=d}e_w$ die normierte gleichförmige Reihe. Schreibe $z$ für die Normierung von $z_0=\sum_{d=1}^L\sqrt3\,2^{-d} Z_d$, wobei $\|z_0\|^2=1-4^{-L}$. Ein $k$ Ebenen höherer Vorfahr hat im Fenster keinen $r$-Anteil. Sein $s$-Profil schneidet es als $4^{-(k-1)}a_{i_1}z_0$, falls der ganze Verbindungsweg Marken unter 4 hat, sonst gar nicht. $i_1$ ist die erste Wegmarke ab dem Vorfahren. Damit

$$
PU(t)Pz=[1-\lambda(1-c)]z,\qquad
\lambda=\frac45(1-4^{-L})(1-16^{-H}).
$$

$H$ ist die Zahl direkt aufeinanderfolgender zugelassener Vorfahrenwege. Auf der Achse mit Achsenmarke null ist $H=\infty$. Dann ist bei $L=3$ exakt $\lambda=63/80$, nach einer Vierteldrehung bleibt $17/80$ der **radialen Amplitude** übrig. Ohne den Vorfahrenanteil wäre es 1. Bei nur $K$ berücksichtigten Vorfahren ist der Fehler hier $(63/80)(1-c)16^{-K}$. Für eine beliebige Seitenwurzel kann bereits die erste eingehende Marke die Kopplung in diesem Modell unterbrechen.

Dies erschöpft den Außenraum für den gewählten Fluss und lokal vorbereitete Daten. Innere Wurzeln liefern $6+24+48=78$ orthogonale sichtbare Koordinaten, die Vorfahren höchstens eine weitere, die fünf übrigen auf der Achse bleiben fest. Die Orthogonalität überlebt den Tiefenschnitt durch dieselbe ebenenweise Auslöschung. Für beliebige verdeckte Anfangsdaten tritt zusätzlich $PU(t)Qx$ auf.

### 5.4 Was eine lokale diskrete Uhr tatsächlich vorhersagen kann

Für jede Ablesefolge $Y_k=PU(kh)x$ folgt aus der obigen Darstellung mit $c=\cos(\sqrt3h)$

$$
Y_{k+3}=(1+2c)(Y_{k+2}-Y_{k+1})+Y_k .
$$

Drei vollständige, vorzeichenbehaftete Vektorablesungen genügen, wenn der Takt bekannt ist. Im Fall $0<\lambda<1$ und $s=\sin(\sqrt3h)\ne0$ genügen zwei im Allgemeinen nicht. Setze $A=-J^2$. Für die radiale Richtung gilt $PAz=\lambda z$ und $PJz=0$. Der Zustand

$$
x=\frac{Az}{\lambda}-\frac{(I-A)z}{1-\lambda}
+\frac{c-1}{s\lambda}Jz
$$

hat $Y_0=Y_1=0$ und $Y_2=2(c-1)z\ne0$. Auch $x$ und $-x$ sind bis dahin bei gleicher Gesamtenergie ununterscheidbar. Bei $c=-1$ reichen zwei Ablesungen, bei $c=1$ eine. Das ist eine Aussage über Zustandsvektoren, nicht über einzelne Klicks.

Die Differenzen erfüllen $\Delta Y_{k+2}=2c\Delta Y_{k+1}-\Delta Y_k$. Mit $|\sin((m+1)\theta)|\le(m+1)|\sin\theta|$ und stetiger Fortsetzung bei $\sin\theta=0$ erhält man für Anfangsfehler je höchstens $\epsilon$ die Schranke $(1+2n^2)\epsilon$ für $Y_n$ bei exakt bekanntem $c$. Sehr dichtes Ablesen verlangt also eine eigene Fehleranalyse. Das Ergebnis gilt für diesen Einfrequenzfluss. Der Gegenbefund zu `ffAutoDual` benutzt einen anderen Schritt und andere Ablesungen.


## 6. Was sich ändert, wenn auch die Vierersicht fällt

**Das ist die entscheidende Gegenprobe zur Wahlfreiheit des Ausschnitts.** [CL-233](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0235/CL233PowerLimit.lean) behandelt pro Stufe einen einzelnen Stern, beliebige endliche Potenzen, auch bewegte Wurzeln und gegen unendlich wachsende untere Arität. Jeder starke Grenzwert auf dem festen Träger erfüllt $V^2=I$. Besitzt jedes Element einer solchen Zeitfamilie einen halben Schritt derselben Klasse, folgt $T_t=T_{t/2}^2=I$. [CL-231](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0233/CL231WordLimit.lean) enthält ein entsprechendes Hindernis für gemischte Wörter bei Länge $o(\sqrt{q_{\min}})$ und den dortigen Zulässigkeitsbedingungen. Längere gemischte Folgen und transportierte Vergleichsräume bleiben außerhalb dieser Aussagen.

### Zwei erschöpfende Ausschnitte mit verschiedenen Ergebnissen

In der Bahn von [CLOCK](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/knowledge/reports/PAPER_H/transport/CLOCK.md) nehme man $u=\mathrm{spine}(0)$, $x=e_{u,0}$, $M=q+1$ und $B_q=W_{q,q+1}^{2r_q}$. Dort gilt mit orthonormalen $H_q,K_q$

$$
x=\sqrt A\,H_q+b_q,\quad A=\frac{q-1}{q+1},\quad
B_q^{\pm1}x=\cos\theta_q\,x+(1-\cos\theta_q)b_q
\mp\sqrt A\sin\theta_q\,K_q,\quad \theta_q=4r_q\arcsin(1/q).
$$

Die frische Kante $f_q=(u\cdot0,q)$ trägt $\langle f_q,K_q\rangle=(q-1)/(q+1)$. Das folgt aus [`p3az_root_extra_edge`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0050/EdgeProfiles.lean) oder aus dem Profil $R_0(q)-R_0(q+1)$ mit der Normierung des Wurzelmodus. Daher $\|K_q-f_q\|^2=4/(q+1)$ und $\|b_q\|^2=2/(q+1)$.

Betrachte zwei Fenster mit Wurzel auf der Achse bei Höhe $-q$ und Tiefe $2q+2$. $P_q$ erlaubt die ersten $q$ Marken, $P'_q$ die ersten $q+1$. Beide Folgen erfassen jede feste Kante schließlich dauerhaft. Die frische Kante liegt nur in der zweiten. Für $P x=x$ und $Q=I-P$ liefert die Paarung der beiden Zeitrichtungen exakt

$$
\langle x,B_qQB_qx\rangle=(1-\cos\theta_q)^2\|Q b_q\|^2
-A\sin^2\theta_q\|Q K_q\|^2 .
$$

Für $\theta_q\to s$ folgt der Defekt $-\sin^2s$ mit $P_q$ und $0$ mit $P'_q$. Bei einer Vierteldrehung fehlt im ersten Fall asymptotisch die gesamte Rückkehr. Die langsamere Fensterfolge ist für keinen einzelnen festen Zustand unvollständig. Sie verliert einen mit der Verfeinerung wandernden Anteil.

Als explizite Zeitkalibrierung genügen für $s\in[0,T]$ rationale $t_q\in[0,T]$ mit $|t_q-s|\le1/q$ und $r_q=\lfloor q t_q/4\rfloor$. Dann $|\theta_q-s|\le5/q+T/(3q^2)$ durch Integration von $0\le(1-u^2)^{-1/2}-1\le u^2$ bis $1/q$. Es wird nur eine rationale Zahl abgerundet. Mit $f=((q-1)/(q+1))^2$ sind die absoluten Fehler der beiden Defekte höchstens $5(1-A)+(1-f)+|\theta_q-s|$ bzw. $4(1-A)+(1-f)$.

**Konsequenz.** Wäre $B_qx$ stark konvergent, verschwände der Außenanteil entlang beider Ausschöpfungen per Dreiecksungleichung. Das Beispiel zeigt konkret, wie die Annahme der starken Konvergenz scheitert. Eine mitgeführte Randkante kann die fehlende Phaseninformation retten. Das ist eine zusätzliche Vorschrift für den Vergleich der Sichtweisen.

## 7. Gegenmodell mit wirklicher Kopplung aller Marken

[Paper H, CL-267](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/knowledge/reports/PAPER_H/triple/GLOBAL_TIME.md) wählt einen anderen Generator. Für Kanten-Einheiten $e$ und deren direkte Nachfolger $f_j(e)$ gilt

$$
S e=\sum_{j\ge0}w_j f_j(e),\qquad \sum_{j<q}w_j^2=(1-1/q)^2\quad(q\ge2),
\qquad w_0^2=w_1^2=1/8,\quad K=S-S^*.
$$

Die Gewichte sind nichtnegativ. Die Regel für die kumulierte Stärke ist ein ausdrücklich ausgewiesenes Postulat. Das Modell liefert eine normstetige Gruppe $U_K(t)=e^{tK}$ und koppelt alle Marken. Die analytische Konstruktion ist im Katalog offen. Dasselbe Zeitzeichen in zwei Modellen bedeutet keine gemessene Gleichheit ihrer Zeitskalen.

### Alle 84 Richtungen koppeln nach außen

Seien $A=PKP$, $B=QKP$, $F=QKQ$. Für $v=(w_0,w_1,w_2,w_3)^T$ ist $\|v\|^2=9/16$. Die nicht zugelassenen Kinder tragen an jeder inneren Quelle $7/16$ und die Blätter verlieren die gesamte ausgehende Richtung. Oben teilen sich vier Kanten genau eine Vorgängerkante. Die übrigen Außenrichtungen sind disjunkt. Deshalb gilt auf dem 84-dimensionalen Fenster

$$
B^*B=\mathrm{diag}\left(\frac7{16}I_4+vv^T,\frac7{16}I_{16},I_{64}\right).
$$

Die Eigenwerte sind 1 mit Vielfachheit 65 und $7/16$ mit Vielfachheit 19. Für diese Kopplung gibt es keine von null verschiedene Innenpräparation ohne anfängliche Außenwirkung. Mit $K^*=-K$ erhält man

$$
P e^{tK}P-e^{tA}=-\frac{t^2}{2}B^*B+O(t^3)
$$

auf $PH$. Für die erste Einzelkante beträgt die führende Korrektur $-9t^2/32$. Für eine beliebige Anfangszerlegung $(x_0,y_0)$ lautet die exakte reduzierte Gleichung

$$
\dot x(t)=A x(t)-B^*e^{tF}y_0-\int_0^t B^*e^{(t-s)F}B x(s)\,ds .
$$

### Exakte Berücksichtigung der unendlichen Fortsetzung

Im Laplace-Bereich bei $z>0$ sei $g$ der Diagonaleintrag der Resolvente eines nach oben getrennten vollständigen Tochterbaums. Schur-Elimination mit $\sum w_j^2=1$ ergibt $g=1/(z+g)=(\sqrt{z^2+4}-z)/2$. Das Vorzeichen plus folgt aus der Schiefsymmetrie. Auf der Achse mit Marke null hat der nach oben verbleibende Vorgängerast nach dem Entfernen der einen Achsentochter ebenfalls den Wert $g$. Tatsächlich erfüllt sein Wert $p=1/(z+(7/8)g+p/8)$ mit eindeutiger positiver Lösung $p=g$.

Am Fenster fehlen diesem Außenbaum vier Töchter. Daher ist $h=1/(z+(7/16)g+g/8)$ und mit dem auf die erste Reihe beschränkten $v$ folgt

$$
B^*(zI-F)^{-1}B
=g\,\mathrm{diag}\left(\tfrac7{16}I_4,\tfrac7{16}I_{16},I_{64}\right)
+h\,vv^T .
$$

Bei $z=3/2$ sind $g=1/2$, $h=32/57$ und der erste Diagonaleintrag $527/1824$. Dies summiert die Vorfahren und ihre nicht sichtbaren Seitenkegel auf der Achse einschließlich aller Tiefen. Bei einer Seitenwurzel läuft man zunächst zum Achsenvorfahren. Ist bei einem Elternast die Verbindung zur entfernten Tochter von Gewicht $w_j$, so ersetzt man die $7/8$ durch $1-w_j^2$ und die $1/8$ durch das quadrierte Eingangsgewicht des betrachteten Elternknotens. Die Rekursion bis zum Fenster ist endlich.

### Direkte Gegenrechnung im Zeitbereich

Für den normierten Kontrast $a=(e_{u,0}-e_{u,1})/\sqrt2$ gilt $S^*a=0$. Der Raum der $S^k a$ trägt die einseitige Verschiebung. Bei $2k$ Schritten gibt es $\binom{2k}{k}/(k+1)$ nichtnegative Rückkehrwege, jeweils mit Vorzeichen $(-1)^k$. Im abgeschnittenen Fenster bleiben drei Kettenplätze mit Kopplung $3/4$. Somit

$$
\langle a,e^{tK}a\rangle=\sum_{k\ge0}\frac{(-1)^kt^{2k}}{k!(k+1)!},\qquad
\langle a,e^{tA}a\rangle=\frac{1+\cos(3\sqrt2\,t/4)}2 .
$$

Bei $t=2$ liegen die beiden Werte in $[-0.03302166401178,-0.03302166401177]$ und $[0.23843305285557,0.23843305285558]$. Die Intervalle stammen aus rationalen alternierenden Reihen mit Restglied. Der Kontrast unterdrückt die Elternkante. Die allgemeine Matrix oben erfasst sie.

**Unterschied zur Viererrotation.** Hier reicht selbst eine beliebig lange, aber feste endliche Ablesefolge des 84-dimensionalen Fensters bei Schrittweite $h\ne0$ nicht für alle Eingaben aus. Denn $(S^*)^n\to0$ stark, zunächst auf Kanten-Einheiten wegen $\sup w_j<1$, dann durch Dichte. Die Identität $I=\sum_{n\ge0}S^n(I-SS^*)(S^*)^n$ im starken Sinn zerlegt den Raum in einseitige Verschiebungen. Nach Komplexifizierung, Phasenwechsel der Basis und Sinusentwicklung wird $iK$ zu Multiplikation mit $\pm 2\cos\theta$ auf $(0,\pi)$. Die Phasen $e^{\pm 2ih\cos\theta}$ besitzen keine Niveaumenge positiven Maßes und somit keine Eigenvektoren. Eine eindeutige Prognose aus $n$ aufeinanderfolgenden Ablesungen würde dagegen den nichttrivialen endlichdimensionalen Raum $\sum_{k<n}(U_K(h)^*)^k PH$ invariant unter $U_K(h)^*$ machen. Denn der gemeinsame alte Kern müsste auch im nächsten Ablesekern liegen. Ein solcher endlichdimensionaler Raum hätte nach Komplexifizierung einen Eigenvektor. Der Widerspruch gilt sogar für nichtlineare Prognoseregeln und benutzt die ganze Klasse möglicher Anfangsdaten.


## 8. Was bei Zeit vervollständigt wird

### 8.1 Der abgeschlossene Zähler und das offene Gitter

Für jeden festen Takt $\Delta>0$ wird jede Cauchyfolge in $\Delta\mathbb Z$ schließlich konstant. Man wähle den Cauchy-Schnitt zur Genauigkeit $\Delta/2$. Für ein festes endliches Zeitfenster gilt dasselbe. Unbegrenzte Fortsetzung des Fensters ergibt beliebig viele Ticks. Dazwischen entstehen keine weiteren Zeitpunkte.

Anders liegt es bei $G=\bigcup_j 4^{-j}\mathbb Z$. Abstände in diesem Gitter können beliebig klein sein. Die Cauchy-Vervollständigung mit den üblichen rationalen Abständen liefert die reelle Zeitachse. Ohne negative Zeiten erhält man die Halbgerade. Dieselbe Aussage gilt für die dyadischen Takte aus Abschnitt 4. Die Skaleneinheit ist dabei gesetzt. Für eine Wirkung auf Zuständen braucht man zusätzlich Verträglichkeit der feineren Schritte und einen Stetigkeitsmodulus. Ein periodisches Signal unterscheidet ohne Umlaufzählung nur Phasen. Der Fluss aus Abschnitt 5 hat die Periode $2\pi/\sqrt3$. Das ist keine eindeutige absolute Datierung.

Diese Unterscheidung ist im Projekt angelegt. [`CSeq`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/Foundation/Completions/TreeAnalysis/CauchyData.lean) enthält Folge, Modulus und Modulusbeweis. [`finiteOmegaRealIso`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/Foundation/Completions/TreeAnalysis/ArityCompletionTransfer.lean) vergleicht die skalaren geordneten Vervollständigungen ab Arität zwei. Daraus folgt keine Gleichheit der Dynamiken. [`extendR_unique`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/Foundation/Completions/TreeAnalysis/CompletionCharacterization.lean) ist ein skalarer Fortsetzungssatz unter Stetigkeitsvoraussetzungen.

### 8.2 Eine vorhandene positive Zeitbrücke und ihre Grenze

P72 und CL-64 enthalten im **gesonderten Mathlib-Vergleich** bereits mehr als diskrete Zeit. [`completed_strong`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/ActualCompletion.lean) verbindet für festes $q\ge2$ bei rationalem $t$ die $2^j$ nativen Schritte mit Parameter $t/(2\cdot2^j)$ auf dem abgebildeten abgeschlossenen Zustandsraum mit dem Diagonalfluss. [`strong_refinement` und `moment_certificate`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/Diagonal.lean) behandeln im komplexen Vergleichsraum reelle Zeiten und liefern bei endlichem dritten Frequenzmoment im Normsinn

$$
\|U_j(t)x-U(t)x\|\le\frac{|t|^3}{12\cdot4^j}\,\||\omega|^3 x\|.
$$

[`flow_add`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/IdentifiedFlow.lean) gibt die Zusammensetzung. [`native_sharp`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/ActualModes.lean) gibt zugleich für jedes $k\ne0$ den Operatornormdefekt $\|\mathrm{step}(2k)-\mathrm{step}(k)^2\|=2$ auf dem unbeschränkten Diagonalmodell. Das ist der Vergleich eines groben mit zwei feinen Schritten. Seine Norm ist keine Fehlerschranke für eine fest gewählte niederfrequente Präparation. Die Ergebnisse widersprechen sich nicht.

### 8.3 Die Zeitreduktion selbst erzeugt ein Gedächtnis

Die geschützte Speicherbahn in [`orbit_gram`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0247/CR56640a52PacketAge.lean) liefert für den dortigen Index `g.arity = 0`

$$
\langle X_n,X_m\rangle=2(a^2+d^2)\mathbf1_{n=m}.
$$

Wählt man $a=d=1/2$, bleiben benachbarte Zustände im Abstand $\sqrt2$, auch wenn ihre Etiketten den Abstand $4^{-j}$ erhalten. Eine solche Umbenennung kann nicht stark stetig werden. [`finite_blind` und `scale_ambiguity`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0247/CR56640a52MemoryDuration.lean) zeigen zusätzliche Grenzen einer Datierung aus endlich vielen Speicherproben und der Ordnung allein.

Ein explizites Gegenexperiment ist auf der bilateralen Verschiebungsbahn des Detektors möglich. Die [Vorläufer](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0154/SharedRecordAutonomousDualInlet.lean) bilden die negativen Altersindizes, ab Alter null wird `ffAutoDual` vorwärts iteriert. Paarungserhaltung und [`ff_aut_dual_precursor_gram`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0154/SharedRecordFiniteHistory.lean) geben nach gemeinsamer Verschiebung die Orthonormalität. Schreibe $Se_n=e_{n+1}$ für diese Bahn. $S$ bezeichnet hier die Altersverschiebung.

Vergleiche eine Verfeinerung $Je_n=\sum_{i=0}^3 c_i e_{4n+i}$ mit reellen Gewichten $\sum c_i^2=1$. Jedes solche $J$ ist isometrisch und erfüllt $JS=S^4J$. **Diese exakte Verträglichkeit allein genügt nicht.**

- Bei $Je_n=e_{4n}$ bleibt der Nachbartick im Abstand $\sqrt2$.
- Bei $c_i=1/2$ gilt $\|S^r J^j e_n-J^j e_n\|^2=2r/4^j$ für $0\le r\le4^j$. Auf dem durch diese Einbettungen gebildeten direkten Limes sind damit die Gitterverschiebungen auf einer dichten Familie stetig. Isometrie und Abschluss liefern eine stark stetige Gruppe. Die Konstruktion vergleicht verschiedene Auflösungen und ersetzt keine schon vorgegebene Feinbewegung auf dem ursprünglichen Träger.
- Für stationäre Gewichte ist sogar die Gleichverteilung bis auf gemeinsames Vorzeichen notwendig. Setze $a_j=\langle SJ^je_0,J^je_0\rangle$. Dann $a_{j+1}=\sum_{i=0}^2 c_i c_{i+1}+c_3c_0a_j$. Bei Stetigkeit muss $a_j\to1$ gelten. Daraus folgt $\sum_{i\bmod 4}(c_i-c_{i+1})^2=0$. Dies ist eine Auswahl innerhalb der angegebenen Blockfamilie.

Für die flache Wahl und drei Verfeinerungen gibt es $M=64$ Mikrotakte je Grobtakt. Sei $J_3=J^3$ und $P_3=J_3J_3^*$. Durch Zählen der Überlappungen gilt für $0\le r\le M$

$$
C(r)=J_3^*S^r J_3=(1-r/M)I+(r/M)S .
$$

Für $r+s\le M$ ist die ausgelassene Rückkehr bei zeitlicher Zwischenreduktion

$$
J_3^* S^s (I-P_3) S^r J_3
=C(r+s)-C(s)C(r)=-\frac{rs}{M^2}(I-S)^2.
$$

Mit $r=s=32$ hat die ausgelassene Komponente am normierten Altersimpuls das Normquadrat $3/8$. Nur die Hälfte der Energie ist bei der ersten Halbzeit in der groben Sicht. Derselbe Effekt bleibt bei immer feinerer Unterteilung bestehen, solange man zur Hälfte des Grobtakts erneut auf den groben Raum projiziert. Das ist eine explizite zeitliche Entsprechung der räumlichen Rückwirkung, keine Identifikation der 64 Blätter mit den 64 Zeitzellen.

## 9. Fehlerschranken, WLPO, Markov und LPO

Die entscheidende Trennung verläuft zwischen kontrollierter Näherung und exakter Entscheidung über einen unendlichen Rest. Für die kodierte Familie beliebiger Boolströme aus [CL-220](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0222/CL220RegionalLogic.lean) gelten im nativen Beweis die folgenden Äquivalenzen.

| Universelle Anforderung für diese Testfamilie | Logische Stärke |
|---|---|
| Immer still oder die Aussage „immer still“ ist falsch | WLPO |
| Aus „nicht immer still“ einen Trefferindex gewinnen | Markov-Prinzip |
| Einen Trefferindex oder dauerhafte Stille liefern | LPO |
| Für jede so konstruierte kompatible Präparationsfolge einen starken Grenzwert nachweisen | LPO |

Das Markov-Prinzip der konstruktiven Logik und die Markov-Eigenschaft eines stochastischen Prozesses sind verschiedene Begriffe. [`CompressedLeakageDecisions`](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0210/CompressedLeakageDecisions.lean) enthält eine parallele Trennung für die Verlustenergie eines speziellen regionalen Modus. Bei rationaler Amplitude ist die Alternative entscheidbar. Für allgemeine reelle Amplituden tragen Nullentscheidung, Übergang von Ungleichheit zu Positivität und die volle Alternative wieder die genannten Stärken.

[CL-226](https://github.com/antaris82/CNNA-Research/blob/2a715c2a3495aa34b7fbce52966cab082921e9e3/PHASE_III/Phase3_0228/CL226LateHistoryEnergy.lean) liefert einen konstruktiven Ausweg unter den dortigen Voraussetzungen an die Folge später Wörter. Für $m,n\ge k+1$ gilt

$$
\|X_n-X_m\|^2\le4\,\mathrm{debt}_k,\qquad
\mathrm{debt}_k=\mathcal E(X_0)-\mathcal E(P_k X_{k+1}).
$$

Ein gegebener Schnitt $K(a)$ mit $\mathrm{debt}_{K(a)}\le2^{-a-2}$ liefert den Cauchy-Modulus $K(a)+1$ für den quadratischen Abstand. `exists_limit` setzt außerdem Namen der Zustände voraus. Die Aussage betrifft eine Langzeitfolge, keine Verfeinerung eines festen Zeitintervalls.

**Analoger Test direkt an den Zeitgittern.** Wähle in Abschnitt 8.3 je Stufe die flache Verfeinerung, außer am ersten wahren Bit eines gegebenen Boolstroms. Genau dort verwende den punktförmigen Einschub. Das ist auf jeder endlichen Stufe entscheidbar. Bei einem ersten Treffer auf Stufe $j$ liegt der eingebettete Impuls nur auf Vielfachen von vier. Ein Feintick $4^{-j}$ verschiebt ihn in eine orthogonale Menge. Die Distanz ist $\sqrt2$. Ein Stetigkeitsschnitt, nach dem alle solchen Distanzen kleiner als 1 sind, schließt also jeden späteren ersten Treffer aus. Endliche Suche bis zum Schnitt entscheidet den Strom. Umgekehrt liefern ein bekannter erster Treffer oder garantierte Stille den nötigen Schnitt, weil ab dann nur noch flache Verfeinerungen wirken. Nach $m$ weiteren flachen Stufen beträgt der quadrierte Einzeltickabstand höchstens $4\cdot4^{-m}$, wie durch Zählen der Blockgrenzen folgt.

Somit entspricht für diese zusätzliche Testfamilie die universelle Existenz eines solchen Schnitts LPO im propositionalen Sinn. Es ist kein LPO zur Auswertung eines bereits mit Modulus vorliegenden Flusses erforderlich. Der Vergleich begründet auch keine unbegrenzte operative Fähigkeit, beliebige reale Schwellenzeiten exakt zu bestimmen.


## 10. Urteil und nächste entscheidende Beweispflicht

| Gegenstand | Was folgt | Was fehlt |
|---|---|---|
| Unbeschränkte Höhen und Marken | Jede endliche Konfiguration lässt sich einbetten, Außenkanten bleiben vorhanden. | Auswahl des Gewichts und der Wechselwirkung |
| Lokaler diskreter Takt | Reihenfolge, Wiederkehr und winkelabhängige Zeitvergleiche in einem gewählten Protokoll | Zwischenzeiten und absolute Dauer |
| Globaler stetiger Parameter | Bedingt konstruierbar durch verfeinerte Blöcke mit Modulus | Ein durch die volle Ω-Dynamik erzwungener Ablauf und eine gemeinsame Kalibrierung |
| Lokale Beobachtung eines globalen Flusses | Rückwirkung, je nach Modell endliche oder unbegrenzte Vorgeschichte | Auswahl der zugänglichen Beobachtungen und der Präparationsklasse |
| Physikalische Zeit | Weder allein aus `TreeZ` noch durch bloße Skalarvervollständigung identifiziert | Operativer Vergleich verschiedener Uhren, Richtungswahl, Skalierung und relativistische Verträglichkeit |

Die Frage nach lokaler oder globaler Zeit ist unabhängig von der Frage nach diskreter oder kontinuierlicher Zeit. Auch ein globaler Schritt kann diskret sein, etwa `ffAutoDual`. Der lokale Anteil $PU(t)x$ eines stetigen Flusses ist für jede beschränkte Projektion stetig. Diskret wird die lokale Zeitangabe erst durch einen Zähl-, Ereignis- oder Ablesemechanismus. Ein globaler Gruppenparameter wäre allein auch keine physikalisch ausgezeichnete Gleichzeitigkeit.

Selbst bei perfekter Kenntnis aller ganzzahligen Ablesungen bleibt eine Mehrdeutigkeit. Drehungen mit Frequenzen $\omega$ und $\omega+2\pi k/\Delta$ liefern an allen $n\Delta$ denselben Operator. Umgekehrt bestimmen Werte auf einer dichten Menge einen stetigen Fluss eindeutig, sofern Existenz, gemeinsamer Vergleichsraum und Stetigkeit gesichert sind.

**Entscheidender Test für CNNA.** Dasselbe zugängliche Präparationsverfahren und dieselben lokalen Ablesungen auf zwei verschiedenen kofinalen Folgen vergleichen. Die physikalische Vorschrift müsste die verwendeten Wörter, ihre Orientierung sowie die Tickverhältnisse liefern. Zu zeigen wäre für jeden benannten Eingang $x$, Zeithorizont $T$ und Fehlerindex $k$ ein berechenbarer Schnitt $N(x,T,k)$, nach dem die auf denselben Zustand bezogenen Entwicklungen für alle Ablesezeiten bis $T$ um höchstens $2^{-k}$ abweichen. Dazu gehören die Zeitkomposition, ein Modulus bei null und mindestens eine quantitativ von null getrennte Bewegung. Eine getrennte Rechnung muss festlegen, ob und wie Zwischenzustände beobachtbar sind.

Die schärfste Gegenprobe ist die Änderung **einer einzigen gerade neu zugelassenen Marke** aus Abschnitt 6. Ein Verfahren, das bei identischen physikalischen Daten von der zufälligen Lage des Fensterrands abhängt, hat noch keine sichtunabhängige Zeit geliefert. Ein Programm, das die zusätzliche Kante absichtlich mitführt, muss diese Entscheidung aus der Konstruktion rechtfertigen.

## 11. Prüfprotokoll und Reproduzierbarkeit

Die GitHub-Spitze zum Beginn der Prüfung war `2a715c2a3495aa34b7fbce52966cab082921e9e3`. Der ausgecheckte Baum `783076a868dc8fde37fd5d46b03bc0d28138054e` stimmte mit dem geprüften Synchronisierungspaket überein. Das Git-Arbeitsverzeichnis blieb ohne versionierte Änderungen.

- Katalogprojektion aus den Ereignissen mit `python3 knowledge/review.py rebuild` neu erzeugt. Null Konflikte. Ausgelesen wurden P72 und P101 sowie die Status und Beschreibungen von CL-64, CL-209 bis CL-267 und CR-56640a52. CL-213 steht auf `partial`, CL-215 bis CL-237 auf `closed`, CL-241 auf `in_progress` und CL-242 bis CL-267 auf `open`. Der Speicherbeitrag CR-56640a52 steht im Aufgabenstatus `candidate_accepted` und sein Quelltext ist in Phase3_0247 vorhanden. Ein Aufgabenstatus belegt keine physikalische Aussage.
- Lean 4.35.0. Vor dem abschließenden gezielten Lake-Build wurden die kompilierten Hauptdateien der 36 Zielmodule in der isolierten Prüfung entfernt. Alle 36 wurden neu gebaut. Für die Abhängigkeiten wurde der lokale Build-Cache mitverwendet. Der Lauf umfasste 1.345 Lake-Jobs. `leanchecker` bestätigte alle 36 Zielmodule. Der separate Aufruf von `#print axioms` prüfte 60 Deklarationen. 54 verwenden `propext` und `Quot.sound`, je zwei nur eines davon, zwei keines. Der zusätzliche Textscan in diesen 36 Quellen fand keine der gesuchten Beweisabkürzungen. Kein vollständiger Projekt-Replay.
- Die getrennte Mathlib-Brücke wurde auf Quelltextebene geprüft, einschließlich der verwendeten Definitionen von `lp` und des Summengrenzsatzes in der festgelegten Mathlib-Revision `56a00585`. Kein neuer Mathlib-Build. Die klassische Hilbertanalyse dieser Notiz ist von den nativen konstruktiven Aussagen zu unterscheiden.
- Die Gegenrechnungen prüfen 180 rationale Fenstervarianten, 100 endliche Drehidentitäten, 1.458 Koeffizientenvergleiche verschiedener Wurzeln, 2.496 Gegenbeispiele und Rekurrenzen zur lokalen Vorgeschichte, 2.313 Blockzeitfälle, 560 mitwandernde Phasentests und zusätzliche Grenzfälle. Für 120 Zeitgitter und 60 vollständige Spektren endlicher Projektionen wurden Gleitkommazahlen verwendet. Der größte Fehler des Spektren- und Rückkehrtests lag unter $5.2\cdot10^{-15}$. Die beiden Werte bei $t=2$ wurden unabhängig von Gleitkommafehlern rational eingeschlossen.

Die Statusangaben in diesem Abschnitt beziehen sich auf die dokumentierte Erstprüfung. [Prüfmaterial](REPRODUCTION.md) und [spätere Zuordnung der offenen Aufgaben](../../OMEGA_RESEARCH.md) sind getrennt ausgewiesen. Die analytischen Herleitungen bleiben unabhängig zu prüfen.
