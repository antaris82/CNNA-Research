# Welche Zufuhr kann einen Vorsprung aufheben?

Analytische Ergänzung von ChatGPT zu CL-283 bis CL-286 und CL-289. Der Bezug zu CL-288 betrifft den bereits bekannten Schritt von einem strikten Grenzabstand zu einem endlichen Zertifikat. Stand c163b19e, keine Änderung des Status. Die neuen Aussagen sind reelle Rechnungen. Der Übergang zu gemeinsamen Namen wird ausdrücklich angegeben. Die beiden Lean-Entwürfe in diesem Verzeichnis behandeln nur algebraische Teilschritte.

## Träger und Beobachtung

Wir verwenden [SixArmBridge](../relational_motion/src/SixArmBridge.lean), [JointStep](../relational_motion/src/JointStep.lean) und [SixArmDecision](../terminal_energy/SixArmDecision.lean) mit fester Wahl der sechs Arme. Auf der reellen Bankebene seien $0<a<1$, $a^2+\beta^2=1$, $r=a^2$ und $U$ eine feste Drehung. Die folgenden Formeln gelten pro Arität, auch wenn $U$ zwischen Versuchen wechselt.

$$
x_{j+1}=U(a x_j-\beta w_j),\qquad y_j=\beta x_j+a w_j .
$$

Es gilt $x_0=x$, $E=\|x\|^2$, $B=\sum\|w_j\|^2$. Für die beiden Achsen $(1,\pm1)/\sqrt2$ bezeichne $D=L-R$ die Differenz der über alle **neuen** Ausgaben summierten Energien. Mit $J(u,v)=(v,u)$ gilt $D=\sum y_j^T Jy_j$. $J$ ist hier die Achsenvertauschung. Altbestand und nicht ausgelesene Moden werden nicht als neue Energie gezählt. Der nach außen verschobene Speicher kehrt in dieser Verdrahtung nicht zurück.

### CL-283. Gleichzeitige Vorgabe des alten Speichers

[StreamSynthesis](../terminal_energy/StreamSynthesis.lean) konstruiert den Eingang bei leerem alten Band. Auch beliebige alte Paarwerte $v_j$ können gleichzeitig vorgegeben werden, wenn beide Folgen gemeinsam benannt sind und die Summen ihrer jeweiligen Quadratnormen einen Cauchy-Modul besitzen. Dies sind notwendige und hinreichende Bedingungen für die genannten Messkoordinaten, bei beliebiger fester Bank.

Der Eingang verwendet den Ausgangsplatz 0 und anschließend die beiden Zulaufarme. Der alte Speicher verwendet die beiden Ausgangsarme ab Platz 1, wie in [SixArmInput](../relational_motion/src/SixArmInput.lean) und [SixArm](../relational_motion/src/SixArm.lean) definiert. Diese Indexverschiebung verhindert Doppelzählung. Addiere zur bisherigen endlichen Präparation die endliche Summe der alten Bandmoden an den Plätzen $j+1$ mit Koeffizienten $v_j$. Orthogonalität liefert für $m\ge n$ die exakte quadrierte Differenz

$$
\|P_m-P_n\|^2=\sum_{n\le j<m}(\|w_j\|^2+\|v_j\|^2).
$$

Der größere der beiden Modulwerte bei Genauigkeit $k+1$ genügt für den quadrierten Fehler $2^{-k}$. Die addierten Summen besitzen gemeinsame Namen durch dieselben endlichen Skalar- und Additionsoperationen wie in prefix_names. Die benannte Vervollständigung liefert den Grenzvektor $P$. Jede einzelne Auslesung ist schließlich konstant. Umgekehrt liefern die Koordinatennamen eines Trägernamens beide Folgen. Für die Ausgangsarme begrenzt ff_tail_named_two_arms die ab hinreichender Tiefe verbleibende Energie. Dazu liegt jede endliche Menge tiefer Auslesemoden im Bild der tiefen Projektion und ist orthonormal, also ist die Summe ihrer Quadrate höchstens deren Projektionsenergie. Dies ist das Argument von named_inlet_tail mit den zwei Ausgangskindern und dem Versatz um eins.

Für jeden anderen Vektor $Z$ mit denselben Daten ist $Z-P$ zu jedem endlichen $P_n$ orthogonal. Daher ist $P$ der eindeutige Vertreter minimaler Energie $E+B+\sum\|v_j\|^2$. Vorgegeben sind simultane Koordinaten eines Zustands. Eine verlangte Erzeugung dieses Zustands aus einem leeren Band in der Vergangenheit wäre ein weiteres Problem.

## CL-285/286. Eine scharfe Ungleichung für die Vorzeichenentscheidung

Die bisherige [Richtungsrechnung](../relational_motion/analysis/controls.md) und [DarkGram](../terminal_energy/DarkGram.md) fragen nach einem vollständig dunklen Ausgang. Hier darf in beiden Kanälen beliebig viel Energie liegen. Gesucht ist der geringste Aufwand bis zum Gleichstand.

Schreibe $(Th)_j=\beta a^j U^j h$. Dann $T^*T=I$. Für jeden realen Ablauf gilt $T^*y=x$, denn

$$
\beta a^j (U^j)^T y_j=a^j(U^j)^T x_j-a^{j+1}(U^{j+1})^T x_{j+1}.
$$

Der letzte Term verschwindet nach Summation wegen $\|x_j\|^2\le E+B$. Die Energiebilanz und das Abklingen der aktiven Bank ergeben $\|y\|^2=E+B$. Zur Kontrolle des Abklingens kann man den Eingang an einem festen Index teilen. Der frühe Anteil fällt geometrisch, der späte trägt höchstens seine verbleibende Norm bei.

Sei $S=T^*JT$. Mit komplex geschriebener Drehung $u$ und $m=\beta^2/(1-r u^2)=p+iq$ gilt

$$
S=\begin{pmatrix}q&p\\p&-q\end{pmatrix},
\quad S^2=dI,\quad d=|m|^2\le1,\quad
S=\beta^2 J+r U^T S U .
$$

Die erste Formel folgt aus $\operatorname{Im}(m(x_1+i x_2)^2)$. Die letzte folgt durch Abtrennen des ersten Summanden. Setze $g=x^TSx$.

**Satz.** Für $-1<t<1$ gilt bei jeder zulässigen Zufuhr

$$
E+B+tD \ \ge\ F(t)=
\frac{(1-t^2)(E+t g)}{1-t^2 d}.
$$

Für jedes solche $t$ gibt es einen expliziten Gleichheitsfall. Bei gleichem Anfangspaar ist sein Eingang eindeutig.

**Beweis.** Setze $h=(I-tS)^{-1}x=(x+tSx)/(1-t^2d)$ und $y_*=(I-tJ)Th$, wobei $J$ auf jedem Ausgabepaar wirkt. Dann $T^*y_*=x$ und $(I+tJ)y_*=(1-t^2)Th$. Der gemischte Term im gewichteten Quadrat von $y=y_*+(y-y_*)$ verschwindet. Es bleibt die exakte Identität

$$
E+B+tD-F(t)=\langle y-y_*,(I+tJ)(y-y_*)\rangle
\ge (1-|t|)\|y-y_*\|^2 .
$$

Aus dem ersten Zustand und dem Ausgang rekonstruiert $a w_j=y_j-\beta x_j$ jeden Eingang. Für die tatsächliche Realisierung setze $h_j=a^jU^j h$ und bereite vorab

$$
x_j=(I-tS)h_j,\qquad
w_j=\frac{t\beta}{a}(S-J)h_j .
$$

Einsetzen liefert $y_j=\beta(I-tJ)h_j$. Für die nächste Bank verwendet man $U S=\beta^2 U J+a^2 S U$. Damit folgt $x_{j+1}=(I-tS)h_{j+1}$. Die Eingangsfolge wird aus endlich vielen benannten Skalaren durch Rekursion gewonnen. Für die tatsächlichen Kosten und den signierten Abstand gilt

$$
B_t=t^2(1-d)\|h\|^2,\qquad
D_t=(1+t^2)h^TSh-2t\|h\|^2,\qquad
\sum_{j\ge n}\|w_j\|^2=r^n B_t .
$$

Zur Herleitung subtrahiert man $\|(I-tS)h\|^2$ von $\|(I-tJ)Th\|^2$. Die gleiche Rechnung ab $n$ hat Startparameter $h_n$. Die geometrische Restformel gibt den Modul für StreamSynthesis. Für diese Konstruktion braucht man keine Auswahl einer beliebigen Folge von Repräsentanten. Bei $\beta=0$ oder $a=0$ wäre die vorliegende Rechnung nicht anwendbar.

### Wie man damit einen Gleichstand lokalisiert

$F'(t)=D_t$ folgt durch Differenzieren von $F$ oder aus der verschwindenden Kreuzpaarung. Für $d<1$ und $E>0$ ist $D_t$ streng fallend. Differenziere die gewichtete Orthogonalität gegen den Kern von $T^*$. Man erhält $D'_t=-2\langle y_*',(I+tJ)y_*'\rangle$. Falls $y_*'=0$, läge $Jy_*$ in der Bildfläche von $T$, weil $(I+tJ)y_*'+Jy_*=(1-t^2)Th'-2tTh$. Dann läge auch $y_*$ darin. Wegen $T^*y_*=x$ folgte $y_*=Tx$ und $\|Sx\|^2=E$, ein Widerspruch. Bei $t=\pm1$ ist der Grenzausgang jeweils ganz in der entgegengesetzten Achse und hat positive Norm. Es gibt somit genau eine Nullstelle $t_0$ im Innern. Bei $g>0$ ist sie positiv. Für $D\le0$ folgt $B\ge F(t_0)-E=B_{t_0}$, erreicht am Gleichstand. Bei $g<0$ vertauscht man die Achsen. Für $g=0$ genügt der leere Eingang. Der Fall $d=1$ geht in die Stützgleichung ein, aber nicht in diesen Eindeutigkeitsbeweis.

Gleichwertig löst man im Intervall $(-1,1)$

$$
g-2E(1-d)t+g(d-3)t^2+gdt^4=0.
$$

Das Nullstellenargument ist reelle Analysis. Die Ungleichung für jedes vorgegebene rationale $t$ benötigt weder die Nullstellensuche noch die Entscheidung $g=0$.

## Der benachbarte Drehtakt hat eine Grenze bei einem Achtel

Für $x=(1,0)$ und die Orientierung aus [AdjacentBeat](../terminal_energy/AdjacentBeat.md) gilt $m\to(4+2i)/5$. Das ist die explizite Wahl des Verhältnisses benachbarter Rotoren. Daher $g\to2/5$, $d\to4/5$. Bei $t=1/2$ folgt

$$
B+\tfrac12D\ \ge\ \tfrac18+o(1).
$$

Für jede Familie mit $\limsup B<1/8$ bleibt also $\liminf D\ge1/4-2\limsup B>0$. Die Zahl $1/8$ ist scharf. Im Grenzproblem ist $h=(3/2,1/2)$, $\|h\|^2=5/2$, $B_{1/2}=1/8$, $D_{1/2}=0$. Bei jeder hinreichend großen endlichen Arität liefern die jeweiligen $S$ und $t_0$ einen **exakten** Gleichstand. Die Nullstellen konvergieren gegen $1/2$, weil die streng fallenden Funktionen an jedem festen Paar benachbarter Testwerte mit entgegengesetztem Vorzeichen konvergieren. Somit konvergieren ihre Kosten gegen $1/8$. Unter jeder festen Obergrenze größer als $1/8$ bewirkt ein genügend nahe rechts von $1/2$ liegendes festes $t$ für alle großen Aritäten einen negativen Abstand. Am Grenzwert selbst ist kein exakter endlicher Beschluss behauptet.

Für ein Fenster $N$ hat die Gleichheitskonstruktion nach $N$ höchstens $(1+|t|)^2r^N\|h\|^2$ verbleibende Ausgabeenergie. Bei $r^N\to0$ gelten die gleichen Grenzwerte. Allgemeine veränderliche Zuläufe sind nicht automatisch bis zum Messfenster verbraucht. Die universelle Untergrenze für den terminalen Abstand verwendet kein gemeinsames endliches Messfenster. Für einen konkreten endlichen Versuch gilt die Ungleichung mit dem aus seinem $m$ berechneten $F(t)$. Sie kann auch nach einer gemeinsamen Vorgeschichte mit der aktuellen Bank und dem noch möglichen Zulauf neu angesetzt werden. Der bereits gespeicherte Vorsprung wird dann addiert.

Die Schärfe betrifft die Robustheit eines Vorzeichens. Sie beweist weder einen leeren Gegenkanal noch einen Einzelklick.

### Direkte Gegenrechnung

Der Abschnitt adjacentSample in [Checks.mjs.txt](Checks.mjs.txt) konstruiert die endlichen Rotoren aus beiden Aritäten, lädt die aus $h_j$ berechneten Folgepaare und schreibt die ursprüngliche zweidimensionale Kollision bis $r^N\le e^{-38}$ fort. Die tatsächlichen Einzelenergien und Differenzen werden addiert. Daneben wird ein einziger fester negativer Achsenimpuls mit Energie $2/5$ simuliert. Bei $P=512$ und $N=623804$ ergibt sich in doppelter Genauigkeit

| $t$ | Eingangsenergie | Registerdifferenz |
|---:|---:|---:|
| 0,49 | 0,116191 | +0,017775 |
| 0,50 | 0,124632 | +0,000724 |
| 0,51 | 0,133659 | −0,017150 |

Der feste Impuls ergibt $+0{,}003703$. Die kleinen positiven Werte in den beiden Grenzgleichstandsversuchen sind bei endlichem $P$ zulässig. Der mittlere Versuch verwendet $t=1/2$. Für die exakte endliche Nullstelle müsste man $t$ an dieses $P$ anpassen. Der Abbruchwert begrenzt den geometrischen Faktor der Theorie. Er ist keine garantierte Schranke für Gleitkommafehler.
