# Zwei positive Bandmoden und die Sperre eines elastischen Rückstoßes

**Paper H mit Anschlüssen an C, D1, D2 und F.** Im gewählten gegenläufigen Ω-Transport sperren drei gemeinsame Erhaltungsforderungen bei zwei verschiedenen festen Breiten jede Änderung von Bandimpuls, Strom und Vergleichstakt. Die Additivität der positiven Spektralenergie braucht dafür keine eigene Erhaltungsannahme. Sie folgt bereits aus den drei Forderungen.

## Voraussetzungen und Schluss

[BandLock.lean](../src/BandLock.lean) importiert [ModeClock.lean](https://github.com/antaris82/CNNA-Research/blob/235c9a075c4602eaad3b126342eb8f07ffc0bbc3/knowledge/reports/PAPER_H/relational_motion/src/ModeClock.lean). Gearbeitet wird mit den nativen skalaren Werten `TreeR QStar` und reellen Paaren `r173RotationCoord`. In den Formeln bezeichnet die komplexe Schreibweise die dortige Paarmultiplikation. Die Buchstaben $b,c$ sind die beiden Baumparameter mit den operativen Breiten $P_b=b+2$, $P_c=c+2$. Der Übergang erhält diese Parameter für die jeweiligen Kanalmarkierungen.

Für jede der vier ein- und auslaufenden Moden sei $q$ ein Einheitspaar. Setze

$$
z=a_b q=x+i p,\qquad a_b=\mathrm{cl104A}(b),\qquad m_b=-\mathrm{cl104Beta}(b).
$$

Die Bedingung `onBand` fordert $E>0$ und $E^2=p^2+m_b^2$. Wegen $a_b^2+m_b^2=1$ ist das Zeitpaar $w=x+iE$ normiert. In der üblichen Darstellung gilt $q=e^{ik}$ und $w=e^{i\omega}$ mit $0<\omega<\pi$. Diese Winkeldarstellung wird für die Lean-Sätze nicht benötigt.

Der Satz `native_lock` hat drei Erhaltungsannahmen. Striche bezeichnen die beiden auslaufenden Moden.

$$
q_1 q_2=q'_1 q'_2,\qquad
w_1 w_2=w'_1 w'_2,\qquad
p_1+p_2=p'_1+p'_2.
$$

Die ersten beiden Gleichungen erhalten die Summen der Raum- und Zeitphasen modulo $2\pi$. Die dritte erhält die Summe der spektralen Impulse $p_i=a_i\sin k_i$. Bei $b\ne c$ folgt

$$
q_1=q'_1,\quad q_2=q'_2,\quad E_1=E'_1,\quad E_2=E'_2.
$$

Für normierte reelle Eigenmoden folgt in `clock_lock` außerdem für jeden markierten Kanal einzeln

$$
J'=J,\qquad T'=T,\qquad J=u^2-v^2,\qquad T=2uv,
$$

denn aus dem Eigenproblem folgen $EJ=p$ und $ET=m$. Die Anzeigen beziehen sich auf das rephasierte Amplitudenpaar $(u,v)$ aus ModeClock. Der Satz behauptet keine Gleichheit aller Phasen oder aller inneren Zustände.

Für beliebige feste Breiten liefert `exchange_requires_equal_width` die konstruktive Implikation

$$
q_1\ne q'_1\quad\Longrightarrow\quad
b=c,\qquad (q'_1,E'_1)=(q_2,E_2),\quad(q'_2,E'_2)=(q_1,E_1).
$$

Daraus ergibt sich in `additive_lock` die Erhaltung jeder reellwertigen Summe $F(b,q_1,E_1)+F(c,q_2,E_2)$ für dasselbe $F$ auf beiden Kanälen. Insbesondere beweist `energy_sum` die Erhaltung von $E_1+E_2$. Für die Gleichheit nativer reeller Werte wird deren Stabilität unter doppelter Negation benutzt. Eine Entscheidbarkeit der Gleichheit zweier beliebiger reeller Phasen wird nicht beansprucht.

## Warum der Schluss funktioniert

Schreibe $x,y$ für die Realteile der beiden eingehenden Raumvektoren, $X,Y$ für die ausgehenden. Sei $R$ das gemeinsame Produkt $z_1z_2=z'_1z'_2$. Aus den unveränderten Normquadraten und der Summe der Imaginärteile folgt

$$
(x-y)^2+(p_1+p_2)^2=|z_1|^2+|z_2|^2-2\Re R,
\qquad (x-y)^2=(X-Y)^2.
$$

Der entscheidende zweite Schritt ist `time_balance`. Das erhaltene Zeitprodukt und die Normierung liefern auch $w'_1\bar w_2=w_1\bar w'_2$. Aus den Imaginärteilen beider Produktgleichungen ergibt sich

$$
(X-x)(E'_2+E_2)+(Y-y)(E'_1+E_1)=0.
$$

Bei gleichen Änderungen $X-x=Y-y$ müssen somit beide null sein. Tauscht man die Rollen der Eingangsmoden, gilt dieselbe Folgerung für $X-y=Y-x$. Das reicht für den Beweis von $x+y=X+Y$ ohne Entscheidung zwischen zwei möglichen Vorzeichen. Denn wären die Summen verschieden, wäre der erste Fall ausgeschlossen. Die faktorisierte Differenz der Quadrate erzwingt dann den vertauschten Fall, der ebenfalls der angenommenen Verschiedenheit widerspricht.

Damit sind die komplexe Summe $S=z_1+z_2$ und das Produkt $R$ fest. Die Sätze `weighted_re` und `weighted_im` zerlegen die zusätzliche Identität

$$
R\bar S=|z_2|^2 z_1+|z_1|^2 z_2.
$$

Bei unterschiedlichen Normquadraten bestimmen diese beiden linearen Summen jeden Raumvektor einzeln. Ohne Trennungsannahme liefert `roots` direkt $(z_1-z'_1)(z_1-z'_2)=0$. Unter der Hypothese, dass sich der erste Kanal ändert, folgt durch Kürzen die Vertauschung. Dies benötigt keine Auswahl eines Nullfaktors ohne weitere Information.

## Woher die Trennung der beiden Breiten kommt

`survival_injective` beweist, dass $b\mapsto a_b^2$ injektiv ist. Die native Positivität von $a_b$ kommt aus `native_outlet_amplitude_pos`. Setze $t=1/P_b$, $u=1/P_c$. Im rationalen Teil gilt $0<t,u\le 1/2$. Für $L(t)=t^2(1-t)$ ist

$$
L(t)-L(u)=(t-u)\big[tu+(t+u)(1-t-u)\big].
$$

Die Klammer ist positiv. Wegen $L(t)<t$ und $L(u)<u$ ist auch $1-L(t)-L(u)>0$. Die Differenz von $L(1-L)$ an beiden Stellen hat daher denselben Nulltest wie $t-u$. Mit $a_b=1-8L(t)(1-L(t))$ folgen die Injektivität der Amplitude und ihres Quadrats bis hin zu den ursprünglichen Baumparametern.

## Wie empfindlich ist die Sperre gegen einen Impulsfehler?

**Analytische Ergänzung außerhalb des Lean-Beweises.** Halte beide Phasenprodukte und die beiden Breiten exakt fest, gestatte aber $P'=P+\delta$ für den Gesamtimpuls $P=p_1+p_2$. In diesem Abschnitt ist $P$ ein Impuls, die Breiten tragen weiterhin die Indizes $b,c$. Schreibe $a_1=a_b$, $a_2=a_c$, $A=X-x$, $B=Y-y$. Aus der positiven Zeitbilanz haben $A$ und $B$ gegensinnige Vorzeichen oder sind beide null. Daher ist $|A+B|\le |A-B|$. Dasselbe Argument für die vertauschten Eingangskanäle gibt $|A+B|\le |(X-y)-(Y-x)|$. Die Multiplikation der beiden Ungleichungen ergibt

$$
|(X+Y)-(x+y)|^2
\le |(X-Y)^2-(x-y)^2|
= |P'^2-P^2|.
$$

Damit gilt für die komplexe Summenänderung

$$
|S'-S|^2\le |P'^2-P^2|+\delta^2
=2\max(|P|,|P'|)\,|\delta|.
$$

Subtraktion der gewichteten Identitäten ergibt
$(a_2^2-a_1^2)(z'_1-z_1)=R\overline{(S'-S)}-a_1^2(S'-S)$.
Wegen $|R|=a_1a_2$ folgt für beide Kanäle bei verschiedenen Breiten

$$
|z'_i-z_i|\le
\frac{a_i}{|a_1-a_2|}
\sqrt{2\max(|P|,|P'|)\,|\delta|}.
$$

Die Schranke gilt für sämtliche Wellenzahlen auf dem positiven Band. Sie erzwingt bei festen verschiedenen Breiten und verschwindendem Impulsfehler auch verschwindende Änderungen der Moden. Für $P=0$ ist die rechte Seite sogar linear in $|\delta|$. Eine vorgegebene Abweichung $|z'_i-z_i|\ge d$ benötigt mindestens $|\delta|\ge d^2(a_1-a_2)^2/[2a_i^2(a_1+a_2)]$. Die Abschätzung ist keine Behauptung über die Erreichbarkeit dieser Untergrenze.

Die Ableitung der Abbildung $p\mapsto(p,m_i)/\sqrt{m_i^2+p^2}$ hat Norm $m_i/(m_i^2+p^2)\le 1/m_i$. Der Abstand des Anzeigenpaars $(J,T)$ ist daher höchstens $|z'_i-z_i|/m_i$. Bei gemeinsamer Verfeinerung gehen beide $a_i$ gegen eins und beide $m_i$ gegen null. Die Vorfaktoren liefern dann keine gleichmäßige Kontrolle. Das lässt einen Grenzprozess mit annähernder spektraler Impulsbilanz offen.
**Bei gleichzeitigen Fehlern der beiden Phasenprodukte.** Setze $\eta=|q'_1q'_2-q_1q_2|$, $\xi=|w'_1w'_2-w_1w_2|$, $G=E_2+E'_2$, $H=E_1+E'_1$. Die Abweichung der gekreuzten Produkte $w'_1\bar w_2$ und $w_1\bar w'_2$ hat ebenfalls Betrag $\xi$, weil die Multiplikation mit $w_2w'_2$ die Differenz in die Differenz der ursprünglichen Produkte überführt. Die beiden Imaginärteilfehler ergeben somit $|AG+BH|\le2\xi$. Aus

$$
(G+H)(A+B)=2(AG+BH)-(G-H)(A-B)
$$

folgt $|A+B|\le |A-B|+4\xi/(G+H)$. Dieselbe Abschätzung gilt für den Vergleich mit vertauschten Eingängen. Das Minimum der beiden rechten Beträge vor dem Fehlerterm ist höchstens die Quadratwurzel ihres Produkts. Dieses Produkt ist höchstens $|P'^2-P^2|+2a_1a_2\eta$. Damit folgt aus der Dreiecksungleichung für die komplexe Summenänderung und dem zusätzlichen Fehler $|R'-R|\,|S'|\le a_1a_2\eta(a_1+a_2)$ in der gewichteten Identität für $j\ne i$

$$
|z'_i-z_i|\le
\frac{a_i}{|a_1-a_2|}
\left(\sqrt{2\max(|P|,|P'|)\,|\delta|+2a_1a_2\eta}
+\frac{4\xi}{G+H}+a_j\eta\right).
$$

Die vier Einzelmoden müssen weiter auf ihrer jeweiligen positiven Schale liegen. Für ausgedehnte Pakete muss die Abweichung der gemessenen Größen von einer solchen Modenbeschreibung eigens kontrolliert werden.

## Reichweite des Ergebnisses

Die Sperre ist ein Test für ein vorgeschlagenes Streugesetz. Sie setzt zwei asymptotische positive Einzelmoden, feste native Parameter und die drei angegebenen Bilanzen voraus. Dass ein konkreter autonomer Kontakt diese Bilanzen erfüllt, muss für ihn separat hergeleitet werden. Ortsabhängigkeit kann die Raumphasensymmetrie brechen. Weitere auslaufende Moden oder ein Geber mit veränderlichem innerem Zustand können Teile der Bilanz tragen. Bei Erhaltung allein der beiden Phasenprodukte kann sich die Summe der spektralen Impulse ändern. Das ist gerade der Prüfpunkt für den Übergang zur langwelligen Näherung.

Eine Verallgemeinerung des Sperrsatzes auf beliebige Ω-Prozesse oder jedes ausgedehnte Paket wäre unzulässig. Selbst bei gleichen asymptotischen Modendaten könnten Phasenverzögerungen oder räumliche Verschiebungen eintreten. Der Ausschluss betrifft einen bleibenden Wechsel der angegebenen Modenanzeigen.

Lean 4.35.0 prüfte die Datei mit Warnungen als Fehler. Der gezielte Kernel-Replay mit `leanchecker` gelang. Für 33 öffentliche Sätze ergab `#print axioms` einmal nur `Quot.sound` und 32-mal `propext` und `Quot.sound`.
