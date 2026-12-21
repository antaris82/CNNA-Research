# Exakte Kontrollen des bilateralen Schritts

Aus dem Wurzelverzeichnis des Prüfpakets läuft `python3 -B tests/joint.py` mit der Python-Standardbibliothek. Geprüft wurde mit Python 3.12.16. Der Lauf zählt 9 817 ausgewertete Testprädikate, teils an denselben Daten. Sie sind Beispiele und Gegenproben. Für die Allgemeinaussagen sind die folgenden Rechnungen entscheidend.

## Geltungsbereich

Die Testgröße ist die Arität \(P\) aus CL104, also \(b+2\) in dessen Lean-Parametrisierung. Das Testmodell nimmt
\[
\lambda=(P-1)/P^3,\quad a=1-8\lambda(1-\lambda),\quad
r=a^2,\quad d=1-r,\quad \beta=-\sqrt d,\quad U=a+i\beta .
\]
Die komplexe Schreibweise kürzt reelle Zweierkoordinaten ab. Alle Zahlen liegen in \(\mathbb Q+\mathbb Q\beta\). Produkte werden mit \(\beta^2=d\) reduziert. Ist \(d\) das Quadrat einer rationalen Zahl, wird die negative Wurzel vorab exakt eingesetzt. Bei \(P=5\) etwa gilt \((a,\beta)=(11753,-10296)/15625\). Für einen Vorzeichentest von \(u+v\beta\) genügen die Vorzeichen von \(u,v\) und bei gleichem Vorzeichen der Vergleich von \(u^2\) mit \(dv^2\).

Die Aritäten sind 2, 3, 4, 5, 7, 16, 31 und 100. Die Zustände enthalten anfangs auch belegte Ein- und Ausgänge. Die endlichen Träger in den Tests sind exakte Zustände des bilateralen Registers. Es gibt keine numerische Abschneidegrenze. Der Code prüft die expliziten Gleichungen, die Einbettung des Registers in die Ω-Energiemoden bedarf einer eigenen Begründung.

## Warum der Außenraum zählt

Das Paar \((az-\beta w_0,\beta z+a w_0)\) entsteht durch eine orthogonale Drehung. Auf der ersten Komponente folgt die Drehung \(U\). Der Rest wird zu \(w'_{j+1}=w_j\) für \(j\ne0\) verschoben. Der neue Eintrag ist \(w'_1=\beta z+a w_0\). Die Umkehrung liest zuerst \(t=\bar U z'\), dann \(z=at+\beta w'_1\), \(w_0=aw'_1-\beta t\). Die übrigen Plätze laufen zurück. Der Test prüft beide Verkettungsrichtungen, Energie und gegenseitige Skalarprodukte.

Die Gegenprobe vertauscht nach jedem Schritt die Plätze \(0\) und \(D\), mit \(D=1,2,3,5,9\). Das feste Gesamtgesetz bleibt eine umkehrbare Isometrie. Bei leerem Anfangsregister unterscheiden sich die aktiven Bahnen bis einschließlich Schritt \(D\) überhaupt nicht. Dann ist der erste Impuls \(\beta z_0\) am Eingang. Daher gilt exakt
\[
z^{\rm Rückkehr}_{D+1}-z^{\rm offen}_{D+1}=-\beta^2 U z_0 .
\]
Ein endlicher beobachteter Verlauf kann somit auch bei festem, energieerhaltendem Gesamtgesetz die Rückkehrfreiheit für alle Zeiten nicht belegen. Die Gegenprobe ändert die Verschaltung des Außenraums. Beim gleichen Gesetz erzeugt ein anfangs belegter Platz \(-D\) ebenfalls eine erst nach \(D\) Schritten wirksame Änderung des Eingangs.

## Schwächster Kanal nach zwei Schritten

Für leere Register und getrennt summierte Kopien \(z_i\) sind die Impulse \(\beta a^k U^k z_i\). Die beiden Ausleseenergien pro Impuls \(x+iy\) sind \((x+y)^2/2\) und \((x-y)^2/2\). Setze
\[
E=\sum_i|z_i|^2,\quad S=\sum_i z_i^2,\quad
W=\sum_{i<j}\det(z_i,z_j)^2,\quad F=1-r^N,\quad
H=d\sum_{k=0}^{N-1}(rU^2)^k .
\]
Das Skript vergleicht die direkt aus dem Speicher summierten Werte mit der geschlossenen geometrischen Formel für \(H\). Die interne Gram-Matrix des aktiven Teils erhält den Faktor \(r^N\), jene des Gesamtzustands bleibt erhalten. Aus \(E^2-|S|^2=4W\), \(L+R=EF\), \(L-R=\operatorname{Im}(SH)\) ergibt sich
\[
4LR=E^2(F^2-|H|^2)+4W|H|^2+\operatorname{Re}(SH)^2 .
\]
Schreibt man \(U=e^{i\theta}\), folgt durch Ausmultiplizieren
\[
F^2-|H|^2=4d^2\sum_{0\le j<k<N}r^{j+k}\sin^2((k-j)\theta).
\]
Für \(N=2\) ergibt sich \(4rd^3\), denn \(\sin^2\theta=d\). Wegen \(\max(L_2,R_2)\le E d(1+r)\) und der Summation nichtnegativer Energien gilt für jedes \(E>0\) und jedes \(N\ge2\)
\[
\boxed{\min(L_N,R_N)\ge E\frac{r d^2}{1+r}>0.}
\]
Diese einfache Schranke verwendet nur den ersten und zweiten Impuls. Sie gilt für feste Achsen und geschützte, additiv gelesene Einträge. Sie ist nicht gleichmäßig positiv für \(P\to\infty\). Für jeweils eine Kopie mit \(z=1+i\) ist rechts im ersten Schritt die Energie exakt null, im zweiten positiv. Die Eigenschaft, dass beide Summen Energie tragen, enthält keine Aussage darüber, welche Anzeigen eine Schwelle überschreiten oder was ein Einzelereignis auszeichnet.

## Scharfe Fehlerschranke für unbeobachtete Eingänge

Schreibe \(b_k=w_{-k}(0)\) für die noch ankommenden Impulse und \(o_k=\beta z_k+a b_k\) für die neu emittierten. Vorhandene alte Ausgangseinträge werden hier nicht mitgezählt. Nach einem gemeinsamen Verlauf der Länge \(D\) sei \(B=\sum_{j=0}^{M-1}|\delta b_{D+j}|^2\) mit \(M\ge1\). Dann
\[
\delta z_{D+M}=-\beta\sum_{j=0}^{M-1}a^{M-1-j}U^{M-j}\delta b_{D+j},\qquad
|\delta z_{D+M}|\le\sqrt{(1-r^M)B}.
\]
Die Cauchy-Schwarz-Schranke ist scharf. Für \(\delta b_{D+j}=-\beta a^{M-1-j}\bar U^{M-j}h\) kommt exakt \((1-r^M)h\) an, mit Aufwand \((1-r^M)|h|^2\). Im Vergleich zur sauberen Quelle der Anfangsenergie \(E\) ist folglich
\[
B_{\rm aus}=\frac{r^{D+M}E}{1-r^M}
\]
der Mindestaufwand für die vollständige Auslöschung der aktiven Amplitude an diesem Termin. Vorzeichenwechsel desselben Eingangspakets verdoppelt stattdessen die saubere Amplitude. Bei \(M=O(P)\) verschwindet die Störung für begrenztes Budget im Limes. Bei \(M/P^2\to\tau>0\) geht die scharfe Verstärkung gegen \(\sqrt{1-e^{-16\tau}}\), denn \(P^2(1-r)\to16\). Die Referenzzeit macht für die Zulässigkeit der Reduktion einen messbaren Unterschied im Modell.

## Vollständiger Verlauf mit endlicher Eingangsenergie

Für den Rest sei \(E=|z_0|^2>0\), \(B=\sum_{k\ge0}|b_k|^2<\infty\). Jetzt ist \(B\) das absolute Eingangsbudget. Der aktive Teil geht gegen null. Dazu trennt man einen beliebig spät gewählten Index \(D\) ab. Die bis dahin aufgelaufene Amplitude fällt wie \(a^{n-D}\), der Rest ist nach der eben bewiesenen Schranke höchstens \((\sum_{k\ge D}|b_k|^2)^{1/2}\). Die Energiebilanz liefert \(\|o\|^2=E+B\).

Setze \((Tx)_k=\beta a^k U^k x\), eine reelle Isometrie. Aus
\[
z_{k+1}=U(z_k-\beta o_k)/a
\]
folgt durch Rückwärtseinsetzen \(T^*o=z_0\). Umgekehrt lässt sich jede quadratsummierbare Folge \(o\) mit dieser Bedingung durch Eingänge realisieren. Man setzt \(z_k=\beta\sum_{j\ge k}a^{j-k}\bar U^{j-k}o_j\), \(b_k=(o_k-\beta z_k)/a\). Dann ist \(|z_k|\le(\sum_{j\ge k}|o_j|^2)^{1/2}\), und die bilaterale Bilanz ergibt die endliche Eingangsenergie. Diese Existenzrechnung auf \(\ell^2\) ist von der finiten exakten Python-Prüfung zu unterscheiden. Ein konstruktiver Grenzalgorithmus braucht eine Restschranke der Eingangsdaten.

Seien \(P_+,P_-\) die orthogonalen Projektionen jeder Stufe auf die Achsen \((1,1),(1,-1)\). Die Eigenwerte von \(T^*P_+T\) sind \((1\pm |H_\infty|)/2\). Dies folgt, weil auf dem Einheitskreis die Plus-Energie \((1+\operatorname{Im}(x^2H_\infty))/2\) beide Extremwerte annimmt. Für \(P_-\) gilt dieselbe Eigenwertmenge. Mit \(|1-rU^2|^2=d(1+3r)\) folgt für den größeren Eigenwert
\[
\Lambda=\frac12\left(1+\sqrt{\frac{1-r}{1+3r}}\right)<1.
\]
Schreibe \(x=z_0/\sqrt E\), \(q=\|P_+Tx\|^2\), \(v=P_-Tx/\sqrt{1-q}\). Aus \(o=\sqrt E Tx+u\), \(u\perp\mathrm{ran}(T)\), \(\|u\|=\sqrt B\) und \(\|v-\sqrt{1-q}Tx\|=\sqrt q\) bekommt man
\[
\sqrt R=\|P_-o\|\ge\langle v,o\rangle\ge
\sqrt{(1-q)E}-\sqrt{qB}.
\]
Vertauschen der Achsen und \(q\le\Lambda\) ergeben die orientierungsunabhängige Schranke
\[
\boxed{\min(L,R)\ge\left(\sqrt{(1-\Lambda)E}-\sqrt{\Lambda B}\right)_+^2.}
\]
Sie ist im ungünstigsten Fall scharf. Wähle \(x\) als Eigenvektor des größeren Plus-Eigenwerts und
\(u=-\sqrt{B/q}(v-\sqrt{1-q}Tx)\). Durch die Eigenvektoreigenschaft ist \(T^*u=0\), und bis zum ersten Erreichen von null ist die Schranke eine Gleichheit. Höhere Budgets lassen sich bei Bedarf im unendlichdimensionalen Raum der reinen Plus-Folgen mit \(T^*u_{\rm extra}=0\) orthogonal zur bisherigen Ausgabe ergänzen.

Für vollständige Exklusivität ist daher \(B/E\ge(1-\Lambda)/\Lambda\) nötig. Diese Schwelle strebt gegen eins. Sie ist eine Mindestanforderung an eine gezielte kohärente Präparation und erzwingt bei Überschreiten kein Ereignis. Für eine vorgegebene Anfangsrichtung gibt es die genauere Formel im nächsten Abschnitt.

## Zwei entgegengesetzte exklusive Verläufe bei derselben aktiven Präparation

### Endliches Fenster und minimale Kosten

Verlange \(z_M=0\) und ab Stufe \(M\) leere Eingänge. Für \(k<M\) sei \(o_k=e s_k\) mit Einheitsvektor \(e\). Dann muss
\[
z_0=C s,\qquad C_k=\beta a^k\bar U^k e,\qquad A_e=CC^\top
\]
gelten. Bei \(M\ge2\) sind die ersten beiden Spalten unabhängig. Die Eigenwerte von \(A_e\) sind \((F\pm|H|)/2\), mit \(N=M\). Unter allen Lösungen hat \(s=C^\top A_e^{-1}z_0\) die kleinste Norm, denn es ist orthogonal zum Kern. Damit ist das kleinste Eingangsbudget für genau diesen Kanal und diese Entleerungszeit
\[
B_e=z_0^\top A_e^{-1}z_0-E.
\]
Für die vollständige Zukunft ersetzt man \(A_e\) durch \(T^*P_e T\). Im Grenzfall \(M/P^2\to\tau>0\) verschwinden die Momente bei fester Achse wegen \(|H|\le2\sqrt{d/(1+3r)}\). Der relative Mindestaufwand hat dann den Grenzwert \(2/(1-e^{-16\tau})-1\). Bei \(M/P^2\to\infty\) ist er eins.

### Identische Energieabgabe in jedem Schritt

Wähle nun \(e_+=(1,1)/\sqrt2\), \(e_-=(1,-1)/\sqrt2=-Je_+\) mit \(Jx=ix\). Für gerades \(M\ge4\) teile die Spalten von \(C\) für \(e_+\) in gerade und ungerade auf. Jedes dieser Spaltenpaare spannt die Ebene auf, da \(\sin(2\theta)=2a\beta\ne0\). Löse
\[
\sum_{k\ \mathrm{gerade}} C_k s_k=(z_0+Jz_0)/2,\qquad
\sum_{k\ \mathrm{ungerade}} C_k s_k=(z_0-Jz_0)/2 .
\]
So liefern \(o_k^+=e_+s_k\) und \(o_k^-=e_-(-1)^k s_k\) beide dieselbe Anfangsamplitude, weil \(-J(Jz_0)=z_0\). Die Energie in jedem Ausgabetakt ist gleich. Die beiden Gesamtbudgets sind daher ebenfalls gleich. Die Ausgaben liegen dauerhaft auf entgegengesetzten Achsen. Zum Rechnen mit rationalen Paaren verwendet das Skript die unnormierten Richtungen und skaliert die Koeffizienten entsprechend.

Für die energieärmste Wahl innerhalb jeder Teilfolge bleiben auch die Grenzkosten aus dem vorigen Abschnitt erhalten. Die geraden und ungeraden Gram-Matrizen haben Spuren \(F/(1+r)\), \(rF/(1+r)\). Die zugehörigen komplexen Momente haben Beträge \(|H/(1+rU^2)|\), \(|rU^2 H/(1+rU^2)|\). Bei positiver langsamer Grenzzeit streben beide Matrizen gegen \((1-e^{-16\tau})I/4\). Die quadratischen Normen der beiden Zielvektoren addieren sich zu \(E\). Der Gesamtaufwand für die Ausgänge strebt daher gegen \(2E/(1-e^{-16\tau})\).

### Sogar identische Eingangs- und Quellenenergien bei einer speziellen Präparation

Setze \(z_0=(1,0)\). Die ersten Ausgänge seien \(o_0^\pm=(1,\pm1)/(2\beta)\). Die Eingänge \((o_0^\pm-\beta z_0)/a\) sind Spiegelungen. Danach gilt
\[
z_1^+=U(1,-1)/(2a),\qquad z_1^-=Jz_1^+ .
\]
Löse für die Plus-Bahn die Entleerung auf der Plus-Achse in zwei weiteren Schritten. Für die Minus-Bahn drehe ab jetzt beide Eingänge und Ausgänge um \(J\). Dies funktioniert, da der Schritt mit \(J\) kommutiert und \(J\) die Plus-Achse auf die Minus-Achse abbildet. Schon nach drei Schritten sind die Quellen leer. Alle drei Energiekurven stimmen einzeln und exakt überein. Das Eingangsbudget dieser kurzen Konstruktion wächst mit der Arität, wie bereits der erste Impuls zeigt.

Das Skript prüft 80 Paare solcher entgegengesetzten Verläufe, davon acht mit gleichen Eingangs- und Quellenenergien in jedem Schritt. Die Präparationen unterscheiden sich in den Komponenten und Phasen des Außenraums. Diese Beispiele beweisen die Unzulänglichkeit eines ausschließlich auf Energiekurven gestützten Auswahlgesetzes in diesem Modell. Sie erklären weder, welche Außenraumkorrelationen natürlich entstehen, noch deren statistische Häufigkeiten.
