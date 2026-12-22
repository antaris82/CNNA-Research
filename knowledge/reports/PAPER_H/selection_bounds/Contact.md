# Richtungsgewichte, stetige Kontakte und Rückstoß

CL-296, mit Bezug zu den Auslesungen von CL-299. Analytische Fortsetzung der ChatGPT-Quellen [Elastic](../autonomous_collision/analysis/elastic.md) und [OmegaLift](../autonomous_collision/analysis/lift.md) auf c163b19e. Die bestehenden vier Portkoordinaten bezeichnen Amplituden, keine Teilchenbahnen. Die zusätzlichen Koordinaten und die unten angegebene Kopplungsfunktion sind Modellentscheidungen.

## Vier Amplituden erzwingen eine globale Einschränkung

Schreibe $r=(A,C)$, $l=(B,D)$, $U=\|r\|^2$, $V=\|l\|^2$. Bei $UV>0$ seien $p=A^2/U$, $q=B^2/V$. Erhalte beide Richtungssummen und die beiden individuellen Produkte der Energien, also $A^2B^2$ und $C^2D^2$. Dann sind $p'q'=pq$ und $(1-p')(1-q')=(1-p)(1-q)$. Die beiden ausgehenden Anteile sind die beiden Wurzeln der ursprünglichen quadratischen Gleichung.

**Verschärfung.** Ist die Regel auf dem ganzen vierdimensionalen Raum stetig, kann sie nirgends einen nichttrivialen Austausch der Richtungsgewichte ausführen. Die Nichtdurchdringungsforderung des bisherigen Gegenbeispiels wird hierzu nicht benötigt.

Angenommen, bei $p\ne q$ wird ausgetauscht. Auf dem Strahl $(t r,l)$ mit $t>0$ ändern sich die beiden Wurzeln nicht. Wegen Stetigkeit muss die Wahl auf dem ganzen Strahl gleich bleiben. Auch eine kleine Variation der Richtung von $r$ erzwingt in einer offenen Umgebung denselben Zweig, da der Abstand der Wurzeln positiv bleibt. Wähle eine solche Richtung mit anderem $p$. Für $t\to0$ nähern sich beide Eingaben demselben Punkt $(0,l)$, doch die linke Energie der ersten Markierung hat verschiedene Grenzwerte $Vp$. Widerspruch. Bei $p=q$ gibt es ohnehin keine Gewichtsänderung. Die Achsen folgen durch Stetigkeit. Diese Aussage lässt Vorzeichenänderungen und Dynamiken mit geänderten Bilanzen zu.

## Unvermeidlicher Fehler beim stetigen Zweigwechsel

Verlange weiterhin exakte Richtungssummen. Für feste $p,q$ sei ein stetiger Pfad von $(p,q)$ zu $(q,p)$ gegeben. Unterwegs ist $p'=q'=s$. Ist $s\ge(p+q)/2$, überschreitet $s^2$ das Produkt $pq$ um mindestens $(p-q)^2/4$. Im anderen Fall gilt die gleiche Aussage für $(1-s)^2$ und $(1-p)(1-q)$. Der maximale absolute Fehler der **durch $UV$ geteilten** Produkte entlang des Pfads ist also mindestens $(p-q)^2/4$.

Die lineare Interpolation der Anteile mit Gewicht $\theta\in[0,1]$ erreicht diese Schranke. Beide Fehler betragen genau $\theta(1-\theta)(p-q)^2$. Auf reinen Gewichten geht dabei in der Mitte die Zuordnung der Eingabeanteile verloren. Die nächste Konstruktion erhält die Rückwärtsinformation im Zustand.

## Acht Amplituden und eine globale Involution

Ergänze jede Richtung um ein weiteres orthogonales Paar derselben beiden Markierungen. Jetzt liegen $r=(r_0,r_1)$ und $l=(l_0,l_1)$ in $\mathbb R^4$, jedes Teilpaar enthält beide Markierungen. $U,V$ beziehen sich auf alle vier Einträge der jeweiligen Richtung. Die acht Koordinaten können die rechten und linken Moden an vier verschiedenen Adressen aus [OmegaCellTreeN](../relational_motion/src/OmegaCellTreeN.lean) sein. Der orthogonale Rest bleibt unverändert. Damit benötigt die Rechnung keine Verdoppelung des gesamten Ω-Trägers. Eine autonome Wahl dieser Adressen ist offen.

Setze $J(x_0,x_1)=(-x_1,x_0)$ und $D(x_0,x_1)=(x_0,-x_1)$. Zunächst wird in beiden Richtungen $D$ ausgeführt. Die folgenden Formeln verwenden die danach vorliegenden $r,l$. Für $U+V>0$ wähle

$$
w=\langle r,Jl\rangle,\quad b=UV-w^2,\quad
k=\frac{4}{\max(U+V,4\sqrt{UV})},\quad
c=\frac{1-k^2b}{1+k^2b},\quad s=\frac{2k}{1+k^2b}.
$$

Wegen Cauchy ist $b\ge0$. Definiere die zweite Operation $\Phi$ durch

$$
R=(c-sw)r+sU Jl,\qquad L=(c+sw)l+sV Jr.
$$

Der vollständige Schritt ist $G=\Phi D$ mit gleichzeitigem $D$ auf beiden Richtungen. Bei $U=V=0$ setze ihn auf null.

1. Es gilt $c^2+s^2b=1$. Durch Ausmultiplizieren mit $J^T=-J$, $J^2=-I$ erhält man $\|R\|^2=U$, $\|L\|^2=V$ und $\langle R,JL\rangle=w$. Im letzten Ausdruck ist der gemischte quadratische Beitrag $-s^2UVw$. Damit bleiben alle Koeffizienten von $\Phi$ beim Übergang zu ihrem Bild bestimmt.
2. Für den Operator $X(r,l)=(U Jl-wr,V Jr+wl)$ bei festgehaltenen Koeffizienten gilt $X^2=-bI$. Somit ist $\Phi^{-1}=cI-sX$. Die Spiegelung $D$ kehrt $w$ um und antikommutiert mit $J$. Daher $D\Phi D=\Phi^{-1}$ und $G^2=I$, auch bei bereits belegtem Zusatzregister.
3. Für jede einzelne Markierung $i$ betrachte den Vektor ihrer beiden Kopien in jeder Richtung. Der innere Ausdruck $R_i\cdot L_i$ ergibt $[(c-sw)(c+sw)+s^2UV]r_i\cdot l_i=r_i\cdot l_i$. Die beiden Kreuzprodukte eines Vektors mit seiner Vierteldrehung verschwinden getrennt. Auch $D$ erhält diese signierten Paarungen. Die Produkte der **summierten Energien** sind andere Größen.
4. Bei einer leeren Richtung ist $\Phi$ die Identität. Die Formeln sind überall außerhalb des gemeinsamen Nullpunkts stetig, dort folgt Stetigkeit direkt aus der Normerhaltung. Es wird keine Isometrie zwischen verschiedenen Anfangszuständen behauptet.

### Leeres Zusatzregister

Dann $w=0$ und $\theta=s^2UV$. Für $UV>0$ erhält man im ersten Register $c(r_0,l_0)$ und im zweiten $\sqrt\theta(\sqrt{U/V}\,l_0,\sqrt{V/U}\,r_0)$. Addiert man die Gewichte gleicher Markierungen über beide Register, entsteht genau die obige scharfe Interpolation. Für $4\sqrt{UV}\ge U+V$ ist $\theta=1$, in Richtung der beiden Achsen geht $\theta$ gegen null. Damit ist der Austausch innerhalb eines ausgesuchten Bereichs exakt. Die Konstante 4 bestimmt dessen Breite und ist beispielhaft gewählt. Bei $\theta=1$ liegt das Ergebnis im Zusatzregister, dessen Kennzeichnung für die Umkehrung wichtig bleibt.

## Rückstoß und Ablesung

Starte mit $A=B$, $a=A^2>0$, $U>V>0$ und leerem Zusatzregister. Bei hartem Austausch sind Zunahme und Strom des Ziels

$$
K=\frac{a(U-V)^2}{UV},\qquad P=\frac{a(U-V)(U+V)}{UV}.
$$

Für die stetige Regel erhält das Ziel $\theta K$ und $\theta P$. Der Geber kehrt seine Stromrichtung genau dann um, wenn $\theta>UV/[a(U+V)]$. Der Schwellenwert ist kleiner als eins genau für $C^2D^2<a^2$. Beispiel $(A,B,C,D)=(7,7,7,1)$ ergibt $U=98,V=50$, $\theta=1$ und den Geberstrom $-576/25$.

Schreibe $E_0=2a$, $E'=E_0+\theta K$, $v=\theta P/E'$ und $T=2R_1\cdot L_1/E'$ für die erste Markierung, hier mit den beiden Kopien zusammengefasst. Dann

$$
T=E_0/E',\qquad E'^2(1-v^2-T^2)=2E_0 K\theta(1-\theta).
$$

Dies folgt aus $P^2=K^2+2E_0K$. Die positive Abweichung im Übergang ist bei echtem Transfer unvermeidbar für diese Ablesung. Das Resultat trennt die signierte Interferenzmessung vom Produkt der Richtungsenergien. Es liefert eine kontinuierliche Portablesung, keinen periodisch fortlaufenden Uhrzeiger, kein normiertes Zeitmaß und keine frei gebundene Anregung. Die Dynamik, welche die Begegnung nur einmal auslöst, ist ebenfalls gesondert herzuleiten.

## Prüfgrenze

Die zum Vergleich verwendeten exakten Tests prüfen den rationalen Kern für zahlreiche Werte von $k$, darunter Nullfälle, vorbesetzte Register und das Beispiel im Austauschbereich. Die Wahl der Maximalfunktion und der Grenzübergang werden analytisch behandelt. [RegularPorts.lean](RegularPorts.lean) ist ein ungeprüfter Entwurf für die Ringidentitäten, keine formale Verifikation des globalen Satzes.
