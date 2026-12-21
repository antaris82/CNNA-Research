# Welche Zeit zeigt eine bewegte Ω-Anregung?

**Native Fortsetzung:** [TreeN-Zellmodell und Pfadprofile](native_port/README.md) mit bijektiver nativer Adressierung, exakter endlicher Paketfortsetzung und unveränderten offenen Bedingungen für physikalische Bewegung und Eigenzeit.

**Paper H · Prüfstudie vom 21. Dezember 2026 · CL-289 bis CL-294**

In einem gewählten reversiblen Transport auf Ω ergeben ein Strom und eine unabhängig definierte Phasenempfindlichkeit zusammen das relativistische Gangverhältnis. Der Zusammenhang gilt für eine Mode und eine bestimmte Kopplung. Bei mehreren Geschwindigkeiten gibt es einen exakt berechenbaren Korrekturterm. Das ist eine prüfbare Einschränkung jeder Identifikation mit der Eigenzeit eines zusammengesetzten Körpers.

## Was wird variiert?

Eine Umbenennung der Schritte $n\mapsto n'$ ändert die Folge der Zustände nicht. Zwei versetzte Ablesungen können auch bei Strom null eine scheinbare Verschiebung ergeben. [FreeFlight](analysis/flight.md) weist den Effekt am Altersregister nach. Ein unbeschleunigter Vergleich erfordert zwei konstante Gangverhältnisse und eine vom Uhrenstand unabhängige Positionsablesung. Ob ein einmaliger **physischer** Eingriff eine Bewegung hinterlässt, testet man anschließend wieder mit demselben freien Gesetz.

Der [bisherige Code](analysis/prior.md) prüft unter anderem die Erhaltung des Intervalls für zwei positive reziproke Faktoren. Hier beginnen wir einen Schritt früher. Wir konstruieren die Faktoren aus dem Zustand. Die bisherige Unbestimmtheit der autonomen Dynamik durch die Energieform allein bleibt bestehen.

## Ein Schritt auf dem Ω-Träger

Auf zwei orthogonalen Modenfamilien kodieren wir eine orientierte Kette und wählen zwei Schichten regionaler Drehungen. Mit der nativen Doppeldrehung aus CL-104, $P=b+2$, $\lambda=(P-1)/P^3$, $\alpha=4\arcsin\sqrt{\lambda}$, $a=\cos\alpha$ und $m=\sin\alpha=-\beta>0$ ergibt sich

$$
R'_{j+1}=aR_j-mL_j,\qquad L'_{j-1}=mR_j+aL_j .
$$

Für jedes endlich getragene Paket und jeden Horizont $N$ genügt **ein festes** Wort der Breite Anfangsradius plus $N$. Für alle $n\le N$ stimmt der gesamte Ω-Vektor mit dem eingebetteten Gitterzustand überein. Vergrößern des Fensters ändert daran nichts. Für beliebige Ω-Daten stimmt die Ablesung im inneren Abhängigkeitsbereich. Ein anfänglicher Normfehler wächst unter dem Wort nicht. Das sind Lean-Sätze einer **Vergleichsrechnung, nicht nativ**, in [OmegaCell.lean](src/OmegaCell.lean) (native Energiedrehungen mit externen `Int`-/`Nat`-Indizes), insbesondere `packet_exact`, `coherent`, `common_window` und `error_energy`. Die [Geometrie](analysis/cell.md) legt offen, wo die Nummerierung und die Kopplung gewählt werden.

Das ergibt auf der Vereinigung der endlich getragenen Profile bereits einen wohldefinierten Schritt. Dessen klassische isometrische Fortsetzung auf dem abgeschlossenen Leitungsraum folgt durch Dichtheit, mit der inversen Schaltung ebenso für den Rückweg. Der native Beweis einer überall auf Ω definierten Fortsetzung mit kontrollierten Rändern steht aus. Die freie Laufrichtung entlang $j$ hat zunächst die Bedeutung dieser Adressierung.

## Wie sich die Zeiten paarweise anpassen

Wir verwenden eine Zelle je Schritt als Geschwindigkeitseinheit. Die Vergleichsrechnung von [dispersion.md](analysis/dispersion.md) erhält aus dem Schritt die Phase $\cos\omega=a\cos k$. Diese Dispersion ist bekannt, siehe Bisio, D’Ariano und Tosini, [The Dirac Quantum Cellular Automaton in one dimension](https://arxiv.org/abs/1305.0461), 2013, [Gleichung (6)](https://arxiv.org/pdf/1305.0461#page=2) mit $n=a$. Die CNNA-Frage betrifft ihre Realisierung, Auswahl und Messbarkeit am selben Träger.

Im positiven Zweig sei $E=\sin\omega$, $p=a\sin k$. In der Darstellung $(R,L)=(x,i e^{ik} y)$ der Fourieramplituden besitzt die zentrale zeitliche Differenz die reelle Matrix

$$
H=\begin{pmatrix}p&m\\m&-p\end{pmatrix}.
$$

Auf einer normierten Eigenmode mit $E>0$ messen wir die Differenz der Richtungsgewichte $J=x^2-y^2$ und die Differenz der Energien an den beiden Summen- und Differenzausgängen $T=2xy$. Die Quadratur von $L$ gehört zur Vorschrift. Die spektrale Rechnung gibt diesen Größen eine zweite Bedeutung. $J=\partial_k\omega$ ist die Gruppengeschwindigkeit. $T$ ist die Ableitung der Phase nach einer zusätzlichen Drehung auf $(R_j,L_{j-1})$. Die Vorschrift für diese Drehung benutzt keine Geschwindigkeit. Man vergleicht zwei geringfügig verschiedene Schaltungen. Ob eine dynamisch mitgeführte Uhr genau diese Antwort misst, bleibt zu zeigen.

**In Lean.** [SymbolRead](src/SymbolRead.lean) führt die beiden rephasierten Ausgangsamplituden auf das reelle Eigenproblem zurück. [ModeClock](src/ModeClock.lean), [RelativeClock](src/RelativeClock.lean) und [NativeMode](src/NativeMode.lean) ergeben

$$
EJ=p,\qquad ET=m,\qquad J^2+T^2=1,\qquad T>0,\qquad
g_+ T=1+J,\quad g_- T=1-J.
$$

Das bloße Einheitskreisgesetz gilt schon für jedes normierte reelle Paar. Erst Eigenproblem und zweite Messvorschrift verbinden es mit Bewegung und Takt. Der Typ `ResponseCone.Boost` verlangt $g_\pm>0$ und $g_+g_-=1$. Diese Eigenschaften werden im Existenzbeweis hergeleitet. Am konkreten Punkt $k=\pi/2$ liefert der native CL-104-Vektor $J=a,T=m$. Die Ableitungen und die Fourierzerlegung sind hier analytische Brücken.

Zum Vergleich zweier Moden $i,j$ verwenden wir die Faktoren $g_{i,+}g_{j,-}$ und $g_{i,-}g_{j,+}$. [PairCalibration](src/PairCalibration.lean) beweist sowohl die Vergleichsgleichungen ohne Division als auch die Unabhängigkeit vom Zwischenbeobachter. Wegen $T_i,T_j>0$ gilt $|J_i|,|J_j|<1$. Aus den Gleichungen folgen

$$
J_{ij}=\frac{J_i-J_j}{1-J_iJ_j},\qquad
T_{ij}=\frac{T_iT_j}{1-J_iJ_j},\qquad J_{ij}^2+T_{ij}^2=1.
$$

Gleiche Bewegung ergibt $J_{ii}=0,T_{ii}=1$. Für die Raten $T_i=4/5,T_j=3/5$ bei $J_i=3/5,J_j=4/5$ findet man $J_{ij}=-5/13$ und $T_{ij}=12/13$. Das sind mögliche Vergleichswerte bei ausreichender Bandbreite. Verkettet werden die reziproken Faktoren. Ein Quotient der beiden Einzelgangraten würde die Relativgeschwindigkeit verfehlen. Ein absoluter Zeitnullpunkt kommt darin nicht vor. Die Ableitung beginnt dennoch mit einem gemeinsamen diskreten Schaltungsindex. Ein physikalischer Vergleich mit den Uhren an zwei Begegnungsereignissen und eine Symmetrie des vollständigen Gesetzes sind weiter offen.

## Welche Uhr und welches Paket?

Die Nachbardrehung ergibt $T=m/E$. Die Zellenrotation ergibt $T_0=m\cos k/E$. Beide sind bei $k=0$ auf eins geeicht. Bei $k=\pi/2$ erhält man $m$ und null, bei $k=\pi$ trotz $J=0$ die Werte eins und minus eins. `moving_disagreement` beweist die Trennung der antisymmetrischen endlichen Spursignale am ersten dieser beiden Testpunkte. Eine dritte Uhr liest $(\omega-kJ)/\alpha$ mit der bewegten Phase. Bei $k=\alpha u$ und beschränktem $u$ konvergieren alle drei mit Fehler $O(\alpha^2)$ gegen $(1+u^2)^{-1/2}$, während $J\to u/\sqrt{1+u^2}$. Die Fehlerrechnung setzt die Skalierung voraus. Sie lässt keine Aussage über beliebige Wellenzahlen zu.

**Bedingtes Auswahlkriterium, analytisch.** Betrachte als Vergleich nur translationsverträgliche, reelle, endlich weit reichende Mischungen der beiden Richtungen. Der hermitesche Generator habe verschwindende Diagonale und oberen Eintrag $-i f(k)$ mit $f(k)=\sum_d t_d e^{-idk}$, $t_d$ reell. Fordere einen einheitlichen elementaren Drehwinkel, also $B_f^2=I$, sowie positive Gangantwort im ganzen positiven Band und Eichung bei $k=0$. Dann ist die Nachbardrehung die einzige Wahl in dieser Klasse.

Denn $|f|^2=1$. Bei zwei verschiedenen äußersten besetzten Indizes $r<s$ wäre der Fourierkoeffizient zum Abstand $s-r$ das von null verschiedene Produkt $t_s t_r$. Es bleibt ein Monom, dessen Vorzeichen die Eichung festlegt. Die mittlere Spur von $\exp(-i\delta B_f)W$ ist dann $a\cos k\cos\delta-m\cos((d-1)k)\sin\delta$. Die Gangantwort beträgt $m\cos((d-1)k)/E$. Für $d\ne1$ hat sie bei $k=\pi/(2|d-1|)$ eine Nullstelle. Für $d=1$ ist sie überall positiv.

Die Hypothese zum Drehwinkel ist wesentlich. Zwei aufeinanderfolgende schwache Vergleiche mit Anteilen $1-\varepsilon$ und $\varepsilon$ an Nachbar und Zelle geben in erster Ordnung $(1-\varepsilon+\varepsilon\cos k)m/E$. Für $0<\varepsilon<1/2$ läuft auch diese Uhr stets vorwärts und hat dieselbe Ruheeichung. Die Forderung $B_f^2=I$ ist damit eine offene physikalische Auswahlfrage. Die Eindeutigkeit innerhalb der Klasse ist eine klassische endliche Fourierargumentation.

**Endliche Pakete, formal.** Für eine Liste reeller Modenpaare $(x_i,y_i)$, in denen die Gewichte durch die Amplituden enthalten sind, beweisen `packet_clock` und `spread_nonneg` in [PacketClock](src/PacketClock.lean)

$$
D^2=J_\Sigma^2+T_\Sigma^2+4\sum_{i<j}(x_i y_j-y_i x_j)^2,\quad
D=\sum_i(x_i^2+y_i^2).
$$

Hier werden die Anzeigen der einzelnen Moden addiert. Das setzt bei der physikalischen Anwendung eine orthogonale Zerlegung oder getrennte Ablesung voraus. Für $D=1$ misst der Zusatzterm genau die Summe der gewichteten Varianzen von Geschwindigkeit und Gangrate der normierten Einzelmoden. Bei Streuung ist der gemittelte Gang kleiner als $\sqrt{1-J_\Sigma^2}$ auf dem positiven Zweig. Zwei gleich gewichtete gegenläufige Moden mit Geschwindigkeit $\pm v$ haben Schwerpunktgeschwindigkeit null und dennoch eine mittlere Antwort $\sqrt{1-v^2}$. Wer aus der Schwerpunktsbahn allein die Uhr eines zusammengesetzten Körpers berechnet, übersieht diesen Beitrag. Der Übergang zu einer gebundenen, synchronisierten Struktur ist daher eine eigenständige Beweispflicht.

## Wann eine Taktänderung Bewegung hinterlässt

Die symmetrische Anfangsbelegung bleibt bei gleichförmiger freier Schaltung im Schwerpunkt in Ruhe. Ein zusätzlicher örtlicher Nachbarpuls auf $(R_1,L_0)$ nach dem ersten Schritt liefert nach der Rückkehr zur freien Schaltung analytisch

$$
\lim X_n/n=-(1-m)\sin^2\delta,\qquad
\lim\operatorname{Var}_n/n^2=(1-m)-(1-m)^2\sin^4\delta>0.
$$

Eine Spiegelung des Eingriffsortes dreht die Richtung um. **Ein Wechsel $\delta\mapsto-\delta$ am selben Ort lässt sogar jede spätere Ortsenergie unverändert.** Nur die Amplitude auf $L_0$ wechselt das Vorzeichen. Dieser Anteil bleibt unter der freien Schaltung in jedem Schritt auf der gegenüberliegenden Gitterparität der beiden Beiträge von $R_1,L_{-1}$. Das trennt physische Asymmetrie und bloßes Vorzeichen des Taktes. Norm und Erwartung von $H^2$ bleiben im Beispiel gleich. Die anhaltende Drift ist mit wachsender Breite verbunden. Bei $\delta=\alpha$ verschwindet sie für $P\to\infty$ wie $-16/P^2$. Der Eingriff ist vorgegeben. Seine Erzeugung durch einen Freiheitsgrad des restlichen Ω ist offen.

## Wann zusätzliche Energie kinetisch ist

1. **Zulaufenergie.** [InletMotion](analysis/inlet.md) leitet für den Wechsel des aktiven Drehschritts von $U$ auf $V$ bei erhaltener Quellnorm die Mehrzufuhr $a\,\|x\|^2|U-V|^2/\beta^2$ her. Sie ist quadratisch für kleine Winkel. Dieselbe Energie verlässt den aktiven Bereich wieder. Nach dem Puls gilt das alte freie Drehgesetz.
2. **Gerichtete Energie.** [FreeFlight](analysis/flight.md) zeigt, wie einseitige Energiezufuhr die Schwerpunktbewegung verändert. Sie verändert im Allgemeinen zugleich die aus den Richtungsenergien gebildete Invariante. Eine gemeinsame Verstärkung beider Amplituden kann die Trägerenergie beliebig erhöhen, ohne die normierte Bahn zu verändern.
3. **Spektrale Energie.** In der gekoppelten Leitung folgt $(E-m)(E+m)=p^2$ formal. Analytisch gilt $E-m=m(1/T-1)$ und für die Phase nahe $k=0$ bei festem $P$ gilt $\omega-\alpha=(m/2a)J^2+O(J^4)$. Das inverse Krümmungsmaß $m/a$ ist eine trägheitsartige Antwort auf eine Änderung der Wellenzahl. $m$ und $m/a$ unterscheiden sich bei endlicher Skala. $E$ ist der positive Eigenwert einer zentralen Differenz, $\omega$ eine Zweigphase. Keiner der beiden ist bisher durch die Arbeit eines Gebers kalibriert.

**Entscheidende Folgeprüfung.** Präpariere einen endlichen Geber und ein gebundenes Paket auf demselben Träger. Ermittle die gerichtete Übertragung und den Rückstoß aus der gemeinsamen autonomen Entwicklung. Vergleiche vor und nach der Trennung die Breite, den inneren Zustand, die Bahn, den Energieverlust des Gebers und eine mitgeführte Uhr. Eine Herleitung kinetischer Energie muss den Anteil am Energieverlust bestimmen, der nach Abzug von innerer Anregung, Ausstrahlung und Restkopplung in der freien Bewegung verbleibt. Eine universelle relativistische Dynamik, eine träge Masse und eine physikalische Zeitdilatation für alle CNNA-Prozesse bleiben offen.
