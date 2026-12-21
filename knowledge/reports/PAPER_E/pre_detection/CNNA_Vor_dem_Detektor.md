# Was vor dem Detektor geschehen kann

**CNNA · Forschungsnotiz vom 21. Dezember 2026**
[Geprüfter Quellstand 12d90fd7](https://github.com/antaris82/CNNA-Research/tree/12d90fd7405d18a7d2deaa7aa388f89db20222a1) · Beiträge zu B, D2, E und H · Unversiegelter Forschungsentwurf mit lokalen Lean-Prüfungen

## Befund

Der beobachtbare Kontrast einer zusammengesetzten Anregung kann schon vor dem Kontakt mit einem Enddetektor abnehmen, während das innere Profil unverändert bleibt. Auf dem CNNA-Träger lassen sich dafür konkrete Moden angeben. Ob der Kontrast sinkt, hängt bei gleicher Energieabgabe von der Zuordnung der auslaufenden Moden zu den Alternativen ab. Seine spätere Wiederkehr hängt vom Gedächtnis des Außenraums ab.

Drei Fragen haben verschiedene Antworten.

| Frage | Ergebnis | Belegart |
|---|---|---|
| Lässt sich eine in einen anderen Bereich übertragene Komponente mit einem Ausgangszustand verknüpfen? | Ja. Auf drei tatsächlichen Ω-Armen ist eine scharfe Schranke für den Anteil erreichbar, der bei einer fehlerfreien Unterscheidung unzugeordnet bleibt. | Neue, lokal kernelgeprüfte Sätze |
| Kann ein Kontrast unter kontrollierter Zeitverfeinerung verschwinden oder zurückkehren? | Beides ist möglich. Zwei reversible Fortsetzungen stimmen bei ruhenden Alternativen zu allen Zeiten überein. Nach deren Tausch können sie fast maximal voneinander abweichen. | Analytische Konstruktion, exakte endliche Kontrollen |
| Ist damit im einzelnen Durchgang genau ein Ort realisiert? | Offen. Eine ganze Klasse symmetrischer deterministischer Dynamiken kann das aus einem vollständig symmetrischen Anfangszustand nicht leisten. | Neuer bedingter Lean-Ausschluss und Gegenmodell |

**Der wesentliche methodische Befund** betrifft die Schnittstelle zur effektiven Wurzel. Im unten klassifizierten Fall lässt sich der unendliche gemeinsame Vorlauf zweier Wege durch eine einzige zusätzliche Richtung exakt berücksichtigen. Schneidet man ihn ab und normiert lokal neu, können selbst wachsende Ausschnitte einen falschen Grenzwert ergeben. Das betrifft die gewählte Klasse von Markierungen. Eine allgemeine Reduktion von Ω auf eine einzelne Variable folgt nicht.

## 1. Was das Experiment zur Fragestellung beiträgt

Die Arbeit von [Hackermüller et al., Nature 427, 711–714 (2004)](https://doi.org/10.1038/nature02276) untersucht C₇₀. Die Moleküle wurden vor dem Eintritt aufgeheizt. Die eigene Emission im Interferometer kann die Wege teilweise unterscheidbar machen. Das dritte Gitter wird verschoben, dahinter werden durchgelassene Moleküle ionisiert und gezählt. Der Kontrast wird über viele Durchgänge bestimmt. Abbildungen 1–4 und Gleichungen (2)–(8) im [Originaltext](https://www.klaus-hornberger.de/pdf/nature1.pdf) sind für die Interpretation maßgeblich.

Die thermische Energie beeinflusst, wie viel und mit welchem Spektrum emittiert wird. Die Wirkung einer Emission hängt zusätzlich vom Abstand der interferierenden Beiträge zur Emissionszeit und von der Wellenlänge ab. [Hornberger, Hackermüller und Arndt, Physical Review A 71, 023601 (2005)](https://doi.org/10.1103/PhysRevA.71.023601) erklären bei Gleichung (14), weshalb im dortigen Modell die interne Zustandsänderung allein den Schwerpunkt nicht markiert. Die Emissionswahrscheinlichkeit ist ortsunabhängig. Das ausgehende Photon kann dennoch Ortsinformation tragen.

Das liefert eine Vergleichsaufgabe. Wir wollen vier Größen unabhängig variieren können, nämlich den Abgabeverlauf, die Unterscheidbarkeit der Außenprofile, die Zusammensetzung und die spätere Zugänglichkeit der Information. Ein physikalisches C₇₀-Modell bräuchte zusätzlich eine Bindungsdynamik, ein Emissionsspektrum, Abkühlung, eine räumliche Skala und die Gitter- und Detektorantwort. Die Befunde unten liefern keine Werte für diese Größen.

Ein technologisch besonderer Enddetektor muss in der Dynamik der Kohärenz keine Sonderrolle spielen. Dass er räumlich präpariert ist, ist als experimentelle Randbedingung legitim. Ein Zirkelschluss droht erst bei dem weitergehenden Anspruch, jede räumliche Stabilität allein aus einem bereits stabilen Detektor abzuleiten.

## 2. Drei tatsächliche Ω-Arme reichen für die erste Gegenprobe

Es sei $B$ die native reelle Energiepaarung, $E(x)=B(x,x)$. Wir vergleichen zwei **mögliche Außenprofile** $X,Y$, die mit zwei Alternativen verknüpft werden sollen. Die regionalen Neuminimierungen $P_L,P_R$ sollen fehlerfrei zuordnen. In der präzisen, für diese beiden Daten ausreichenden Form fordern wir

$$
P_L Y=0,\qquad P_R X=0,\qquad P_R P_L X=0.
$$

Mit $X_0=X-P_LX$, $Y_0=Y-P_RY$ folgt allein durch Selbstadjungiertheit und Ausmultiplizieren

$$
B(X_0,Y_0)=B(X,Y),\qquad
E(X_0)+E(Y_0)=2B(X,Y)+E(X_0-Y_0).
$$

Für normierte Profile und gleiche Gewichtung beträgt die mittlere nicht zugeordnete Energie deshalb mindestens $B(X,Y)$. Ersetzt man bei negativem Überlapp $Y$ durch $-Y$, erhält man die Betragsform. Der positive Fall ist für die folgenden Beispiele ausreichend. Die Schranke betrifft diese fehlerfreien regionalen Tests. Sie ist keine Schranke für die Fehlerrate einer beliebigen verrauschten Entscheidung.

**Formaler Nachweis.** In der mitgelieferten Lean-Datei `OmegaMark.lean` arbeiten `residual_overlap`, `gap_identity`, `ambiguity_bound` und `common_tail_sharp` direkt auf `OmegaHaarNamedEnergyCompletion`. Der Satz `three_arms` realisiert die Gleichheit für drei verschiedene Kinder derselben zulässigen Arität, bei jeder Altersmarke. Wähle die vorhandenen orthonormalen Puffermoden $e_L,e_R,e_W$ und reelle $u,v$,

$$
X=u e_L+v e_W,\quad Y=u e_R+v e_W,\quad u^2+v^2=1.
$$

Das linke Teilprofil von $Y$ und das rechte von $X$ verschwinden. Die beiden eindeutigen Anteile haben jeweils Energie $u^2$. Jeder Rest hat Energie $v^2$. Der Kreuzterm ist exakt $v^2$. Diese Gleichungen sind sogar ohne Normierungsannahme formal geprüft. Als Beispiel ergibt $u=4/5$, $v=3/5$ in jeder Alternative $16/25$ eindeutig zuordenbare und $9/25$ gemeinsame Energie. Weder ein stochastischer Prozess noch eine Klickwahrscheinlichkeit war dafür erforderlich.

**Der Kategorienwechsel.** Die Energieverteilung eines simultanen Zustands $aX+bY$ auf den drei Armen ist noch keine partielle Spur über eine Umwelt. Für zwei orthogonal bewahrte Wege verwenden wir die direkte Summe $(aX,bY)$. Die Zuordnung ihrer Innenkoordinaten definiert den Vergleich. Die normierte Energiedifferenz der Plus- und Minusausgänge ist für Einheitsprofile

$$
C=\frac{2ab}{a^2+b^2} B(X,Y).
$$

Die Größe $C$ ist vorzeichenbehaftet. Bei ausgeglichenen positiven Amplituden und idealer Phasenauslesung ist $|C|$ der Modellkontrast. In beiden Wegblöcken bleiben die Gewichte $a^2,b^2$ erhalten. Wenn $v=0$ ist, lässt sich an einem vorliegenden eindeutigen Ausgang die Alternative fehlerfrei zuordnen. Für $a=b\ne0$ gibt es weiterhin **zwei** besetzte Ausgangsanteile. Die Existenz einer Unterscheidung und das Eintreten eines einzelnen Ergebnisses sind damit bereits im kleinsten Beispiel getrennt.

## 3. Zusammensetzung und selbsttätige Abgabe

Der native Fall `ffDRPPhaseReleaseRound` hält die Summe zweier Moden fest und überträgt die Differenz in eine fortlaufende Reihe anderer Moden. `GenesisDRPReservoirPhase.lean` gibt sogar ein Paar gleich vorbereiteter sichtbarer Komponenten mit verschiedener innerer Phase an, für das ein gewählter Schritt einmal einen dunklen und einmal einen aktiven Ausgang liefert. Die Reservoirbilanz ist Teil der Konstruktion. Das ist eine phasenabhängige Auskopplung, keine Temperatur.

Anhang A konstruiert daraus eine ortsfeste Vorschrift aus einer Spiegelung und Verschiebungen. Zwei getrennte Markenblöcke geben nach $n$ Takten je den Bruchteil $F_n=1-r^{2n}$ ihrer Energie ab. Bei gleich starken, gleichphasigen Eingängen und nach fester paarweiser Identifikation der Markenkoordinaten bezeichne $p$ den Überlapp der normierten Auslaufprofile. Für verschwindende Abgabe zählt nur der Quellterm. Der feste Analysator ergibt

$$
C_n=1-F_n(1-p).
$$

| Überlapp $p$ | $F_n=1/2$ | $F_n\to1$ | Konsequenz |
|---|---:|---:|---|
| $+1$ | 1 | 1 | Abgabe ohne Verlust dieses Kontrasts |
| $0$ | 1/2 | 0 | Außenprofile orthogonal |
| $-1$ | 0 | −1 | Vorzeichenumkehr mit erneut großem Betrag |

Die letzte Zeile ist eine Gegenkontrolle. Zwei vollständig abgegebene Profile mit bloßem Vorzeichenunterschied tragen für sich keine Unterscheidbarkeit als Strahlen. Während Quelle und Außenraum gleichzeitig besetzt sind, ist das relative Vorzeichen zwischen den Sektoren zugänglich. Ein einmaliger Nulldurchgang von $C_n$ belegt keinen dauerhaften Informationsverlust.

Eine beliebige normierte Folge innerer Koeffizienten $z_i$ bleibt in allen Ausgängen im selben Verhältnis, wenn jede innere Komponente identisch koppelt. Die Bedingung lässt sich umkehren. Ein linearer, auf jede der inneren Richtungen separat wirkender Schritt sende $e_i$ auf $e_i\otimes w_i$ mit $\|w_i\|=1$. Soll er **für jede Überlagerung** die innere Matrix unverändert lassen, folgt aus dem Test $e_i+e_k$ die Gleichung $B(w_i,w_k)=1$. Die Norm des Unterschieds ist also null. Unterschiedliche äußere Profile können so die innere Kohärenz beschädigen. Für den gewählten Auskopplungsprozess berechnet Anhang A den Schaden bei verschiedenen Raten exakt.

Für eine unendliche innere Folge liefert eine benannte Schranke $\sum_{i>m}|z_i|^2\le\epsilon^2$ einen Fehler höchstens $\epsilon$ nach jeder gemeinsamen isometrischen Entwicklung. Beim Wechsel der Arität müssen die Moden zuvor identifiziert werden. Hier geschieht das durch gleich bezeichnete orthonormale Basiselemente. Eine natürliche physikalische Identifikation aller inneren Komponenten über sämtliche Aritäten ist offen.

Damit gibt es einen Träger für eine **zusammengesetzte, intern kohärente Anregung**. Die Erhaltung einer frei kodierten Zusammensetzung unter identischen Kopplungen ist schwächer als Stabilität gegen Störungen, dynamische Bindung oder Wiederherstellung der Zusammensetzung.

## 4. Was die gesamte wurzellose Geometrie beiträgt

### 4.1 Eine bedingte Klassifikation ohne vorgegebene endliche Arität

Jeder Knoten $x$ besitzt eine eingehende Kante. Schreibe $e_x$ für deren Einheitsvektor im reellen Kantenraum und $p x$ für den Vorgänger. Zwei endliche Knoten haben einen ersten gemeinsamen Vorfahren. Sind die beiden Abstände zu ihm $m,n$, so ist $d(x,y)=m+n$. Bezugspunkte sind `PrimitiveOmegaCore` sowie `r190Green_common_edge_count` in G734. Hier ist $d$ eine Kantenanzahl. Eine experimentelle Länge muss eigens kalibriert werden.

Wir testen drei Zusatzannahmen.

1. Jedem Ort $x$ entspricht ein reeller Einheitsvektor $V_x$ im ungewichteten $\ell^2$ der eingehenden Kanten.
2. Die Zuordnung ist äquivariant unter **allen** Automorphismen des unmarkierten Baums, die die Vorgängerrichtung erhalten, einschließlich Höhentranslationen. Weder die Nummern der Kinder noch eine ausgezeichnete Achse dürfen für dieses Gesetz relevant sein.
3. Der Überlapp hängt für **alle Paare**, auch bei verschiedenen Höhen, nur von $d(x,y)$ ab.

Unter 2 fixiert der Stabilisator von $x$ dessen gesamte Vorfahrenkette. Jede andere Kante hat eine unendliche Bahn. Man kann den Ast, der von dieser Kette abzweigt, in beliebig viele gleichartige Geschwisteräste versetzen und die Kette fixieren. Auf diesen Kanten müsste der Koeffizient jeweils gleich sein. Jede positive Untergrenze seines Betrags würde bereits mit endlich vielen Kopien die Einheitsnorm verletzen. Also verschwindet er. Die Transitivität folgt durch Identifikation der beiden Vorgängerketten und bijektive Zuordnung der jeweils übrigen Nachfolgerbäume. Damit

$$
V_x=\sum_{j\ge0}a_j e_{p^j x},\qquad
K(m+n)=\sum_{j\ge0}a_{m+j}a_{n+j},\qquad K(0)=1.
$$

**Die unendliche Verzweigung ist hier entscheidend.** Bei endlicher Arität könnten konstante Komponenten auf endlichen Geschwisterbahnen verbleiben. Umgekehrt sind die volle Symmetrie und die starke Vektoräquivarianz echte Modellannahmen. Ein Gesetz, das die Kinderordnung nutzt, mehrere Polarisationsrichtungen erlaubt oder nur Überlapp-Invarianz verlangt, muss ihnen nicht genügen.

### 4.2 Weshalb der nächste Nachbar den räumlichen Überlapp festlegt

Die erste Summe abtrennen ergibt $a_m a_n=K(m+n)-K(m+n+2)$. Insbesondere ist $a_0 a_{2i}=a_i^2$. In einer gegen 1 konvergierenden Quadratsumme kann konstruktiv ein strikt von null getrennter Koeffizient gefunden werden. Deshalb ist auch $a_0$ von null getrennt und seine Inversion zulässig. Aus $a_0a_{n+1}=a_1a_n$ folgt mit $c=a_1/a_0$

$$
a_n=a_0 c^n,\qquad K(d)=c^d,\qquad
a_0^2+c^2=1,\qquad c=K(1).
$$

Der letzte Schritt verwendet die Skalierung der konvergenten Summe. Umgekehrt realisiert für jedes $|c|<1$ der Vektor

$$
V_x=\sqrt{1-c^2}\sum_{j\ge0}c^j e_{p^j x}
$$

das Ergebnis. Die fehlende Norm nach $H$ Kanten ist $|c|^H$. Der Parameter $c$ und das gemeinsame Vorzeichen der Vektoren bleiben frei. Aus Daten gleicher Höhe allein lässt sich diese Klassifikation nicht ableiten.

**Lean-Grenze.** `OmegaMark.neighbor_law` beweist den algebraischen und konstruktiven Teil ab der verschobenen Summendarstellung mit Normierung, einschließlich der echten Trennung von $a_0$ und des Restterms. `hasTotal` verwendet `TreeR.ConvergesTo` für die Partialsummen bei jeder konstanten Skalierung. Die Existenz eines nichtverschwindenden Koeffizienten ist aus der Normierung bewiesen. Die Orbitklassifikation im vorigen Abschnitt und die Identifikation mit einem physikalischen Emissionsgesetz gehören nicht zum Lean-Satz. Die Stufenindizes sind im privaten Test Lean-Naturzahlen, die Partialsummenlängen und der Konvergenzbegriff verwenden TreeN und die Skalare TreeR QStar.

**Gegenprobe zur Implementierung.** Bei $N$ Geschwistern hätte das Bild der normierten Summe unter $e_x\mapsto V_x$ die quadrierte Norm $1+(N-1)c^2$. Für $c\ne0$ ist diese lineare Abbildung auf dem vollen Kantenraum unbeschränkt. Zulässig ist die kontrollierte Einbettung $e_x\mapsto e_x\otimes V_x$ in orthogonal getrennte Ortsblöcke. Das ist eine zusätzliche Zuordnung. Eine bloße Identifikation mit der ursprünglichen linearen Ω-Dynamik wäre falsch. Aus demselben Test folgt, dass ein einheitlicher negativer Überlapp für alle Geschwister bei beliebiger Arität unmöglich ist.

### 4.3 Die exakte Randvariable

Für eine beliebige endliche Menge beobachteter Knoten wähle einen gemeinsamen Vorfahren $o$. Zerlege

$$
V_x=\sqrt{1-c^2}\sum_{j=0}^{d(o,x)-1}c^j e_{p^jx}+c^{d(o,x)}V_o .
$$

Die gesamte Vorgeschichte oberhalb und einschließlich der Eingangskante von $o$ erscheint als **dieselbe normierte Richtung** $V_o$. Man kann diese durch einen einzigen, zu allen Innenkanten orthogonalen Zusatzvektor ersetzen. Dies erhält alle paarweisen Überlappungen und damit die Norm jeder endlichen Linearkombination exakt. Bei weiter zurückverlegter Wurzel ergibt die gleiche Zerlegung für die alte Randrichtung eine isometrische Verfeinerung. Dies ist ein konkreter Fall, in dem wir unendlich viel Außenraum fehlerfrei mitführen können. Die Aussage gilt für die Profile und ihre Gram-Matrix. Ein zukünftiger Operator, der den Außenraum intern auflöst, braucht zusätzliche Daten.

Für gleich hohe Alternativen mit gemeinsamem Vorfahren im Abstand $j$ haben beide Profile denselben Rest $c^j V_o$. Die beiden Abzweigungen liegen auf disjunkten Kanten. Die nicht zugeordnete Energie ist je $c^{2j}=K(2j)$ und erreicht die Schranke aus Abschnitt 2. Beispielsweise sind bei $j=1$ und $c=3/5$ die beiden unterscheidbaren Amplituden $4/5$ und die gemeinsame Amplitude $3/5$. Das Profilpaar hat damit exakt die Gram-Daten des formal geprüften Dreiarmbeispiels. Das ist eine Isometrie der relevanten Spannräume. Die Kantenprojektion und die regionale Haar-Neuminimierung sind auf dem Gesamtraum verschiedene Operationen.

Für ungleich hohe Alternativen ergibt der Schnitt den mittleren Rest $(c^{2m}+c^{2n})/2$. Sein Überschuss über $|c|^{m+n}$ beträgt $(|c|^m-|c|^n)^2/2$. Der geometrische Schnitt ist hier im Allgemeinen nicht scharf.

## 5. Zeit und Außenraum müssen gemeinsam kontrolliert werden

### 5.1 Zwei unterschiedliche Verfeinerungsaufgaben

Das teilweise entleerte Reservoir aus Abschnitt 3 liefert bei festem Außenprofil $p$ die Kurve $p+(1-p)e^{-2\kappa t}$. Eine einzige endliche Reserve kann bei $p>0$ einen Restkontrast behalten. Das folgende Modell lässt in jedem Intervall eine **weitere** Umweltmarke zu. Es ist eine eigenständige Gegenprobe. Seine Produktregel setzt Zugang zu frischen, zunächst unkorrelierten Speicheranteilen voraus. Die Frage nach deren physikalischer Versorgung bleibt offen.

Setze den Überlapp eines einzelnen Zeitschrittes gleich $K_h(d)=c_h^d$. Für ruhende Wege bei festem Abstand nehmen wir stationäre Zusammensetzung $c_{s+t}=c_s c_t$ für alle $s,t\ge0$, $c_0=1$, reelle Überlappungen und Stetigkeit an. Insbesondere gilt $c_{2h}=c_h^2$. Für einen positiven Ausgangswert $0<c_1<1$ erzwingen positive dyadische Wurzeln, die Zusammensetzung ganzzahliger Vielfacher und Stetigkeit $c_h=e^{-\gamma h}$ mit $\gamma=-\log c_1$. Bei $c_1=1$ ist der Überlapp konstant eins. Dies ist ein entarteter Gram-Kern, kein normiertes geometrisches Vorfahrenprofil in $\ell^2$. Der Ausgangswert null hat unter dieser Halbierungsregel keine am Ursprung stetige Fortsetzung mit $c_0=1$. Der Zeiteinheit und $\gamma$ ist damit noch keine physikalische Bedeutung zugewiesen.

**Gegenprobe zur Halbierung.** Für $h>0$ erfüllt $c_h=\exp[-h(1+0{,}1\sin(2\pi\log_2 h))]$ die Verdopplungsgleichung und ist durch $c_0=1$ stetig ergänzbar. Es gilt $c_1=e^{-1}$, aber etwa bei $h=2^{1/4}$ weicht der Wert von $e^{-h}$ ab. Die Verdopplung allein enthält also zu wenig Information.

Für zwei gleich hohe Wege mit Abstand $d=2j$ haben wir nach $N$ Schritten mit $Nh=t$

$$
K_{\rm voll}(t)=e^{-\gamma dt}.
$$

Jede Markierung hat einen gemeinsamen Anteil von Energie $c_h^d$ und zwei getrennte Anteile. In der Produktrealisierung verbleibt genau das Produkt der gemeinsamen Energien im Bereich ohne eindeutig zuordenbare Markierung. Alle übrigen Komponenten enthalten mindestens eine unterscheidende Marke. Bei gleichen Anfangsgewichten teilen sich die entsprechenden Summen der beiden Seiten zu gleichen Teilen auf. Es gibt keinen mathematischen Schritt, der aus diesen beiden positiven Anteilen einen der beiden tatsächlich auswählt.

### 5.2 Ein wachsendes Fenster kann vollständige Dekohärenz vortäuschen

Nun schneide man jedes Profil bei $H>j$ eingehenden Kanten ab und normiere es wieder auf eins. Die je Profil ausgelassene Energie ist $c_h^{2H}$. Sie entstammt vollständig dem gemeinsamen Anteil. Deshalb

$$
K_{H,h}(d)=\frac{c_h^d-c_h^{2H}}{1-c_h^{2H}},\qquad
C_{H,h}(t)=K_{H,h}(d)^N .
$$

Für $t,\gamma,d>0$ und $h=t/N\to0$ ergeben sich drei verschiedene Fälle.

| Verhalten der Tiefe | Grenzwert des lokal neu normierten Kontrasts |
|---|---:|
| $hH\to0$, selbst bei $H\to\infty$ | $0$ |
| $hH\to L$ mit $0<L<\infty$ | $\exp[-\gamma dt/(1-e^{-2\gamma L})]$ |
| $hH\to\infty$ | $e^{-\gamma dt}$ |

**Beweis.** Setze $\delta=1-K_{H,h}=(1-e^{-\gamma dh})/(1-e^{-2\gamma hH})$. Im ersten Fall gilt für hinreichend kleines $h$ die Abschätzung $\delta\ge d/(4H)$, also $(1-\delta)^N\le e^{-Nd/(4H)}\to0$. In den übrigen Fällen konvergiert $N\delta$ zum angegebenen positiven Exponentenbetrag und $N\delta^2\to0$. Die Logarithmusentwicklung liefert die Grenzwerte. Für $d=0$ bleibt jeder Faktor eins.

**Fehlerbudget.** Die Teleskopsumme für die Potenzen zweier Zahlen in $[0,1]$ liefert

$$
0\le K_{\rm voll}(t)-C_{H,h}(t)
\le \frac{N(1-e^{-\gamma dh})}{e^{2\gamma hH}-1}
\le \frac{\gamma dt}{e^{2\gamma hH}-1}.
$$

Für vorgegebenes $\epsilon>0$ genügt jedes ganzzahlige $H>j$ mit

$$
H\ge\frac{\log(1+\gamma dt/\epsilon)}{2\gamma h}.
$$

Ein strikter rationaler oberer Rand vermeidet die exakte Ganzzahlentscheidung bei reellen Parametern. Alternativ genügt in diesem Modell die Randrichtung aus Abschnitt 4.3. Sie hält den Fehler für diese Überlappungen bei null.

**Konkrete Gegenrechnung.** Zwei Geschwister unter einer effektiven Vierersicht, $j=1$, $t=\gamma=1$, $N=64$. Die Zahl $H$ zählt hier die berücksichtigten Eingangskanten je Profil. Das ist eine Höhe entlang der Vorgängerkette und keine Zahl aller Nachfolgerstufen.

| Operation | Modellkontrast |
|---|---:|
| Alle Vorfahren oder exakte gemeinsame Randrichtung | 0,13533528 |
| Drei eingehende Kanten, lokal neu normiert | $1{,}9508\cdot10^{-12}$ |
| Acht Kanten, entsprechend $H=\sqrt N$ | 0,00006875 |
| 64 Kanten, entsprechend $H=N$ | 0,09839450 |

Die weggeworfene Norm ist in diesem Beispiel groß. Der Fehler ist keine rätselhafte Wirkung eines kleinen Restes. Für $h\to0$ verteilt sich das Profil auf immer mehr Vorfahren. Bei jedem festen Index verschwindet sein Koeffizient, während die volle Norm eins bleibt. **Auf dem unveränderten Kantenraum existiert an dieser Stelle kein starker Grenzvektor.** Der Überlapp besitzt gleichwohl einen Grenzwert. Das illustriert, warum wir Zustände verschiedener Auflösungen geeignet transportieren müssen.

Für eine veränderliche Entfernung $d_i$ und unabhängige Marken lautet die entsprechende Formel $\exp(-\gamma\sum_i h_i d_i)$. Wenn die Abstandsfunktionen in $L^1$ mit bekanntem Fehler $\eta$ konvergieren, ist der Fehler im Kontrast höchstens $\gamma\eta$. Das ist die Analogie zur Abhängigkeit von der Fluggeschichte. Ohne Zuordnung von Baumabstand, Wellenlänge und Abgaberate gibt es keine quantitative Gleichsetzung mit dem Fullerene-Experiment.

## 6. Zwei kontinuierliche und reversible Erweiterungen mit derselben lokalen Kurve

Der Unterschied zwischen einer echten Umweltgeschichte und einer gewählten Produktregel ist entscheidbar, wenn wir den Vergleichsversuch ändern. Hier folgt eine analytische Konstruktion für den ganzen gerichteten Baum. Sie liefert zusätzliche Hilberträume und ist bislang keine kanonische Identifikation mit den nativen Ω-Freiheitsgraden.

### 6.1 Ein gemeinsamer Speicher

Wähle einen Referenzknoten $o$. Der Vektor $b_o(x)$ enthält auf jeder Kante die vorzeichenbehaftete Durchquerung des endlichen Wegs von $o$ nach $x$. Eine Umkehr der Orientierung wechselt das Vorzeichen. Mit $\ell^1$ als Summennorm gilt

$$
b_o(x)-b_o(y)=b_y(x),\qquad \|b_y(x)\|_1=d(x,y).
$$

Für Profile $f$ endlicher Unterstützung auf den Kanten definiere normierte Symbole $[f]$ mit

$$
\langle[f],[g]\rangle=\exp(-\gamma\|f-g\|_1).
$$

Die Positivität lässt sich direkt beweisen. Auf einer reellen Achse hat die normierte Funktion $\sqrt{2\gamma}\,e^{-\gamma s}\mathbf{1}_{s\ge0}$ mit ihrer um $a$ verschobenen Kopie den Überlapp $e^{-\gamma |a|}$. Für eine endliche Familie braucht man endlich viele Kanten. Das Produkt der Funktionen über diese Kanten ergibt die angegebene Gram-Matrix. Bilder mit Norm null werden identifiziert und der Spann vervollständigt. Für rationale Stufen können äquivalent endliche geordnete Gram-Vektoren mit Nachbarüberlappen $e^{-\gamma\Delta}$ rekursiv konstruiert werden. Der Integralbeweis ist eine Vergleichsrechnung.

Ein Weg bei $x$ steuert die Abbildung $U_x(t)[f]=[f+t b_o(x)]$. Sie erhält die Paarung, besitzt das Inverse $U_x(-t)$ und bildet eine Gruppe. Auf jedem erzeugenden Vektor ist das Quadrat der Änderung bei einer Zeitdifferenz $h$ höchstens $2\gamma |h|\|b_o(x)\|_1$. Die Fortsetzung auf endliche Summen und dann benannte Normgrenzwerte folgt durch Dreiecksungleichung und Isometrie. Mit orthogonalen Ortsblöcken erhält man eine einzige blockdiagonale Entwicklung. Ein innerer Index kann identisch mitgeführt werden.

### 6.2 Ein fortlaufender Speicher

Ersetze $f$ durch eine kompakt getragene Treppenfunktion der Speicherzeit $s$ mit endlich vielen Kantenkoordinaten. Im Exponenten steht jetzt $\int\|f(s)-g(s)\|_1ds$. Ein gemeinsames Intervallgitter endlich vieler solcher Funktionen reduziert den Positivitätsbeweis auf das vorangehende Produkt. Die Verfeinerung eines Intervalls erhält die Gram-Daten exakt.

Für $S_t f(s)=f(s-t)$ und $q_t=\mathbf{1}_{[0,t)}$ bei $t\ge0$, $q_t=-\mathbf{1}_{[t,0)}$ bei $t<0$ setze

$$
W_x(t)[f]=[S_t f+q_t b_o(x)].
$$

Aus $q_{t+u}=q_t+S_t q_u$ folgen Gruppengesetz und Inverse. Die Abstände werden erhalten. Für eine Treppenfunktion ist $\|S_h f-f\|_{L^1}\le |h|\operatorname{Var}(f)$ durch Summieren ihrer Sprünge, einschließlich der Übergänge zu null. Das Quadrat der Zustandsänderung ist höchstens $2\gamma |h|(\operatorname{Var}(f)+\|b_o(x)\|_1)$. Für nicht rationale Zeiten kann man die in der Zustandsnorm stetige Fortsetzung rationaler Gitter auf dem dichten Spann und anschließend per Isometrie auf dem Abschluss (starke Stetigkeit) verwenden. Das erfordert keine Gleichheitsentscheidung an jeder reellen Intervallgrenze.

**Bedeutung des Ankers.** Ein neuer Bezugspunkt verändert alle $b_o(x)$ um dieselbe Verschiebung. Für gleiche gesamte Flugzeiten verschwindet diese in den verglichenen Differenzen. Das liefert Ankerunabhängigkeit der folgenden Kontraste. Die Wahl der konkreten Darstellung des Speichers ist dadurch noch nicht physikalisch erklärt.

### 6.3 Was ein Wegtausch testet

Ausgehend vom leeren Profil $[0]$ für zwei feste Wege $x,y$ ist der reduzierte Überlapp in beiden Fällen für jedes $t\ge0$ exakt $e^{-\gamma td}$. Für eine Folge von Intervallen mit Dauer $h_i$ und Wegdifferenz $v_i=b_o(x_i)-b_o(y_i)$ folgt dagegen

$$
C_U=\exp\left(-\gamma\left\|\sum_i h_i v_i\right\|_1\right),
\qquad
C_W=\exp\left(-\gamma\sum_i h_i\|v_i\|_1\right).
$$

Die Verschiebungen summieren sich im ersten Speicher auf denselben Koordinaten. Im zweiten landen sie in getrennten Intervallen. Es gilt $C_U\ge C_W$. Ohne Vorzeichenwechsel auf jeder einzelnen Kante gilt Gleichheit. Für jede $L^1$-Approximation der Vektorgeschichte mit Fehler $\eta$ ist der Kontrastfehler in beiden Modellen höchstens $\gamma\eta$.

Vertausche nach $\tau$ die beiden Wege für die Dauer eines weiteren Intervalls $\tau$. Es gilt $v_2=-v_1$. Nach der Rückordnung der Wegbezeichnungen erhält man

$$
\boxed{C_U(2\tau)=1,\qquad C_W(2\tau)=e^{-2\gamma\tau d}.}
$$

Für $d=2$, $\gamma=1$, $\tau=1/2$ sind dies 1 und 0,135335. Beide Weggewichte bleiben bei symmetrischer Präparation in allen Fällen $1/2$. Bei einem Fehler $\delta$ im Tauschzeitpunkt und gleichbleibender Gesamtdauer beträgt der Unterschied von $C_U$ zu 1 höchstens $2\gamma d|\delta|$. Eine vergleichbare Störung der gesamten vorzeichenbehafteten Weggeschichte kann ebenfalls über die Norm abgeschätzt werden.

Das ist ein Unterscheidungstest für **zwei Modelle**. Ein bloßer Austausch in einem realen Interferometer kehrt frei entweichende thermische Strahlung im Allgemeinen nicht um. Die vertauschende Operation ist eine gewählte Intervention. Die Gruppen für die Intervalle sind autonom. Damit ist noch keine autonome gesamte Fluggeometrie konstruiert. Die zwei Modelle können dieselbe reduzierte Halbgruppe bei ungestörter Entwicklung besitzen und sich dennoch unter Zwischeneingriffen unterscheiden.

### 6.4 Welchen Preis die Kontinuität hat

Für beide Konstruktionen gilt bei zwei verschiedenen festen Wegen

$$
\|U_x(t)[0]-U_y(t)[0]\|^2=2(1-e^{-\gamma d|t|})
$$

und entsprechend für $W$. Diese Funktion ist für $\gamma d>0$ von erster Ordnung in $|t|$. Wären beide Vektorbahnen bei null in Norm differenzierbar, wäre das Quadrat von zweiter Ordnung. Ein beschränkter Generator kann das hier also nicht für beliebig kleine Zeiten exakt reproduzieren. Auch ein unbeschränkter Generator muss wenigstens eine dieser Präparationen außerhalb seines Differenzierbarkeitsbereichs haben. Ein exakter exponentieller Verlust bis auf die kleinste Skala wäre eine zusätzliche Aussage über die Physik. Energiepositivität, lokale Kopplung, thermische Vorbereitung und relativistische Verträglichkeit wurden nicht vorausgesetzt oder abgeleitet.

Die beiden Darstellungen in Abschnitt 6 realisieren die **gleichen Überlappungen** wie die räumlichen Markierungen zu festen Zeiten. Die gemeinsame Winkelgeometrie allein bestimmt weder die beobachtbaren Unterräume noch die Beziehungen zwischen verschiedenen Zeiten. Eine Identifikation der Ortsmarken mit konkreten Rohkanten der neuen Speicher erfordert weitere Intertwiner. Anhang A kontrolliert getrennt eine feste Rückkopplung auf wirklichen Ω-Puffermoden.

## 7. Welche Logik braucht die Vervollständigung?

Ein diskreter Zähler mit festem Mindestabstand ist in seiner üblichen Metrik schon vollständig. Die Menge aller endlichen Wörter auf einem Baum wird unter der unskalierten Kantenmetrik durch Cauchy-Vervollständigung ebenfalls keine kontinuierliche Raumzeit. Mit einer Präfixmetrik, in der tiefe Unterschiede klein werden, kann derselbe Wortbestand unendliche Pfade als zusätzliche Punkte erhalten. Der Rand der unendlichen Wörter ist bei der üblichen Präfixmetrik durch gleichzeitig offene und abgeschlossene Zylinder getrennt. Er ist im Allgemeinen kein reelles Intervall. Bei abzählbar vielen Kindern der Wurzel ist er sogar auf der ersten Ebene nicht totalbeschränkt. Es gibt keine endliche Auswahl erster Marken, die jede mögliche Adresse mit beliebig kleinem Fehler approximiert.

**Die gemeinsame Forderung** ist, pro Konstruktion eine Vergleichsabbildung, eine Metrik oder Testklasse und eine effektive Restabschätzung anzugeben. Die Vervollständigung ist relativ dazu. Mit dicht verfeinerten Taktgittern können wir kontinuierliche Zeitparameter erhalten. Für die beobachteten Zustände selbst ist zusätzlich die Stetigkeit der Wirkung zu beweisen. Bei der Verallgemeinerung von endlich vielen Schritten auf Zeitintervalle der Länge $T$ addieren sich für nicht expansive Schritte die lokalen Fehler. Ohne weitere Auslöschung reicht ein pro Schritt kontrollierter Fehler $o(h)$, eine bloße Schranke $O(h)$ genügt nicht allgemein.

| Ziel | Was im Beispiel genügt | Was sich damit noch nicht entscheidet |
|---|---|---|
| Unendlicher geometrischer Vorlauf | $\lvert c\rvert^H$ als Restnorm oder gemeinsame Randrichtung | Wahl des Überlapps und dessen zeitliche Zusammensetzung |
| Stetiger Zustand auf einer verfeinerten Bahn | dichte kompatible Einbettungen und Stetigkeitsmodulus | Stetige Inverse, Gruppe auf dem ganzen Raum |
| Annäherung eines gemessenen Kontrasts | Fehlergrenze für die gewählten Ablesungen | Starke Konvergenz aller Vektoren |
| Ereignis mit Abstand zu einer Schwelle | Näherung genauer als die zertifizierte Lücke | Exakte Gleichheit ohne Lücke |
| Eindeutige Realisierung einer Alternative | Dynamik oder begründete Interpretation mit Einzelergebnis | Aus Grenzwerten allein nicht gegeben |

Anhang B untersucht eine Familie auf vorhandenen orthonormalen Ω-Moden. In jeder aktiven Stufe bleibt die Hälfte der Restamplitude zurück und drei neue orthogonale Moden nehmen je die Hälfte auf. Ein Boolstrom legt fest, wann dieser Prozess anhält. Es gilt für **alle** Ströme dieselbe quadratische Restschranke $2\cdot4^{-n}$. Sogar eine stetige Interpolation auf dem abgeschlossenen Zeitintervall ist möglich. Der Grenzkontrast ist genau dann null, wenn kein wahres Bit auftritt.

- Die universelle Alternative „Grenzwert null oder dessen Negation“ entspricht hier WLPO.
- Aus der Negation von null ein positives Zertifikat zu gewinnen entspricht hier dem Markov-Prinzip.
- Die universelle Alternative „null oder strikt positiv“ entspricht hier LPO.

Das sind Aussagen über die ganze Testfamilie. Für die explizite Funktion $e^{-\gamma dt}$ bei endlichen positiven Parametern ist die Positivität bereits bekannt. Für ein beliebiges konvergentes Profil kann eine exakte Nullentscheidung wesentlich stärker sein als das Berechnen auf jede gewünschte Genauigkeit.

Die Stufen können außerdem alle reversibel sein, obwohl der starke Grenzoperator einseitig wird. Anhang B gibt dafür ein Beispiel mit konstruktiver Vorwärtsabschätzung. Die Frage der Surjektivität über die ganze dortige Familie entspricht LPO. Eine bloße Verstärkung der Logik würde die nicht surjektive Isometrie im stets aktiven Fall nicht in eine surjektive verwandeln. Die stochastische Markov-Annahme über aufeinanderfolgende Emissionen im experimentellen Vergleich hat einen anderen Inhalt als das konstruktiv-logische Markov-Prinzip.

## 8. Weshalb der letzte Schritt zum Einzelereignis offenbleibt

Sei $J$ die Vertauschung der Alternativen auf dem **vollen** Zustand einschließlich Außenraum, inneren Komponenten und Speicher. Für eine deterministische Folge auch nichtlinearer Schritte $T_n$ gelte $JT_n=T_nJ$ und $Jx_0=x_0$. Dann ist $Jx_n=x_n$ bei allen Schritten. Jede linke und rechte Ablesung, die unter $J$ ineinander übergeht, stimmt überein. Das gilt auch für denselben Test auf der gesamten Geschichte und sämtlichen abgefragten Auflösungen. Der Beweis in `PreSymmetry.no_exclusive_history` braucht keine Stetigkeit und keine Grenzwertentscheidung. Sind die feineren Modelle für sich symmetrisch, kann ein symmetrieverträglicher Abschluss allein auch keine Asymmetrie erzeugen.

Für nicht expansive Schritte, einen Anfangsfehler $e_0$, Vertauschungsdefekte $\delta_i$ und einen Auslesefehler $r$ lautet die entsprechende Lückenschranke bei einer 1-Lipschitz-Ablesung

$$
|L_n-R_n|\le e_0+\sum_{i<n}\delta_i+r.
$$

Die Lean-Fassung parametrisiert die Fehlerrelation und verwendet natürliche Fehlereinheiten. Die angegebene reelle Fassung folgt durch dieselbe Dreiecksungleichung. Ein instabiler Verstärker muss separat geschätzt werden. Bei Verstärkung pro Schritt $L_i$ lautet die Rekursion $e_{i+1}\le L_i e_i+\delta_i$. Exakt null bleibt bei exakt symmetrischen deterministischen Schritten null. Kleine, von null verschiedene Störungen können bei Expansion relevant werden.

**Gegenbeispiel zur Übertragung auf reale Präparationen.** Ein Zustand aus Uhr und verborgenem Bit kann lokal beliebig lange beidseitig stumm bleiben, dann genau eine Anzeige dauerhaft einschalten und dennoch global reversibel laufen. Das beweist `PreSymmetry.Hidden.stable_exclusive` zusammen mit den anderen Sätzen des Beispiels. Die Wahl ist dort bereits im Bit enthalten. Gleiche lokale Gewichte, ein symmetrisches Ensemble und ein exakt invariantes einzelnes Gesamtsystem sind drei verschiedene Voraussetzungen. Der Ausschluss betrifft nur die letzte. Ein spontaner Symmetriebruch mit mehreren Lösungen würde zusätzlich einen Nachweis verlangen, weshalb eine konkrete Lösung realisiert wird.

Die drei unabhängigen Aussagen lauten damit

1. **Kontrastverlust** bedeutet, dass ein bestimmter Kreuzterm in der gewählten Auslesung klein wird.
2. **Eindeutige Zuordenbarkeit** bedeutet, dass ein bestimmter regionaler Eintrag eine Alternative ausschließt, falls dieser Eintrag vorliegt.
3. **Exklusivität** bedeutet, dass genau ein solcher Eintrag im Einzelverlauf vorliegt und die anderen fehlen.

Weder 1 noch 2 liefert 3. Das gilt auch bei klassischer Logik. Umgekehrt zeigt das native Beispiel C109, dass ein dunkler Ausgang auch durch vollständige konstruktive und destruktive Interferenz entstehen kann. Das bloße Zählen besetzter Ausgänge ist kein Test auf Dekohärenz.

## 9. Der nächste entscheidende Test für CNNA

Für die weitere Arbeit sollte die zu prüfende Einheit eine gemeinsame Präparation mit innerer Struktur, zwei äußeren Alternativen, austauschfähigem Außenraum und optionaler späterer Registrierung sein. Der erste Lauf endet vor dem Detektorkontakt. Für dieselbe Anfangsfamilie und denselben Schritt müssen die folgenden Größen ausgewertet werden.

| Kontrolle | Erforderliche Aussage | Möglicher Fehlschluss |
|---|---|---|
| Zusammensetzung | Innerer Gram-Fehler, Energiebilanz, Robustheit gegenüber ungleichen Kopplungen | Eine trivial mitgeführte Kopie als Bindung deuten |
| Ort | Interne Herleitung der regionalen Zuordnung, Anker- und Aritätsvergleich | Ordinale Kindnummer als physikalischen Ort festlegen |
| Abgabe | Zeit, abfließende Energie und Außenüberlapp aus demselben Prozess | Energieverlust als Maß für Dekohärenz einsetzen |
| Rückwirkung | Kontrast bei freiem Flug und nach Tausch, obere Schranke für nicht erfasste Rückwege | Produktregel oder Monotonie voraussetzen |
| Einzelereignis | In jedem zulässigen Einzelfall tatsächliche Existenz und Eindeutigkeit gemeinsam nachweisen | Exklusive Testbarkeit mit tatsächlicher Auswahl verwechseln |
| Stabilität | Beim Hinzufügen des Detektors das Überleben oder die nachweisbare Entstehung der Zuordnung zeigen | Jede Ortsfestlegung von vornherein an die Detektorgrenze legen |

Ein noch zu prüfender Ansatz wäre ein gemeinsamer, dynamisch erschöpfbarer Vorrat, bei dem eine erste Übertragung die Zulässigkeit weiterer konkurrierender Übertragungen ändert. Eine Bilanz kann bei Budget $B$ und Mindestkosten $q$ mit $2q>B$ höchstens einen gleichzeitig geschützten Eintrag garantieren, sofern die Kosten additiv, disjunkt und nicht rückführbar sind. Für mindestens einen Eintrag braucht es zusätzlich einen endlichen Fortschrittsnachweis oder einen kontrollierten asymptotischen Schluss. Die Herleitung von Mindestkosten, Sperre und Fortschritt aus derselben Ω-Dynamik bleibt erforderlich. Ein als exklusiv definierter Speicher würde die Schwierigkeit lediglich verlagern.

Der Abgleich mit dem Forschungsstand ergibt offene Anschlussstellen bei CL-176 bis CL-178 und dem partiellen CL-213. CL-241 liegt im geprüften Stand als Kandidat vor. Keine dieser Aufgaben wird durch die vorliegende Notiz als erledigt behandelt. Das Ergebnis gibt uns einen Angriffspunkt vor jedem Ableseapparat, mit exakt benannten Stellen, an denen eine physikalische Zusatzannahme ins Modell gelangen würde.

## 10. Prüfprotokoll der Erstuntersuchung zu 12d90fd7

- Der beim Start ermittelte GitHub-Stand war `12d90fd7405d18a7d2deaa7aa388f89db20222a1`, Baum `c74afb4d49dfe9f7b27c51405e0f22f04a2d6eab`. Gegenüber der vorherigen Kopie änderten sich Kandidatenmaterial für CL-241 und dessen Ereignis. Die herangezogenen integrierten Lean-Quellen blieben gleich. Eine separate Kopie wurde anhand des Synchronisierungspakets aufgebaut. Die Katalogprojektion wurde mit null Konflikten neu erzeugt. Sechzehn gezielt abgefragte Aufgaben und die Suchbegriffe sind dem Paket beigefügt.
- Lean 4.35.0. Die 44 ausgewählten vorhandenen Zielmodule wurden in zwei Gruppen von 32 und zwölf Modulen nach Entfernen der jeweiligen Zieldateien neu gebaut. Der Abhängigkeitscache wurde genutzt. Alle 44 wurden mit `leanchecker` nachgeprüft. Die statische Prüfung meldete 2.765 native und 719 Vergleichsmodule. Sie ist kein vollständiger Kernel-Replay.
- Zwei unversiegelte Beweisdateien mit 27 Sätzen zu Überlapp, Rest und Ω-Moden sowie 16 Sätzen zur Symmetrie und ihren Grenzen. Beide mit Warnungen als Fehler kompiliert und mit `leanchecker` geprüft. 78 Axiomabfragen, davon 43 neue und 35 bestehende Sätze. Nur `propext`, `Quot.sound` oder keine Axiome wurden gemeldet. Die Ergebnisse sind lokale technische Prüfungen. Eine unabhängige Projektfreigabe liegt nicht vor.
- 1.536 rationale Profilpaarvergleiche, 800 Vergleiche der Schnitte, 1.296 Vorzeichen- und Wegfolgekontrollen, 3.124 endliche Folgen für den Radialtest, 4.320 rationale Zustandszeiten mit oder ohne Rückkopplung, 264 Kontrollen für symmetrische Abgabe, 1.792 Restpaare und 1.014 Interpolationspaare sowie zusätzliche Umkehrtests. Sechs Gitter für die Rückkehrdynamik wurden numerisch verglichen. Unterläufe bei sehr kleinen positiven Gleitkommazahlen bedeuten keine exakten Nullen.
- Die interaktive Beilage führt die Modelle aus Abschnitten 5 und 6 mit frei wählbaren Parametern vor. JavaScript mit simulierten Anzeigeelementen durchlief 324 Bedienkonfigurationen. Für 180 Vergleiche mit Dezimalrechnung war der maximale skalierte Fehler kleiner als $1{,}5\cdot10^{-15}$. Die beiden SVG-Diagramme wurden gerendert. Ein durchgehender Test in einem echten Browser war in dieser Umgebung nicht möglich.
- Bei der Erstprüfung lagen die Entwürfe außerhalb des Hauptprojekts. Zur späteren Erfassung der offenen Aufgaben siehe die [Zuordnung](../../OMEGA_RESEARCH.md). Allgemeine Sätze zur vollen Automorphismengruppe, physikalische Markierungen, die beiden Speichergruppen sowie die analytischen Grenzübergänge in den Anhängen sind durch die genannten Lean-Sätze nicht als Ganzes formalisiert.

Im Folgenden stehen die technischen Anhänge. Jeder Anhang definiert seine lokalen Bezeichnungen neu. Insbesondere entspricht die Restamplitude $c$ des Abgabemodells in Anhang A dem $r$ aus Abschnitt 3. Sie muss mit dem räumlichen Nachbarüberlapp aus Abschnitt 4 nicht übereinstimmen.

## Anhang A · Moden, Abgabe und Rückkehr

**Geltung.** Neue analytische Folgerungen aus der auf `2a715c2a` und `12d90fd7` abgeglichenen Quellstruktur. Die Formeln für das kombinierte Modell sind nicht als Lean-Sätze verifiziert. „Emission“ meint die Übertragung von Normquadrat aus einem lokalen Modenpaar in orthogonale, auslaufende Moden. „Weg“ meint zunächst ein logisches Zweizustandssystem. Eine physikalische Identifikation mit thermischen Photonen, Ort, Energie oder Zeit ist offen.

### 1. Konstruktion auf existierenden Kantenmoden

Im Raum `OmegaHaarNamedEnergyCompletion p` fixiere eine zulässige `FFLateralSite` mit Knoten $v$. Die sechs Marken an $v$ entsprechen dem Aritätsindex 4. Für die Moden $e_{i,j}$ aus `ffDRPReleaseMode` ist $i$ die Marke, $j$ das Alter. Die Familie ist orthonormal. Der Schnitt `ffBufferRead` zur Marke $i$ erhält ihre eigenen Moden und löscht die der anderen Marken. Schreibe $E_i$ für die Energie dieses Schnitts. Es genügen

$$
R=e_{0,0}+e_{1,0},\qquad A=e_{0,0}-e_{1,0},\qquad M_j=e_{2,j}+e_{4,j}.
$$

Diese Vektoren sind paarweise orthogonal mit Normquadrat 2. Die bestehende paarweise Verschiebung $D$ mit Ausgängen 2 und 4 und Eingängen 3 und 5 fixiert $R,A$ und verschiebt $M_j$ nach $M_{j+1}$. Die Eingänge sind in unserer Präparation leer.

Für $0\le c<1$, $s\ge0$, $c^2+s^2=1$ wähle das vorhandene Spiegelungsrezept

$$
v_c=(1-c)A-sM_0,\qquad
F_c x=x-\frac{\langle v_c,x\rangle}{2(1-c)}v_c,\qquad U_c=DF_c.
$$

Wegen $\|v_c\|^2=4(1-c)$ ist $F_c$ eine orthogonale Spiegelung. Sie tauscht für $c=0$ genau wie das vorhandene Freisetzungsgatter $A$ und $M_0$. Allgemein sind $F_c A=cA+sM_0$ und $F_c M_0=sA-cM_0$. Die Moden $R$ und $M_j$ mit $j>0$ bleiben unter $F_c$ fest. Der Fall $c=1$ ohne Freisetzung ist getrennt durch $U=D$ auf den hier präparierten Zuständen zu realisieren. Die Kopplung $c$ ist eine zusätzliche Wahl.

Aus $x_0=aR+dA$ wird durch dieselbe Operation in jedem Takt

$$
x_n=aR+d\left(c^n A+s\sum_{j=1}^n c^{n-j}M_j\right).
$$

Dies folgt durch Einsetzen und Indexverschiebung. Die äußere Energie ist $2d^2(1-c^{2n})$. Die gesamte Energie bleibt $2(a^2+d^2)$. Es gibt keine nachträgliche Löschung und keine mitlaufende externe Umschaltung.

### 2. Ein festes Interferenzexperiment und seine Grenze

Verwende bei jeder Ablesung dieselben Summen $I_+=E_0+E_2$ und $I_-=E_1+E_4$. Dann gilt exakt

$$
I_\pm=(a\pm dc^n)^2+d^2(1-c^{2n})
      =a^2+d^2\pm2ad c^n.
$$

Für eine relative Vorzeichenumkehr von $d$ tauschen die Ausgänge. Der Zweipunktkontrast eines Ausgangs beträgt $2|ad|c^n/(a^2+d^2)$ bei positiver Gesamtenergie. Bei $a=d=1,c=3/5$ ergibt sich nach einem Takt $(16/5,4/5)$ und asymptotisch $(2,2)$. Die Gewichte der beiden logischen Alternativen bleiben $a^2,d^2$ bis auf einen gemeinsamen Normierungsfaktor. Die Freisetzung hält die von $A$ ausgehende Alternative vollständig im erweiterten Sektor. Die Energie im eigentlichen Quellenpaar $e_{0,0},e_{1,0}$ schrumpft dagegen. Wer ausschließlich dieses Paar misst, erhält andere Kontraste.

Eine genaue Faktorisierung ist **möglich**. Als orthonormale logische Basis wähle bei leerer Umgebung $R/\sqrt2,A/\sqrt2$ und für Umgebungsmarke $j$ die beiden Vektoren $(e_{2,j}-e_{4,j})/\sqrt2,M_j/\sqrt2$. Hier ist „leer“ ein eigener Index, verschieden von $j=0$. Dann sind die Summen $I_\pm$ im betrachteten Raum gerade die Energien der symmetrischen und antisymmetrischen Kombination, summiert über die Umgebungsmarken. Die bezüglich dieser Zerlegung reduzierte Matrix ist

$$
\rho_n=\frac{1}{a^2+d^2}\begin{pmatrix}a^2&ad c^n\\ad c^n&d^2\end{pmatrix}.
$$

So entsteht die Dämpfung unmittelbar aus einer einzigen Ω-Entwicklung. Die Aufteilung in logische Alternative und Umgebung ist eine gewählte Zuordnung von Moden. Der räumliche Träger der beiden Ausgangskombinationen $R,A$ ist sogar derselbe. Eine Spur über Umgebungsmarken ist eine Einschränkung der verfügbaren Observablen. Sie ist von der bloßen Vektorprojektion auf das Quellenpaar zu unterscheiden. Es folgt weder ein konkreter Ortsweg noch die Auswahl eines Einzelergebnisses.

#### Gegenprobe mit zwei getrennten Markenblöcken und gleicher Abgabe

Derselbe Baukasten erlaubt eine symmetrische Variante. Verwende zwei disjunkte Sechserblöcke am selben Knoten, also zwölf Marken. Im Block $b$ erhalten die sechs oben verwendeten Marken den Zusatz $6b$. Die allgemeine Konstruktion mit `ffBufferMode` und `FFLateralSite` erlaubt die entsprechende Arität. Der Zweig $b$ beginnt auf $A_b$. Beide reflektieren mit identischem $c,s$, der erste koppelt an $M_{0,j}$, der zweite an

$$
\widetilde M_{1,j}=p M_{1,j}+q(e_{10,j}-e_{8,j}),\qquad p^2+q^2=1.
$$

Die zwei Summanden vor Skalierung sind orthogonal und besitzen dasselbe Normquadrat. Beide werden von der paarweisen Verschiebung gleich transportiert. Somit gibt jeder normierte Zweig bis Schritt $n$ genau den Anteil $1-c^{2n}$ ab. Das ist von $p$ unabhängig.

Als Analysator $X$ vertausche jeweils die entsprechenden Einzelmoden beider Blöcke. Jeder dieser endlich vielen Tausche auf einem endlichen Altersfenster ist eine Rangspiegelung mit $v=e_i-e_k$ und Faktor 1. Für einen vorab gewählten Horizont genügen alle darin erreichbaren Altersplätze. Auf dem abgeschlossenen Modenspann ist die über alle Altersstufen definierte Vertauschung isometrisch definiert. Mit $x_0=aA_0+dA_1$ folgt für $x_n$ durch Orthogonalität der Alter

$$
\frac{\langle x_n,Xx_n\rangle}{\langle x_n,x_n\rangle}
=\frac{2ad}{a^2+d^2}\left[c^{2n}+p(1-c^{2n})\right].
$$

Die linke Seite ist die normierte Energiedifferenz der beiden Projektionen $(I\pm X)/2$. Bei gleicher Abgabe bleibt für $p=1$ das gesamte Signal erhalten. Für $p=0$ fällt es mit $c^{2n}$ ab. Bei $p=-1$ kann es durch null gehen und mit umgekehrtem Zeichen zurückkehren. Die von den beiden Blöcken emittierten Profile stimmen dann bis auf ein Vorzeichen überein. Damit trennt das Modell die Energieabgabe von der Unterscheidbarkeit der normierten Profile. Die Wahl der korrespondierenden Marken im Analysator ist hier explizit. Die beiden Markenblöcke sind regional unterscheidbar, ihre Gleichsetzung mit räumlichen Wegen ist weiterhin offen.

### 3. Zusammengesetzte Anregung und Störung ihrer inneren Beziehungen

Für $r$ innere Komponenten genügen $6r$ Marken an einem gemeinsamen Knoten. Ersetze jede Marke $i$ durch $6\ell+i$ für $0\le\ell<r$. Die allgemeinen `ffBufferMode` und `FFLateralSite` erlauben diese Wahl bei gemeinsamer Arität $6r$. Die Schritte für verschiedene Blöcke fixieren die jeweils anderen Moden. Die Eingabe $\sum_\ell u_\ell(aR_\ell+dA_\ell)$ mit $\sum u_\ell^2=1$ behält bei identischen Kopplungen und leeren Eingängen in jedem Ausgabekanal exakt dasselbe innere Profil $u$. Das ist die Erhaltung einer kodierten Zusammensetzung. Eine rückstellende Bindungskraft wird dadurch nicht erklärt.

Die Robustheit lässt sich prüfen. Für zwei Komponenten $i,k$ auf dem freisetzenden Zweig und $c_i,c_k<1$ ist der Überlapp der normierten Profile aus Quellenrest und allen Altersstufen

$$
L_{ik}(n)=(c_i c_k)^n+s_i s_k\frac{1-(c_i c_k)^n}{1-c_i c_k}.
$$

Denn die Alterskomponenten bilden eine geometrische Summe. Für $c_i=e^{-\gamma_i h}$, $c_k=e^{-\gamma_k h}$ mit positiven Raten und $t=nh$ folgt

$$
1-L_{ik}(t)=
\frac{(\sqrt{\gamma_i}-\sqrt{\gamma_k})^2}{\gamma_i+\gamma_k}
\left(1-e^{-(\gamma_i+\gamma_k)t}\right).
$$

Bei der Reduktion über die Altersmarken ist dies die relative Schwächung des entsprechenden inneren Kreuzterms im freisetzenden Zweig. Die Abweichung ist quadratisch in der Differenz der Wurzeln der Raten. Damit ist messbar, wie genau zwei Komponenten gleich koppeln müssen, damit äußere Unterscheidbarkeit und innere Kohärenz auseinanderfallen können. Bei nur einem Teil der Komponenten gibt es keine Veranlassung, die Gleichheit aller Kopplungen ohne eigenen Beweis anzunehmen.

### 4. Zeitverfeinerung ohne Rückweg

Die Konsistenz zweier Halbschritte mit einem Grobschritt auf der Quellenamplitude erzwingt $c_h=c_{h/2}^2$. Wir setzen wie in §5.1 zusätzlich die stationäre Zusammensetzung der Quellenamplituden bei ausbleibender Rückkehr und Stetigkeit voraus. Bei $0<c_1<1$ liefert wiederholtes positives Wurzelziehen die Werte bei $2^{-m}$, deren ganzzahlige Potenzen geben alle nichtnegativen dyadischen Zeiten. Die stetige Fortsetzung ist $c_t=e^{-\gamma t}$ mit $\gamma=-\log c_1$ in den gewählten Zeiteinheiten. Der Fall $c_1=0$ erzwingt bei dieser Regel einen Sprung und besitzt keine stetige Fortsetzung am Ursprung.

Die Gitter passen auch für die auslaufenden Moden zusammen. Behalte $R,A$ bei und bilde für $j\ge1$

$$
M_j\longmapsto
\frac{c_{h/2}M_{2j-1}+M_{2j}}{\sqrt{1+c_{h/2}^2}}
$$

ab. Die paarweise disjunkten Blöcke machen dies isometrisch. Wegen $s_h=s_{h/2}\sqrt{1+c_{h/2}^2}$ geht der ganze Zustand eines Grobschritts in den Zustand nach zwei Feinschritten über. Auf den erreichbaren Bahnen ergibt sich

$$
\|x_t-x_u\|^2=4d^2(1-e^{-\gamma|t-u|})\le4d^2\gamma|t-u|.
$$

Dies folgt aus der Isometrie und dem Skalarprodukt mit dem Anfangszustand. Ein rationaler oberer Rand für $4d^2\gamma$ gibt unmittelbar einen Stetigkeitsmodulus. Die Vervollständigung erfolgt nach Transport zwischen den Gittern. Die bloße Folge immer schneller ausgeführter Schritte im untransportierten Ω-Raum hätte diese Aussage nicht geliefert.

### 5. Ein einziger zusätzlicher Tausch bewirkt ein Echo

Wähle die vorhandene `ffDRPDelayCell` mit $M_N,M_0$, $N\ge1$. Sie vertauscht diese Moden und lässt alle dazu orthogonalen Moden fest. Hänge den Tausch $G_N$ bei **jedem** Schritt an, also $U_{c,N}=G_NU_c$. Es handelt sich um eine Modellvariante mit geschlossenem Rückweg. Dieser Tausch zwischen weit auseinanderliegenden Moden ist nicht aus einem Lokalitätsgesetz hergeleitet.

Im freisetzenden Zweig schreibe $\alpha_n$ für den Koeffizienten von $A$, $b_n$ für den im Schritt $n\to n+1$ auslaufenden Koeffizienten vor der Verschiebung. Mit $\alpha_0=1$, $b_n=0$ für $n<0$ gilt exakt

$$
\alpha_{n+1}=c\alpha_n+s b_{n-N},\qquad b_n=s\alpha_n-c b_{n-N}.
$$

Der Speicher hat die Altersplätze $1,\ldots,N-1,0$, wobei Platz 0 das Alter $N$ trägt. Die Intensitäten bleiben $I_\pm=a^2+d^2\pm2ad\alpha_n$. Bis einschließlich Schritt $N$ sind sie von denen des offenen Modells ununterscheidbar. Danach gilt

$$
\alpha_{N+k}=c^{N+k}+k(1-c^2)c^{k-1},\qquad 1\le k\le N.
$$

Für $c=0$ kehrt der vollständige Anfangszustand nach $N+1$ Schritten zurück. Kein endlicher Vorlauf der beiden Intensitäten schließt somit alle späteren Rückläufe aus. Dies gilt für die hier gegebene Familie verschiedener Dynamiken. Speichermessungen könnten sie früher unterscheiden.

### 6. Auch bei stetiger Zeit bleibt das Echo erhalten

Setze $h=\tau/N$, $c=e^{-\gamma h}$, $\gamma,\tau>0$. Für $t=nh$ und $0\le t\le T$ sei $K$ eine ganze obere Schranke für $T/\tau$. Eine explizite Grenzfunktion mit endlicher Summe ist

$$
\alpha(t)=e^{-\gamma t}+
\sum_{p=1}^{\lfloor t/\tau\rfloor}e^{-\gamma x_p}
\sum_{j=1}^p {p-1\choose j-1}(-1)^{p-j}
\frac{(2\gamma x_p)^j}{j!},\quad x_p=t-p\tau.
$$

Der erste Rücklauf liefert auf $[\tau,2\tau]$ den Zusatz $2\gamma(t-\tau)e^{-\gamma(t-\tau)}$. Für $\gamma\tau=1$ beträgt die Amplitude $e^{-1}$ bei $\tau$ und $e^{-2}+2e^{-1}\simeq0{,}8711$ bei $2\tau$. Der offene Verlauf hätte dort nur $e^{-2}\simeq0{,}1353$ geliefert.

**Herleitung und Fehlerschranke.** Die formale erzeugende Reihe von $\alpha_n$ ist

$$
\frac{1+cz^N}{1-cz+(c-z)z^N}
=\frac{1}{1-cz}+\sum_{p\ge1}s^2 z^{pN+1}\frac{(z-c)^{p-1}}{(1-cz)^{p+1}}.
$$

Entwickle $z-c=-c(1-cz)+s^2 z$. Für jedes $p$ erhält man den diskreten Summanden obiger Grenzformel, indem man $(2\gamma x_p)^j$ ersetzt durch

$$
e^{-\gamma h(p-j)}
\left(\frac{2\sinh(\gamma h)}{h}\right)^j
\prod_{r=0}^{j-1}(x_p-rh).
$$

Bei zu wenigen Gitterschritten nach dem Umlauf ist das Produkt exakt null. Für festes $x_p$ verschwindet nach Summation über $j$ der lineare Term in $h$. Der Beitrag $-\gamma(p-j)$ des Exponentialfaktors zum $j$-ten Term wird durch den linearen Anteil des Produkts im $(j+1)$-ten aufgehoben, da $\binom{p-1}{j}/\binom{p-1}{j-1}=(p-j)/j$. Die Potenzreihe von $\sinh(\gamma h)/h$ ist gerade. Das Argument gilt auch bei $x_p=0$ durch die Polynomidentität.

Für $0<h\le H$ folgt durch absolute Majorisierung aller Potenzreihenkoeffizienten ab Ordnung zwei bei $H$

$$
|\alpha_n-\alpha(nh)|\le
\left(\frac hH\right)^2
\sum_{p=1}^{K}\sum_{j=1}^p
\frac{\binom{p-1}{j-1}}{j!}e^{\gamma H(p-j)}
\left(\frac{2\sinh(\gamma H)}{H}\right)^j
(T+jH)^j.
$$

Die Schranke ist konservativ, aber aus positiven oberen Daten berechenbar. Für konstruktive reelle Zeitwerte kann man bis $K$ summieren und $x_p$ durch $\max(0,t-p\tau)$ ersetzen. Alle Beiträge am Rand sind null. Eine exakte Entscheidung über Gleichheit mit einem Rücklaufzeitpunkt wird entbehrlich.

Die Formel entspricht für das skalierte Ausgangssignal $y(t)=\sqrt{2\gamma}\sum_{k=0}^{\lfloor t/\tau\rfloor}(-1)^k\alpha(t-k\tau)$ der zeitverzögerten Dynamik

$$
\alpha'(t)=-\gamma\alpha(t)+\sqrt{2\gamma}\,y(t-\tau),\qquad
y(t)=\sqrt{2\gamma}\alpha(t)-y(t-\tau),
$$

mit leerer Vorgeschichte von $y$. Die Ableitung ist intervallweise zu verstehen. Einsetzen der endlichen Summen und die Identität $\sum_{r=j}^{p-1}\binom{r-1}{j-1}=\binom{p-1}{j}$ geben die erste Gleichung. Die Energiegleichung $\alpha(t)^2+\int_{t-\tau}^t y(u)^2\,du=1$ folgt durch Differenzieren auf den offenen Intervallen und Stetigkeit. Das Grenzsystem behält also die auslaufende Energie und das Gedächtnis. Die quadratische Fehlerschranke bezieht sich auf die Quellenamplitude am Gitter, nicht auf den gesamten verschobenen Speicher.

Für das ganze Speicherprofil lässt sich ebenfalls ein Fehler angeben. Setze $\beta=\sqrt{2\gamma}$, $\beta_h=s/\sqrt h$ und nenne die obige Schranke $C_T h^2$. Dem Altersplatz $j=1,\ldots,N$ entspricht auf $((j-1)h,jh]$ der Wert $b_{n-j}/\sqrt{h}$, für $j=N$ am Platz 0. Das ist isometrisch. Durch Iteration der Rekursion gilt

$$
\frac{b_m}{\sqrt h}=\beta_h\sum_{k=0}^{\lfloor m/N\rfloor}(-c)^k\alpha_{m-kN}
\quad (m\ge0).
$$

Es gilt $c\beta\le\beta_h\le\beta$ durch Integration von $e^{-2\gamma t}$ über $[0,h]$. Wegen Energieerhaltung sind $|\alpha_n|,|\alpha(t)|\le1$. Auf $[0,T]$ sind daher $|y|\le(K+1)\beta$ und $|\alpha'|\le L=(2K+3)\gamma$ auf den glatten Teilintervallen. Die Stetigkeit von $\alpha$ gibt dieselbe Lipschitzschranke über die Intervallgrenzen hinweg. Die Sprünge von $y$ liegen auf Gittergrenzen. Im Vergleich des Altersprofils mit $y(nh-\cdot)$ beträgt der Fehler pro Zelle fast überall höchstens

$$
\beta(K+1)\left[C_T h^2+((K+1)\gamma+L)h\right].
$$

Dies folgt termweise aus $1-c^k\le k\gamma h$, der Abweichung von $\beta_h$ und dem Zeitversatz von höchstens $h$. Der $L^2$-Fehler des Speichers ist durch diesen Ausdruck mal $\sqrt\tau$ begrenzt. Für den vollen Zustand muss man Quell- und Speicherfehler quadratisch zusammensetzen und mit $\sqrt 2|d|$ multiplizieren. Die Rechnung liefert somit starke Konvergenz auf den präparierten Bahnen in der angegebenen gemeinsamen Darstellung.

Die Normstetigkeit der ganzen präparierten Bahn im gemeinsamen Raum von Quellenwert und Speicherprofil $y(t-\cdot)$ auf $[0,\tau]$ lässt sich ebenfalls kontrollieren. Für $0\le u\le t$ hat die Differenz der um $t-u$ versetzten Lösungen ab Zeit 0 konstante Gesamtenergie, da beide denselben linearen Gleichungen genügen. Für $t-u\le\tau$ folgt damit dieselbe Schranke $4d^2\gamma(t-u)$ wie im offenen Modell für das Normquadrat in der ursprünglichen Skalierung. Dies liefert einen kontinuierlichen Kandidaten auf den präparierten Bahnen. Weder eine Auswahl dieser Zeit durch Ω noch ein allgemeiner Kontinuumsbeweis für alle Ω-Zustände folgt daraus.

### Quellanker und Gegenrechnung

Alle Pfade liegen unter `PHASE_III/` im Projekt `antaris82/CNNA-Research` auf `12d90fd7405d18a7d2deaa7aa388f89db20222a1`. Die aufgelisteten Dateien sind bytegleich mit den Quellen auf `2a715c2a3495aa34b7fbce52966cab082921e9e3`.

- `Phase3_0172/GenesisBilateralBuffer.lean` mit `ff_buffer_arm_gram`. `Phase3_0172/GenesisLateralNamed.lean` mit `ff_lateral_limit_arrows`. `Phase3_0174/GenesisPairedLateralEntry.lean` mit `ff_lateral_other_cut_fixed`.
- `Phase3_0175/GenesisExteriorOutlet.lean` mit `ffOutletRankReflection`, `ff_outlet_rank_pair` und `ff_outlet_rank_pass`.
- `Phase3_0184/GenesisDRPProtectedBridge.lean` mit `ffDRPRegisterSite`. `Phase3_0185/GenesisDRPDelayDilation.lean` mit `ff_drp_delay_cell_action` und `ff_drp_delay_cell_pair`.
- `Phase3_0185/GenesisDRPPhaseRelease.lean` mit `ff_drp_phase_release_round_ready`, `ff_drp_phase_release_round_armed`, `ff_drp_phase_release_round_old`, `ff_drp_phase_release_energy_read`. Diese vorhandenen Sätze betreffen den offenen Spezialfall $c=0$.
- `Phase3_0185/GenesisDRPReservoirPhase.lean` mit `ff_drp_fuel_phase_equal_preparation`, `ff_drp_binary_ternary_fuel_emits_by_phase`, `ff_drp_fuel_release_exact_balance`. Das ist eine weitere Quelle für phasenabhängige Freisetzung. Eine autonome Verbindung ihrer Parameter mit $c$ ist offen.

`tests/check_emission_omega.py` vergleicht 4.320 Zeitpunkte mit rationaler Arithmetik, insbesondere die explizite Speicherverschiebung und die Koeffizientenformel. Hinzu kommen 264 rationale Prüfungen der symmetrischen Variante. Für $\gamma=\tau=1$ folgen sechs numerische Gittervergleiche bis $4\tau$. Das ist eine Kontrolle der angegebenen Reduktion. Der Code rechnet keine molekularen Daten nach.

## Anhang B · Vervollständigung und logische Stärke

Die hier verwendeten Quellen sind auf `2a715c2a` und `12d90fd7` identisch. Die folgenden Sätze sind eigenständige analytische Ableitungen. Die verwendeten Moden sind in CNNA definiert. Die Folge der Drehungen und der unten gewählte Ausleser sind Zusatzkonstruktionen. Es ist offen, ob die autonome Ω-Dynamik beides erzeugt.

### 1. Konstruktiver Test auf den vorhandenen Ω-Moden

Fixiere eine Achsenposition $z$ und schreibe $e_{b,i}=\mathrm{ffAutoDualPrecursor}(z,b,i+1)$, $b\in\{0,1\}$. Die Familie ist orthonormal. Das garantiert `PHASE_III/Phase3_0154/SharedRecordFiniteHistory.lean` mit `ff_aut_dual_precursor_gram`. Die endlichen Kombinationen werden durch `ffHistoryState`, `ff_hist_pair` und `ff_hist_exact_energy` kontrolliert. Für die Analysis verwenden wir den metrisch vervollständigten Spann der benannten endlichen Koeffizientenfolgen. Damit ist eine endliche Approximation zu jeder Genauigkeit Teil der Beschreibung.

Der erste Kanal bleibt im Zustand $e_{0,0}$. Im zweiten schreiben wir $e=e_{1,0}$ und $s_n=\sum_{k=1}^{3}e_{1,3n+k}$. Am Schritt $n$ dreht $R_n$ nur die Ebene von $e,s_n$. Es gilt

$$
R_ne=(e+s_n)/2,\qquad R_ns_n=(-3e+s_n)/2.
$$

Auf dem orthogonalen Komplement wirkt die Identität. Wegen $\|s_n\|^2=3$ bleibt die Gram-Matrix $\mathrm{diag}(1,3)$ genau erhalten. Die drei neuen Moden sind orthogonal und werden später nicht mehr benutzt. Das ist eine explizite Annahme ausbleibender Rückkehr. Der Schritt zerlegt die Restamplitude verlustfrei in vier gleiche Beiträge. Er setzt keinen zufälligen Zweig fest. Die Viererwahl illustriert eine Möglichkeit. Die Arithmetik hängt an dieser Wahl, die logische Trennung benötigt keine besondere Viererphysik.

Als Testeingabe diene ein beliebiger Boolstrom $p$. Schritt $n$ ist aktiv, falls die Bits $0,\ldots,n$ alle falsch sind. Sonst wirkt die Identität. Schreibe $T_n$ für diesen Schritt, $U_0=I$, $U_{n+1}=T_nU_n$, $y_n=U_ne$ und $c_n=\langle e,y_n\rangle$. Bei $d_n$ aktiven Schritten vor Stufe $n$ folgt durch Induktion

$$
y_n=2^{-d_n}e+\sum_{j<d_n}2^{-j-1}s_j,\qquad c_n=2^{-d_n}.
$$

Damit ist $\|y_n\|^2=4^{-d_n}+3\sum_{j<d_n}4^{-j-1}=1$. Für die beiden Komponenten des Zustands $e_{0,0}+y_n$ ergeben sich bei Normierung der quadratischen Auslesung mit $1/2$ immer die Kanalgewichte $1/2,1/2$. Der koordinatenweise Tausch $X e_{b,i}=e_{1-b,i}$ hat den Auslesewert $c_n$ gegenüber null bei weggelassenen Kreuztermen. Das folgt direkt durch Ausmultiplizieren. Allgemeiner liefert die auf beiden Kanälen identisch über den Index $i$ summierte Zweikanalauslesung die Matrix

$$
G_n=\tfrac12\begin{pmatrix}1&c_n\\c_n&1\end{pmatrix}.
$$

Der Index $i$ ist eine unaufgelöste Markierung. Seine Deutung als abgestrahlte Umweltinformation und die Deutung von $b$ als räumliche Alternative sind offen. Die Form der Kreuzterme stimmt mit `cnna113_coherence_defect` in `PHASE_III/Phase3_0115/RegionalCoherence.lean` überein. Für $X$ wird hier keine Zugehörigkeit zur erzeugten regionalen Algebra beansprucht. Die ursprüngliche Richtung bleibt durch die inverse endliche Drehfolge exakt rekonstruierbar.

### 2. Vollständigkeit mit expliziter Schranke

Für $m\ge n$ liefert die orthogonale Zerlegung

$$
\|y_m-y_n\|^2=(c_n-c_m)^2+c_n^2-c_m^2=2c_n(c_n-c_m)\le 2\cdot4^{-n}.
$$

Denn falls bis Stufe $n$ bereits angehalten wurde, ist die Distanz null. Andernfalls gilt $c_n=2^{-n}$. Der Nachweis erfordert nur einen endlichen Test. Somit existieren ein benannter Grenzzustand $y_\infty$ und ein Restwert $c_\infty$ mit $|c_n-c_\infty|\le 2^{-n}$. Für den quadratischen Zustandsfehler $2^{-a}$ genügt $n=\lceil(a+1)/2\rceil$. Die Orientierung an einem mitgelieferten Modulus entspricht `Interfaces/LocalGlobalBridge/Rootless_Global/G548HaarCompletionDiagonal.lean`, Satz `omegaHaarCompletion_complete_of_named`. Ein nativer Übertrag auf Quotienten benötigt die benannten Repräsentanten der Stufen.

Es gibt sogar eine stetige Interpolation auf dem **gewählten** Zeitgitter $t_n=1-2^{-n}$. Auf $[t_n,t_{n+1}]$ sei $u=(t-t_n)/(t_{n+1}-t_n)$. Im aktiven Schritt ersetze $R_ne$ durch

$$
v_n(u)=\frac{3-u^2}{3+u^2}e+\frac{2u}{3+u^2}s_n.
$$

Die zweite Spalte ist $-3b e+a s_n$ für $v_n=ae+bs_n$. Das ist eine orthogonale Drehung mit rationalen Koeffizienten für rationale $u$. Es gelten $v_n(0)=e$, $v_n(1)=R_ne$ und

$$
\|v_n(u)-v_n(w)\|^2=\frac{12(u-w)^2}{(3+u^2)(3+w^2)}.
$$

Die aktive Amplitude ist $2^{-n}$, die Intervalldauer $2^{-n-1}$. Der Zustandspfad ab $e$ ist daher global Lipschitz mit Konstante $4/\sqrt3$ und besitzt einen konstruktiven Endwert. Dieselbe Abschätzung gelingt zuerst auf rationalen Zeiten und dann durch dichte Fortsetzung. Die Anhäufung unendlich vieler Schritte in endlicher Zeit ist eine Modellwahl. Das Beispiel leitet weder eine absolute Uhr noch eine autonome Gruppe her.

### 3. Warum die Logik erst bei der Entscheidungsfrage sichtbar wird

Aus den Schranken folgt konstruktiv

$$
c_\infty=0\ \Longleftrightarrow\ \forall j,\ p_j=0,\qquad
c_\infty>0\ \Longleftrightarrow\ \exists j,\ p_j=1.
$$

Bei einem Treffer $j$ gilt $c_\infty\ge2^{-j}$. Aus einer positiven Untergrenze $q$ folgt ein endlicher Suchschnitt $2^{-n}<q$. Ein bis dahin stiller Strom hätte Grenzwert höchstens $2^{-n}$. Daher gilt für die **universellen** Aussagen über diese Familie die folgenden Äquivalenzen im propositionalen Sinn.

| Aussage | Stärke |
|---|---|
| Benannter Grenzzustand, Fehlerkontrolle und stetiger Zustandspfad | explizit konstruktiv |
| $c_\infty=0$ oder $\neg(c_\infty=0)$ | äquivalent zu WLPO |
| Aus $\neg(c_\infty=0)$ folgt eine positive Untergrenze | äquivalent zum Markov-Prinzip |
| $c_\infty=0$ oder $c_\infty>0$ | äquivalent zu LPO |

Grundlage sind die Definitionen in `Foundation/Completions/TreeAnalysis/ApartnessStrength.lean` und `SupremumScope.lean`. Dieselbe logische Unterscheidung ist für regionale Auslesungen bereits in `PHASE_III/Phase3_0222/CL220RegionalLogic.lean` mit `decide_iff_wlpo`, `witness_iff_markov`, `resolve_iff_lpo` bewiesen. Hier ist bemerkenswert, dass **jede** Folge den gleichen wirksamen Konvergenzmodulus besitzt. Selbst damit ist die exakte Nullfrage nicht allgemein entschieden.

Bei einem durchgehend falschen Strom ist $c_n>0$ auf jeder endlichen Stufe und $c_\infty=0$. Dann ist $G_\infty=I/2$. Der Grenzwert hat beide Gewichte bewahrt. Jeder einseitige normierte Zustand hätte in mindestens einer Kanalauslesung einen um $1/2$ abweichenden Wert. Selbst klassische Logik erzeugt aus dieser Konstruktion kein exklusives Ereignis.

### 4. Grenzfall der Zeitumkehr

Für jeden endlichen Eingabevektor $x$, dessen letzte verwendete Dreiergruppe vor $N$ liegt, wirkt ab $N$ nur noch seine aktuelle Restamplitude weiter. Für $m\ge n\ge N$ folgt

$$
\|U_m x-U_n x\|\le\sqrt2\,2^{-(n-N)}\|x\|.
$$

Ist vor $n$ angehalten worden, verschwindet die Differenz. Andernfalls wurde die Restamplitude seit $N$ pro Schritt halbiert. Für beliebige benannte $x$ mit endlicher Approximation $x_N$ kommt höchstens $2\|x-x_N\|$ hinzu, rechts steht dann $\|x_N\|$. Es existiert somit ein starker isometrischer Grenzoperator $U_\infty$ mit zustandsabhängiger Fehlerkontrolle. Die gleiche Argumentation erfasst die interpolierten Zwischenwerte, weil deren Verschiebung von $e$ höchstens eins beträgt.

**Satz.** $U_\infty$ ist genau dann surjektiv, wenn ein wahres Bit auftritt. Beim Treffer endet die Folge mit einem endlichen orthogonalen Produkt. Umgekehrt genüge schon $U_\infty x=e$. Wähle $n$, sodass $U_n x$ und $U_{n+1}x$ beide Abstand kleiner $1/3$ von $e$ haben. Bei aktivem Schritt folgte

$$
1=\|R_ne-e\|\le\|e-U_nx\|+\|U_{n+1}x-e\|<2/3.
$$

Der endliche Test bis einschließlich $n$ findet also ein wahres Bit. Bei dauernder Stille bleibt der Abstand aufeinanderfolgender Operatoren in Operatornorm mindestens eins, denn $\|(U_{n+1}-U_n)U_n^{-1}e\|=1$. In diesem Fall gilt auch $\langle U_n^{-1}e,U_{n+1}^{-1}e\rangle=1/2$. Die inversen Bilder sind nicht Cauchy.

Das entscheidet die Unterscheidung zwischen einer stetigen Zustandsfortsetzung und einer reversiblen globalen Zeitentwicklung. Der Endpunkt dieser Verfeinerung kann auf demselben vervollständigten Modenraum kein Element einer Gruppe sein, falls alle Schritte aktiv bleiben. Bei einer zusätzlichen stetigen Umkehrbarkeitsforderung müssen auch die Rückwärtsfolgen kontrolliert werden. Die Aussage bezieht sich nur auf dieses Protokoll und sein Zeitgitter.

### 5. Gegenprobe ohne Restschranke

Ändere ausschließlich die Schaltregel. Aktiviere $R_n$ genau am ersten wahren Bit und sonst nie. Dann ist $c_n$ zunächst eins und ab dem ersten ausgeführten Schritt dauerhaft $1/2$. Jede Folge ist monoton und beschränkt, jede endliche Entwicklung normerhaltend. Die universelle Aussage, dass für jeden Strom ein Cauchy-Schnitt zur Toleranz $1/4$ existiert, ist jetzt bereits äquivalent zu LPO. Endliche Suche bis zu einem solchen Schnitt findet einen Treffer oder schließt einen späteren Sprung aus. Umgekehrt liefert die LPO-Alternative unmittelbar einen Schnitt. Aus rein propositionaler Existenz wird hier keine berechenbare Auswahlfunktion gefolgert.

Die beiden Tests unterscheiden sich durch die Größe einer beliebig spät noch möglichen Änderung. Genau diese Restgröße muss bei einer Reduktion aus der Dynamik abgeschätzt werden. Ein pauschaler Verweis auf Unendlichkeit, beschränkte Energie oder stärkere Logik genügt dafür nicht.

## Anhang C · Forschungsdatenbank und native Sätze

Die Vorprüfung verwendete `2a715c2a`. Quellen und Aufgabenstatus der ausgewählten Beispiele wurden auf `12d90fd7` abgeglichen. Die Lean-Pfade beginnen bei `PHASE_III/`. Der Text unterscheidet den vorhandenen Quellbefund von den folgenden Ableitungen. Katalogbezug ist die lokale Projektion `knowledge/RESEARCH.sqlite`, vor allem `records` C2.28:873 und C2.30:939–990 sowie `_review_changes`. Die Suche in `records.topic` und `records.text` ergab für „fullerene“, „C70“, „molecule“, „self-emission“, „thermal emission“ und „thermal radiation“ jeweils null Treffer. Das begrenzt die Aussage auf diese Suche. Ein molekülspezifisches Emissionsgesetz ist dadurch weder belegt noch ausgeschlossen.

### Was bereits ohne Detektor geht

In `Phase3_0115/RegionalCoherence.lean` liefert `cnna113_coherence_defect` für die Paarung $B$ und eine Response $X$ genau den Unterschied zwischen kohärenter und additiv gemischter Auswertung,

$$
D_X(a,v)=k\,[ B(a,Xv)+ B(v,Xa)].
$$

Der Sektor der beobachtbaren Operationen entscheidet darüber, ob dieses Signal sichtbar ist. `Phase3_0118/RegionalAutonomy.lean`, `p3dp_boundary_coherence_equal`, zeigt Gleichheit für alle endlichen Wörter aus dem zugehörigen Randalphabet mit anschließender regionaler Auswertung, wenn $Pa=a$ und $Pv=0$ gelten. Der Nachweis setzt die Spaltung voraus.

In `Phase3_0116/EscapeBank.lean` haben die Moden $m_i$ aus `cnnaBankMode` bei verschiedenen Wegmarken und strikt gewachsenen Aritätsindizes dieselbe Norm und sind paarweise orthogonal. `cnna_escape_history_actual` liefert für eine vorgeschriebene Folge von Response-Wörtern $T_n m_0=m_0$, $T_n m_1=m_{n+1}$ und Erhaltung aller Paarungen. Die Beobachtung im festen Kegel um $m_0$ unterscheidet beide Lesarten schon bei $n=0$ nicht, siehe `cnna_escape_fixed_cone_readout`. Der kontrollierte Tausch $S_{0,n+1}$ unterscheidet sie bei geeigneter Normierung mit 1 gegen 0, siehe `cnna_escape_recovery_readout`. Aus der Kegelaussage allein ergibt sich also kein zeitlicher Kontrastverlust.

#### Zusätzliche Ableitung mit einer vorab festgelegten Auswertung

Wähle die Normierung $2k B(m_i,m_i)=1$ und die **feste** Response $X=S_{01}$. Laut `Phase3_0116/ResidualEscape.lean`, `cnna_escape_step_actual`, vertauscht $S_{ij}$ genau die beiden Moden und lässt jeden zu beiden orthogonalen Vektor stehen. Für das Paar $m_0,m_{n+1}$ ergeben sich

| Stufe | kohärente Auswertung von $X$ | gemischte Auswertung von $X$ | Differenz |
|---|---:|---:|---:|
| $n=0$ | 1 | 0 | 1 |
| $n\ge1$ | $1/2$ | $1/2$ | 0 |

Ab $n=1$ geht $m_0$ im Test nach $m_1$, während $m_{n+1}$ stehen bleibt. Der erste Diagonalterm und beide Kreuzterme verschwinden. Dasselbe Verschwinden der Kreuzterme gilt für **alle** Summen, Skalierungen und Produkte von $I$ und $S_{ij}$ mit $i,j\le K$, sobald $n\ge K$. Jeder solche Ausdruck lässt den Spann von $m_0,\ldots,m_K$ sowie die Gerade von $m_{n+1}$ einzeln invariant. Diese Algebra fester Tests ist eine konkrete Zugriffsannahme. Ihre Gleichsetzung mit der geometrischen Kegelalgebra wäre unbegründet.

Auch eine quantitativ stabile Version folgt. Im reellen Hilbertvergleich sei $X_K$ eine solche endliche Testapproximation mit $\|X-X_K\|\le\epsilon$. Cauchy–Schwarz liefert

$$
|D_X(m_0,m_{n+1})|\le 2 |k|\,\epsilon\, B(m_0,m_0)=\epsilon\quad (n\ge K).
$$

Die Vorschrift $K(\epsilon)$ ist ein Modulus für diesen Test. Es gibt keine uniforme Abnahme über die Vereinigung der normierten endlichen Tests, denn $S_{0,n+1}$ gewinnt für jedes $n$ den vollen Unterschied zurück. Zugleich beträgt der quadratische Abstand zwischen verschiedenen ausgewanderten Moden stets $2B(m_0,m_0)>0$. Die beobachteten Werte konvergieren trotz fehlender starker Zustandskonvergenz. Ein Zeitkontinuum, eine autonome Auswahl der Operationen und ein exklusiver Ort folgen daraus nicht. Diese Ableitung ist eine Quellenfolgerung, kein neuer Lean-Satz.

### Größen, die leicht verwechselt werden

- `Phase3_0186/GenesisDRPAccessCondition.lean` beweist `ff_drp_access_global_distance_invariant`, `ff_drp_access_fraction_of_global_distance` und `ff_drp_access_binary_ternary_attenuation`. Beim präparierten binär-ternären Paar beträgt der sichtbare quadratische Abstand genau $(7/16)(9/16)^n$ mal den globalen. $n$ ist die Länge des **Restwortes** `bs` in `as ++ b::bs`. Bei fester Gesamtfolge wird $n$ im Verlauf kleiner. Dieser Faktor ist keine gemessene zeitliche Zerfallsrate der Interferenz.
- `Phase3_0105/Memory.lean`, `cnnaMemory_return_budget`, ergibt für einen energieerhaltenden Schritt $T$ und $Q=I-P$ die Identität $\sum_{j<n}E(PT(QT)^jY)+E((QT)^nY)=E(Y)$. Sie bilanziert das rekursiv abgetrennte Residuum. Sie erlaubt weder die Gleichsetzung mit der ungestörten Folge $T^nY$ noch eine Folgerung auf die Unabhängigkeit aufeinanderfolgender Emissionen.
- `Phase3_0206/FoilO6RewindBudget.lean`, `ff_o6_rewind_root_eq_iff`, trennt die Parameter der untersuchten Pakete im Wurzelschnitt genau nach $n+1$ inversen Schritten, sofern die Parameter verschieden sind. Ein direkt adressierter Tausch erreicht die betreffende Koordinate ebenfalls. Die Zeitbeschränkung gilt für dieses Rücklaufprotokoll.
- `Phase3_0212/C109Feeder.lean`, `c109_feeder_register_energies`, ergibt an zwei geschützten Registern $(x+y)^2/2$ und $(x-y)^2/2$. Für $x=\pm y\ne0$ bleibt aufgrund vollständiger Interferenz ein Kanal dunkel. `C109Main.lean`, `c109_doubled_clock`, sowie `C109Clock.lean`, `c109_rational_bounds`, liefern für eine spezielle Achsenpräparation und den ersten Fehlschlag des Tests $2r^2>1$ nach höchstens $2P$ Schritten $E_L\le16/P^2$, $E_R\ge1-16/P^2$ bei $P=b+2$. Der Ablesetakt ist mit der Präparation abgestimmt. Das beweist keine autonome Auswahl. Bei orthogonal markierten Alternativen in einer zusätzlichen direkten Summe ergäbe dieselbe komponentenweise Kombination dagegen $\|x\pm y\|^2/2=(\|x\|^2+\|y\|^2)/2$ auf **beiden** Ausgängen. Der Vergleich zeigt, warum ein dunkler Kanal und verlorene Interferenz verschiedene Prüfziele sind.
- `Phase3_0212/PassiveLayerSupport.lean`, `ff_ew_layer_path_two_arms_coexist`, erhält bei zwei anfänglich besetzten Armen und zwei von null verschiedenen Faktoren beide tatsächlichen Auswertungen auf jedem endlichen Pfad. Ein Nullfaktor ändert die Aussage. Das endliche Resultat allein entscheidet die Grenzstütze nicht.

### Kategoriefehler bei der Auswahl

`Phase3_0189/GenesisDRPExclusiveRecord.lean`, `ff_drp_linear_records_both`, benötigt Additivität und zwei getrennt kalibrierte Eingänge. Ihre Summe erhält beide Einträge. `Phase3_0196/GenesisDRPExclusiveDistance.lean`, `ff_drp_exclusive_distance_lower`, liefert für $Py=y$, $E(y)=E(x)$ und $E(Px)=t^2 E(x)$ mit $t>0$ die Schranke $E(x-y)\ge2(1-t)E(x)$. Bei $Px=ty$ wird sie erreicht. `ff_drp_actual_exclusive_shell_lr` realisiert die Schranke am kalibrierten Paar. Sie gilt für die Annäherung an einen gleichenergetischen exklusiven Zustand im verwendeten Raum. Ein ausgelagertes Energiereservoir verlangt eine eigene Bilanz.

`Phase3_0247/CR56640a52MemoryOrigin.lean`, `one_origin_two_records`, konstruiert eine eindeutige erste Kanalmarke bei gleichzeitig besetzten Registern. `tie_never_single` und `no_symmetric_choice` begrenzen die Wirkung eines Altersvergleichs. In `Phase3_0206/GenesisDRPResidualCoupling.lean` liefern `ff_drp_residue_pair_same_marginal_lists` und `ff_drp_residue_pair_joint_control` identische Randlisten bei gemeinsamen Listen $(0,0),(1,1)$ bzw. $(0,1),(1,0)$. Eine positive Kontrolle ist `Phase3_0212/ComplementaryCounter.lean`, `ff_ew_parallel_exactly_one`. Komplementäre Eingaben und innere komplementäre Reste liefern bei Ausschluss des exakten Schwellentreffers genau einen Zählwert. Eine solche Kopplung und die Vermeidung des Treffers sind Zusatzdaten.

`Phase3_0198/GenesisDRPRecordLogic.lean` verbindet bei der kalibrierten reellen Familie die universellen Aussagen „null oder ungleich null“, „ungleich null impliziert positiv“ und „null oder positiv“ mit WLPO, Markov beziehungsweise LPO. Selbst eine vollständige Entscheidung beider Einträge kann ergeben, dass beide positiv sind.

Verglichen wurden auch `knowledge/reports/PAPER_E_ENERGY_WEIGHTED_CHANNELS.md` §§ 5–8, 13 und 15.1 sowie `knowledge/reports/PAPER_H/LIMITS.md`. Die ältere gemeinsame Skizze in E nennt CL-101, CL-105 und CL-109 noch offen. Die abgefragte Projektion führt sie als geschlossen. Die gemeinsame Präfix-Grenzbrücke CL-176, die Grenzstütze CL-177 und die autonome Realisierung CL-178 stehen auf offen, CL-213 auf partiell. Eine Kombination der getrennten Sätze verlangt weiterhin einen Nachweis für denselben Träger, dieselbe Präparation, Dynamik und Ablesung.
