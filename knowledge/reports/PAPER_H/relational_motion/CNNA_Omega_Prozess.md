# Was der Außenraum über die Messung entscheidet

**Native Fortsetzung:** [TreeN-Ledger und Zellmodell](native_port/README.md). Das diskrete Vergleichskriterium wurde auf native Pfadkonten portiert. Die physikalische Herleitung der diskreten Konteneinheiten und des Fortschritts bleibt offen.

**CNNA · Prüfstudie vom 21. Dezember 2026 · Zeit, Energieabgabe und Messung**

**Hauptbefund.** Auf dem benannten Ω-Energieträger existiert eine feste, reversible und paarungserhaltende Bewegung, die eine Phase fortschreibt, Energie abgibt und eine geschützte Folge von Einträgen erzeugt. Schon drei anfangs besetzte Eingangsplätze ermöglichen bei derselben aktiven Quelle und demselben Gesetz zwei entgegengesetzte exklusive Ausgänge. Die Energiekurven aller drei beteiligten Teile sind paarweise identisch. Bei leerem Zulauf schreibt derselbe native Rotor für jede normierte Anfangsrichtung ab dem zweiten Schritt in beide aufsummierten Register. Damit ist der Zulauf Teil der Erklärungspflicht.

Die neue Konstruktion ist eine geprüfte Forschungsvariante auf dem [Quellstand 6e926761](https://github.com/antaris82/CNNA-Research/tree/6e9267614d8673556c64823b155b793314ef9fb5). Die unversiegelten Entwürfe stehen in [src/](src/). Die neuen offenen Prüfaufgaben und der ergänzende Replay stehen in der [Übersicht](README.md). Die ergänzende Sichtung von [CL-242 auf f727ba02](https://github.com/antaris82/CNNA-Research/blob/f727ba02dcb8cddc4e1dc9e691983c23a92d2d06/candidates/CL-242/4009b25f4ea84ea6bb3d9d31f90e55b7/REPORT.md) folgt in Abschnitt 4.

## 1. Welcher Schritt tatsächlich auf Ω läuft

**In Lean bewiesen.** Zwei getrennte Auslässe von CL-104 koppeln zwei aktive Moden an zwei Paare von Ein- und Ausgängen. Anschließend dreht eine Umgebungstransformation von G639 die aktive Ebene. Der explizite Geometriezeuge in SixArm.lean nutzt die Kinder 0 und 2 als Ausgänge, 1 und 3 als Eingänge sowie 4 und 5 als Quellmoden. Die restliche Umgebung bleibt Teil des globalen Zustands. Die sechs Arme sind eine gewählte Verschaltung. Ihre Anzahl ist weder eine Minimalitätsaussage noch die Arität von ganz Ω.

Mit $P=b+2\ge 2$ als Skalenparameter des Auslasses, $\lambda=(P-1)/P^3$, $a=1-8\lambda(1-\lambda)$, $\beta=\mathrm{cl104Beta}(b)<0$, $a^2+\beta^2=1$ und $r=a^2$ gilt für jede feste Einheitsdrehung $z$

$$
x_{j+1}=z(ax_j-\beta w_j),\qquad y_j=\beta x_j+a w_j .
$$

Die komplexe Schreibweise fasst je zwei reelle Koordinaten zusammen. $w_j$ kommt von außen, $y_j$ wird neu eingetragen. Bereits gespeicherte Paare rücken um ein Alter weiter. Die Gesamtbewegung besitzt eine explizite Inverse. Ihre Paarungserhaltung gilt für beliebige Zustände. Für die beobachteten Koordinaten folgt

$$
\|x_{j+1}\|^2+\|y_j\|^2=\|x_j\|^2+\|w_j\|^2.
$$

Der Satz `CNNA.SixArm.read_path` in SixArmBridge.lean beweist die Übereinstimmung der globalen und der reduzierten Bahn bei beliebigem Zulauf. SixArmInput.lean realisiert jede endlich vorgegebene Eingangsbelegung. Eine unbeschränkte, beliebige Folge muss kein Zustand endlicher Energie sein.

Die beiden Ablesungen von $y=(u,v)$ sind $(u+v)^2/2$ und $(u-v)^2/2$. SixArmReadout.lean realisiert sie als Energien orthogonaler Projektionspakete und vergleicht sie mit den Energien des binären C109-Feeders. Die Gleichheit betrifft die Messgrößen. Für den gewählten Transport rekonstruiert ein einziger Blick auf das gealterte Band die Summe der bisherigen Abgaben. Das beweisen final_read und snapshot in OmegaTransfer.lean. Geschützt heißt hier, dass die weitere Vorwärtsbewegung die älteren Paare getrennt verschiebt. Die Inverse kann die Geschichte wieder zurückführen.

## 2. Die schärfste Gegenprobe zur Einzelauswahl

Setze $z=U=a+i\beta$ und $d=\beta^2=1-r$. Für leeren Zulauf gilt $x_j=a^jU^jx_0$ und $y_j=\beta a^jU^jx_0$. Die beiden ersten Impulse spannen die Ebene auf. Für $\|x_0\|=1$ und $N\ge2$ folgt für die addierten Registerenergien

$$
L_N R_N \ge a^2\beta^6=r(1-r)^3>0.
$$

**Lean.** In TwoPulse.lean ergibt sich die Schranke als Quadrat der orientierten Fläche der ersten beiden Impulse. Ein zusätzliches Quadrat misst den Rest. OmegaTransfer.lean zeigt die Erhaltung der Untergrenze und überträgt sie auf Ω. Ein Impuls darf auf einer Seite dunkel sein. Ab dem zweiten Impuls ist ein dauerhaft leeres Summenregister für diesen Rotor ausgeschlossen. Der Beweis setzt keine spezielle Anfangsrichtung voraus.

**Gegenprobe auf demselben Ω-Schritt.** Setze $c=a\beta$, $f=\beta^2-a^2$ und $x_0=(2a\beta^2,0)$. Beide Anfangsbänder sind auf der Ausgangsseite leer. Es gibt folgende zwei vollständige Dreischrittverläufe.

| Schritt | Ausgabe der Plus-Präparation | Ausgabe der Minus-Präparation | Abgegebene Energie je Verlauf | Aktive Energie danach |
|---|---|---|---:|---:|
| 1 | $(c,c)$ | $(c,-c)$ | $2c^2$ | $2d^2$ |
| 2 | $(f,f)$ | $(-f,f)$ | $2f^2$ | $2d$ |
| 3 | $(1,1)$ | $(-1,1)$ | $2$ | $0$ |

Die Gleichungen $x_j=a\bar U x_{j+1}+\beta y_j$ und $w_j=-\beta\bar U x_{j+1}+a y_j$ bestimmen die Eingänge durch Rückwärtsrechnung von $x_3=0$. Das gesamte Paket wird vor dem Start präpariert. Zwischen den Schritten erfolgt kein Eingriff. Die aktiven Energien und die abgegebenen Energien stimmen jeweils überein. Aus der Bilanz stimmen damit auch die Energiezufuhren in jedem Takt überein. Danach bleiben Quelle und Zulauf leer. Die alten Impulse wandern weiter.

**Lean.** ExteriorChoice.lean, SameEnergy.lean und OmegaConsequences.lean beweisen die Konstruktion, die drei Energievergleiche, die Realisierung auf Ω sowie die beiden entgegengesetzten Auslesungen. Die Skalierung der Quelle vermeidet Divisionen. Beispielsweise beträgt bei $P=4$ die anfängliche Quellenergie rund $0{,}56928$. Der zusätzlich präparierte Zulauf enthält zusammen etwa $1{,}97578$. Das Beispiel ist kein Nachweis einer beliebig schwachen thermischen Auslösung.

**Was die Verläufe unterscheidet.** Aus den drei gleichzeitigen Energien folgt das Skalarprodukt $\langle x,w\rangle$ über die Ausgangsbilanz. Die orientierte Fläche bleibt in diesen Daten verborgen. Schon eine zeitübergreifende Ablesung liefert analytisch

$$
\langle x_j,x_{j+1}\rangle
=a^2\|x_j\|^2-a\beta\langle x_j,w_j\rangle+\beta^2\det(x_j,w_j).
$$

Für $x_j\ne0$ bestimmt dies bei bekannter Orientierung zusammen mit dem Skalarprodukt den Eingang. Für die beiden obigen Fälle ist der erste normierte Vergleich $\langle x_0,x_1\rangle/\|x_0\|^2=1/2\pm\beta/(2a)$. Die Rekonstruktion aus gestörten Messdaten wird bei kleinem $\beta$ empfindlich. Die Division durch $\beta^2$ verlangt eine Fehlerkontrolle. An einer leeren Quelle fehlt die Orientierungsinformation.

Die Auswahl wurde hier in die Korrelationen der ankommenden Moden geschrieben. Es gibt keine zwei verschiedenen Folgen aus identischen vollständigen Anfangsdaten. Auch eine Herleitung der Verteilung solcher Korrelationen aus Ω fehlt. Damit ist der Schluss von einer identischen **lokalen** Energievorgeschichte auf einen eindeutigen Ausgang widerlegt.

## 3. Welche Vernachlässigung des Außenraums erlaubt ist

**Analytisch hergeleitet und an exakten rationalen Fällen geprüft.** Nach einer beliebig langen gemeinsamen Vorgeschichte sei $B_\Delta$ die Energie der Eingangsdifferenz in den nächsten $M$ Schritten. Iteration und Cauchy-Schwarz ergeben

$$
\|\delta x_{D+M}\|\le\sqrt{1-r^M}\sqrt{B_\Delta}.
$$

Die Schranke ist scharf. Dafür genügt $\delta w_{D+j}=-\beta a^{M-1-j}\bar U^{M-j}h$ mit einem festen Paar $h$. Es erreicht die Änderung $(1-r^M)h$. Aus der kontrollierten Restenergie folgt somit ein expliziter Fehler der lokalen Vorhersage. Eine Aussage über die Zahl der ausgelassenen Kinder oder die Tiefe allein genügt nicht.

Eine andere Gegenprobe vertauscht nach jedem Schritt in einem bilateralen Band die Plätze 0 und $D$. Der erste Impuls kehrt verzögert zurück. Die aktive Bahn stimmt durch Schritt $D$ mit der offenen Bahn überein. Beim nächsten Schritt beträgt die Abweichung $-\beta^2 Ux_0$. Hier wurde die Randverschaltung geändert. Im Dreischrittbeispiel bleibt sie gleich.

Für die vollständige Zukunft bei festem $P$, $E=\|x_0\|^2>0$ und eingehender Gesamtenergie $B<\infty$ folgt im reellen quadratsummierbaren Modell sogar

$$
\Lambda=\frac12\left(1+\sqrt{\frac{1-r}{1+3r}}\right),\qquad
\min(L_\infty,R_\infty)\ge
\left(\max\{0,\sqrt{(1-\Lambda)E}-\sqrt{\Lambda B}\}\right)^2 .
$$

Der Beweis in analysis/controls.md zerlegt den Ausgang orthogonal in die frei auslaufende Quelle und einen vom Zulauf erzeugten Anteil. Die beiden Eigenwerte der auf die Quelle zurückgezogenen Plus-Projektion sind $\Lambda$ und $1-\Lambda$. **Vollständige Entleerung eines Kanals erfordert $B/E\ge(1-\Lambda)/\Lambda$.** Die Schwelle strebt gegen eins. Sie ist eine notwendige Bedingung für diese konkrete lineare Auslesung. Bei anderer Verstärkung, einem Schwellenereignis oder Rückkehr gelten neue Beweispflichten.

## 4. Zeit als Skalenvergleich

**Formaler Teil.** Der gewählte Doppelschritt besitzt $P^2(1-r)\to16$. Die Abgabe bei leerem Zulauf beträgt für die normierte Quelle $F_N=1-r^N$. Der Beweis des gemeinsamen Kontos steht in joint_ledger. Das reelle Vergleichsmodell schreibt $\theta_P=-4\arcsin\sqrt{\lambda}$ und $U=e^{i\theta_P}$. Mit der Sehne $h=|1-U|$ gelten $Ph\to4$ und $1-r=h^2(1-h^2/4)$.

| Skalierung | Phase und Abgabe | Einfluss eines begrenzten Eingangsfehlers |
|---|---|---|
| $N/P\to t$ | Winkel $\to-4t$, Abgabe $\to0$ | Der Einfluss auf die aktive Amplitude verschwindet. |
| $N/P^2\to t>0$ | Abgabe $\to1-e^{-16t}$, schnelle Phase hat im Allgemeinen keinen Grenzwert | Der scharfe Verstärkungsfaktor geht gegen $\sqrt{1-e^{-16t}}$. |
| $N/P^2\to\infty$ | Die aktiv verbliebene Energie verschwindet. | Der Verstärkungsfaktor geht gegen eins. |

Die Tabelle verwendet reelle Grenzrechnung. Für dieselbe Folge von Beobachtungsfenstern kann ein lokales Modell auf der schnellen Uhr gut kontrolliert sein und auf der langsamen Uhr einen endlichen Fehler machen.

**Muss die Zeit vervollständigt werden?** Die ganzen Takte mit festem Mindestabstand sind metrisch vollständig. In jeder Cauchy-Folge sind alle hinreichend späten Glieder gleich. Die Unbeschränktheit von Baumhöhe und Kinderindizes macht diese Takte weder dicht noch kontinuierlich. Erst eine Familie immer feinerer Schritte, passende Vergleiche der jeweiligen Zustände und kontrollierte Grenzwerte liefern hier kontinuierliche Größen. Die beiden Grenzskalen legen keine universelle Zeit in Sekunden fest.

Der neue [Teilstand CL-242](https://github.com/antaris82/CNNA-Research/tree/f727ba02dcb8cddc4e1dc9e691983c23a92d2d06/candidates/CL-242/4009b25f4ea84ea6bb3d9d31f90e55b7) betrachtet eine andere feste Kantenablesung. Bei angenommener Konvergenz der betreffenden Kosinuskoordinate gegen $c$ ergibt sich schwach $A_c=I+(c-1)\Pi$. Schon $A_0^2=I-\Pi$ und $A_{-1}=I-2\Pi$ unterscheiden sich an einer ausgewählten Einheitskante. Zwei Vierteldrehungen der sichtbaren Grenzabbildung ergeben dort keine halbe Drehung. Dies schließt eine naive Gruppeninterpretation der reduzierten Ablesung aus. Ein vollständiger Fluss mit weiteren Koordinaten bleibt möglich. Diese Ergänzung wurde am Quelltext und Bericht geprüft, ohne erneuten Kernel-Lauf der elf dortigen Kandidatenmodule.

## 5. Wann 50 zu 50 und wann 70 zu 30 entsteht

Für $z=e^{i\Delta}$ und Anfangswert $x_0=1$ ergibt der gespeicherte Phasenanteil

$$
H_N=(1-r)\sum_{j=0}^{N-1}(r z^2)^j,\qquad
L_N-R_N=\operatorname{Im}H_N,\qquad L_N+R_N=F_N .
$$

Bei allgemeinem Einheitsanfang steht $x_0^2H_N$ im Imaginärteil. Die Verdoppelung der Phase entsteht beim Quadrieren der Auslesung.

**Lean.** Für den festen nativen Rotor $z=U$ ergibt die Nenneridentität $|1-rU^2|^2=(1-r)(1+3r)$ die Abschätzung

$$
|H_N|\le(1+r^N)\sqrt{\frac{1-r}{1+3r}}\le\frac{8}{P}.
$$

Sie gilt für **alle** Fensterlängen zugleich. Bei $b\ge 2^{k+3}$ liegt das Quadrat der Norm unter oder auf $2^{-2k}$. Dies reicht für einen konstruktiven Grenznachweis. Die Anfangsrichtung darf mit $b$ variieren. Wenn $F_N\to m$, gehen beide Register gegen $m/2$. Bei langen Fenstern erhält man je $1/2$. Bei $N=1$ kann der relative Kontrast dagegen immer noch eins sein. Der absolute Unterschied ist dann klein, weil die abgegebene Energie klein ist.

**Analytische Ergänzung zur Bedingung von CL-160.** Wählt man $z=U_{P+k}\bar U_P$ mit festem ganzzahligem Abstand $k$, so gilt $P^2\Delta\to4k$ und $P^2(1-r z^2)\to16-8ik$. Für $N/P^2\to t$ folgt

$$
H(t)=\frac{1-e^{-(16-8ik)t}}{1-ik/2}.
$$

Bei $k=1$ erhält man im langen Fenster $(4+2i)/5$ und damit $L=7/10$, $R=3/10$. Die umgekehrte Orientierung vertauscht beide Seiten. Die Lean-Aussage conditional_transfer bindet diesen Schluss an die vorhandene Nennerannahme und ein langes Fenster. Die konkrete benachbarte Phasenkonvergenz ist hier reell analytisch gezeigt. Die Auswahl der Nachbarreferenz ist eine zusätzliche Modellwahl.

**Eine Uhr aus dem Energieanteil selbst.** Im rückkehrfreien Modell bestimmt $S=1-F_N=r^N$ die langsame Phase. Bei $0<S\le1$ ist $t=-\log S/16$ im Grenzmodell. Damit gilt ohne weitere Uhrvariable

$$
H(F)=\frac{1-(1-F)^{1-ik/2}}{1-ik/2}.
$$

Auch die endliche Genauigkeit lässt sich beziffern. Setze $\ell=-\log r$, $\xi=2\Delta/\ell$. Die geometrische Summe ist die Summe der Intervalllängen $r^j-r^{j+1}$ multipliziert mit dem Wert von $u^{-i\xi}$ am größeren Endpunkt. Über ein solches Intervall ändert sich die Phase höchstens um $|\xi|\ell$. Vergleich mit dem Integral von $u^{-ik/2}$ liefert

$$
|H_N-H(F_N)|\le |\xi|\ell F_N+
|\xi-k/2|\,(F_N+S\log S).
$$

Die zweite Klammer ist $\int_S^1|\log u|\,du$. Die Abschätzung ist gleichmäßig bis zum Grenzfall $S=0$ mit $S\log S=0$. Das liefert eine überprüfbare relationale Kalibrierung, solange die vorgegebene Abgaberegel gilt. Bei eingehender Energie oder Rückkehr kann dieselbe aktive Energie zu verschiedenen Zeiten auftreten. Dann muss die Kalibrierung neu begründet werden.

## 6. Interferenz vor dem Detektor

**In Lean bewiesene Identität für zwei verglichene Bahnen.** Beide starten mit $x_0=1$ und leeren Eingängen. Auf einer wirkt $z$, auf der anderen $\bar z$. Die ausgelesenen Marker bestehen aus aktiver Koordinate und sämtlichen Abgaben. Für die komplexe Paarung in der Reihenfolge von MirrorOverlap.lean gilt

$$
K_N = H_N + (r z^2)^N,\qquad |K_N-H_N|=r^N .
$$

Die aktiven und die gespeicherten Komponenten sind hier beide berücksichtigt. Der Satz omega_exact bezieht die Formel auf die beiden tatsächlich ausgelesenen Ω-Bahnen. Die zusätzliche Deutung setzt zwei Wegsektoren, einen Vergleich der Markerkoordinaten, gleiche Gewichte und eine phasenkontrollierte Rekombination voraus. Ein fester blockdiagonaler Schritt auf zwei Kopien realisiert diese bedingten Bewegungen mathematisch. Eine natürliche Auswahl dieser Wegzerlegung im einzelnen Ω-Träger wurde nicht abgeleitet.

Im Vergleichsmodell ist die Intensität eines Ausgangs $I(\varphi)=(1+\mathrm{Re}(e^{i\varphi}K_N))/2$. Die Sichtbarkeit ist somit $|K_N|$. Gleiche Rotationen für beide Wege halten die Überlappung identischer Marker bei eins, auch wenn sie ihre Energie vollständig abgeben. Bei konjugierten nativen Rotationen hingegen gilt

$$
\left||K_N|-r^N\right|\le |H_N|\le 8/P.
$$

Auf der langsamen Skala folgt $|K_N|\to e^{-16t}$, während $L_N-R_N\to0$. **Die Register können praktisch gleich stark sein, während die Sichtbarkeit je nach Zeit fast jeden Wert zwischen null und eins hat.** Bei der benachbarten relativen Drehung bleibt für lange Fenster $|K|\to2/\sqrt5$ bei 70 zu 30. Ein bloßer gemeinsamer Wechsel der Koordinaten beider Wege kann ein Skalarprodukt nicht ändern. Im Vergleich wurde die relative Entwicklung geändert.

Ein weiterer Test folgt direkt aus der Dreiecksungleichung. Eine gegen jede künftige Aufteilung der Restenergie gesicherte Mehrheit verlangt $|L_N-R_N|>r^N$. Dann gilt

$$
|K_N|\ge |L_N-R_N|-r^N>0.
$$

Eine solche Mehrheit ist in diesem Modell mit strikt positiver Sichtbarkeit verbunden. Man darf sie weder als vollständige Dekohärenz noch als bereits erfolgte Ortsmessung ausgeben. Die Formeln beschreiben ein abstraktes Markerexperiment. Temperatur, Strahlungsspektrum, Fluggeometrie, Bindungsenergie und Detektorwahrscheinlichkeiten wurden nicht modelliert.

## 7. Zusammengesetzte Anregung und Identität

Die Gesamtpaarung beliebiger zweier Zustände bleibt unter demselben Ω-Schritt erhalten. Bei gleich gekoppelten Teilamplituden $x_i$ werden die aktiven inneren Produkte mit $r^N$ multipliziert. Bis auf den gemeinsamen Maßstab bleiben die inneren Relationen erhalten. Für getrennt addierte Kopien setze $E=\sum |x_i|^2$, $A=\sum x_i^2$ und $W=\sum_{i<j}\det(x_i,x_j)^2$. Die Identität $E^2-|A|^2=4W$ liefert

$$
4L_NR_N=E^2(F_N^2-|H_N|^2)+4W|H_N|^2+(\mathrm{Re}(AH_N))^2.
$$

Zeitliche Drehung und nicht parallele innere Komponenten liefern zwei verschiedene Hindernisse gegen exakt einseitige Energiebelegung. Ihre Beiträge sind nichtnegativ. Das ist eine analytische Folgerung mit exakten Kontrollen. Kohärentes Vermischen der Teilkanäle vor der Auslesung wäre eine andere Beobachtung.

Bei unterschiedlichen Kopplungen mit normierten Profilen $v_i$ multipliziert sich ein innerer Interferenzterm mit $\langle v_i,v_j\rangle$. Soll jeder solche Term für beliebige Eingaben exakt erhalten bleiben, ist bei festem Phasenvergleich $\langle v_i,v_j\rangle=1$ nötig und hinreichend. Die Norm von $v_i-v_j$ zeigt, dass alle Profile übereinstimmen müssen. Der Verlust des Realteils ist $\|v_i-v_j\|^2/2$. Ein gemeinsamer Transport erklärt noch keine Bindung und keine Individualität eines Moleküls. Die vorhandenen regionalen Algebren liefern Ablesemöglichkeiten. Ihre kausale und kovariante Verträglichkeit mit genau diesem Schritt ist offen.

## 8. Erste Entscheidung, Logik und Ereignis

Für irreversible, nichtnegative Konten $L,R$ und den frei verteilbaren Rest $S$ ist eine Seite gegen jede vollständige Restaufteilung genau dann gesichert, wenn

$$
|L-R|>S .
$$

Die gerade unterlegene Seite könnte sonst den ganzen Rest bekommen. Gleichheit reicht nur für einen möglichen Gleichstand. Die Vorwärtsverschiebung schützt alte Einträge im konstruierten Modell. Dass diese Bedingung eine physisch akzeptierte Anzeige darstellt, ist eine gesonderte Annahme.

**Diskretes Hilfsmodell in Lean — Vergleichsrechnung, nicht nativ.** FirstEvent.lean behandelt ganzzahlige Konten mit Leans eingebautem `Nat`; der native Ersatz und seine Verbindung zur Ω-Buchung sind weiterhin CL-277. Bei positiven Schwellen $a_0,b_0$ trifft jede vollständige Aufteilung genau eine Schwelle genau dann, wenn $B+1=a_0+b_0$. Bei gleicher Schwelle $q$ folgt $B=2q-1$. Unter der zusätzlichen Garantie, dass jede positive Reserve binnen $D$ Schritten strikt sinkt, liegt der erste gesicherte Schritt spätestens bei $S_0D$. Eine strikt symmetrische Bahn bei ungeradem Budget kann diese Fortschrittsbedingung nicht erfüllen. Es fehlt eine Ableitung der unteilbaren Einheiten aus den reellen Energiekoordinaten.

Ohne Fortschrittsgarantie ist für die Klasse aller zulässigen Einheitskonten die allgemeine Entscheidung über ein irgendwann eintretendes Ereignis äquivalent zu LPO. Der allgemeine Übergang von der doppelten Negation zur Existenz ist äquivalent zum Markov-Prinzip für Binärfolgen. Die Beweise kodieren die erste wahre Stelle einer beliebigen Binärfolge als Buchung und lesen umgekehrt den endlichen Test als Bit aus. Das sind logische Äquivalenzen über eine Klasse. Sie verlangen für die konkrete Sechsarmbewegung weder generell LPO noch Markov. Sie liefern keine physikalische Auswahlregel.

Bei reellen Konten genügt eine zertifizierte Endtrennung $\delta>0$ zusammen mit $2S_N<\delta$. Für $k=1$ mit positiver Orientierung im relativen Modell ist die erste robuste Mehrheit asymptotisch bei $N/P^2\approx0{,}09545207$. Für den nativen Rotor bei Anfang $(1,0)$ liegt sie erst bei $N\sim P^2\log(P)/16$. Damit kann jede endliche Arität eine spätere Mehrheit besitzen, obwohl die Differenz im Grenzmodell verschwindet. Die Rechnungen stehen in analysis/phase.md. In kontinuierlicher Zeit braucht eine offene Ungleichung keinen frühesten Erfüllungszeitpunkt zu haben.

## 9. Einordnung in den Forschungsstand

| Bereich | Ergebnis dieser Studie | Offene Beweispflicht |
|---|---|---|
| A, C und D1 | Sechs getrennte Arme, explizite endliche Eingangsbelegung und Vergleich der Koordinaten | Die Verschaltung aus der Ω-Struktur begründen und ihre Abhängigkeit von der Sicht kontrollieren. |
| D2 und H · CL-213, 271–273 | Reversible Gesamtbewegung, genaue Reduktion und erste Rückkehrkontrolle | Die vorgesehene Reflexionsvariante, allgemeine verzögerte Rückläufe und Grenzfehler auf dem nativen Träger zeigen. |
| E und B · CL-274–277 | Gleiche Energien bei entgegengesetzten Einträgen, scharfe Bedingung für gesicherte Mehrheit und logische Grenzen | Zulässige Anfangskorrelationen, Kosten, Fortschritt, Einmaligkeit und Schutz bei weiterer Kopplung aus dem Prozess ableiten. |
| F und H · CL-160, 242, 278–280 | Zwei Zeitskalen, bedingter Phasenvergleich und wirksame Fehlerschranken | Relative Uhr stabilisieren, physikalische Einheit kalibrieren und kompatible Verfeinerung samt Rand führen. |
| G, E und H · CL-281, 282 | Projektionen auf echte Ω-Pakete und gemeinsamer Bahnvergleich | Zugehörigkeit zur geforderten regionalen Algebra, gekoppelte Regionen, Kausalität und Kovarianz prüfen. |

Der auf dem Prüfstand ausgewertete Workflowstatus in der Forschungsdatenbank führt CL-104 und CL-109 als geschlossen, CL-160 als angenommenen Kandidaten, CL-213 als Teilstand und CL-268 bis 282 als offen. Die ursprünglichen Pflichten haben eigene Quantoren und teils andere Operatoren. Diese Studie schließt sie nicht administrativ.

**Entscheidende Folgeprüfung.** Die Eingänge müssen durch das übrige Ω erzeugt oder nach oben kontrolliert werden. Dazu sind zwei Vergleichsklassen geeignet. Bei gleicher lokaler Präparation und einem begründeten Restbudget unter der Schranke aus Abschnitt 3 ist ein vollständig leerer Kanal für die untersuchte Auslese ausgeschlossen. Bei größerem Budget ist zu prüfen, ob der unpräparierte Prozess die benötigte Richtung der Korrelation erzeugt. Unter einer exakten Vertauschungssymmetrie und symmetrischen Anfangsdaten kann eine deterministische, mit der Vertauschung verträgliche Bewegung keine einseitige Anzeige liefern. Die Symmetrie des vollständigen Anfangszustands ist dabei gesondert zu prüfen.

## 10. Prüfgrenze

Der erste, auf die Prozessstudie begrenzte Lauf gegen Lean 4.35.0 baute zehn ausgewählte CNNA-Ziele mit ihren Abhängigkeiten und prüfte die zehn Module und alle 14 neuen Module mit leanchecker. Alle 185 öffentlichen Theoremdeklarationen wurden mit #print axioms ausgewertet. Vier sind axiomfrei, sieben verwenden nur Quot.sound, eine nur propext und 173 beide. Die neuen Quellen enthalten keine offenen Beweislücken. Die Imports wurden für diese Ziele verwendet. Es gab keinen vollständigen Neubau des gesamten Repositoriums und keine unabhängige Freigabe.

Die vier Python-Kontrollen umfassen unter anderem 9 817 exakte Testprädikate, 1 110 numerische Fenster und 3 933 numerische Markerprüfungen. Die zusätzlichen endlichen Tests des Kontenmodells stehen im Protokoll. Eine ergänzende Rechnung prüft 432 Zeitfenster und 48 Eingangsrückrechnungen. Die interaktive Ansicht wurde in 120 Einstellungen rechnerisch über simulierte Bedienelemente geprüft. Eine visuelle Browserabnahme war in dieser Umgebung nicht möglich.

Im Paket liegen die Detailrechnungen in analysis/, die neuen Beweise in src/, die Prüfer in tests/ und der erweiterte gemeinsame Lauf in log/replay.txt. Die Studie enthält keine empirische Bestätigung, keine Häufigkeitsregel für Einzelergebnisse und keine Herleitung einer bevorzugten physikalischen Ontologie.
