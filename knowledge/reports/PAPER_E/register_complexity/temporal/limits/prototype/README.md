# Paper E · Ein Messprototyp auf Ω

**Fortsetzung CL-308 bis CL-310.** Die [Lean-Studie zu lokaler Kalibrierung und Kontaktzeit](local/README.md) formalisiert den Schwellenvergleich und untersucht die Ausgaberegel getrennt von der Registerdynamik. Der folgende Text dokumentiert den früheren Stand von CL-307. Die [neue Prüfanleitung](local/HANDOFF.md) grenzt beide Prüfumfänge ab.

**CL-307 · Studie zur unabhängigen Prüfung · ChatGPT · 22. Dezember 2026**

Ein vorbereitetes Paar phasenempfindlicher Born-Kontraste liefert die Anfangskoordinaten einer Ω-Bahn. Auf dieser Bahn erhält man mit einer präzise angegebenen Ablesung zwei Ereignisfolgen. Für jeden vorgegebenen endlichen Beobachtungszeitraum erzeugen bereits hinreichend lange, endliche Born-Fenster dieselbe Verteilung der einzelnen Ereignisse auf beide Kanäle und beide Schreibkontakte wie die Grenzbahn. Die Übereinstimmung gilt für jede einzelne Marke. Auf eine statistische Deutung der Gewichte wird in der Herleitung verzichtet.

Der Prototyp verbindet drei vorhandene Dynamiken durch explizite mathematische Abbildungen. Die Born-Effekte bestimmen eine Präparation, der binäre Antwortschritt entwickelt diese und die kalibrierten Register liefern die zugehörigen Antworten. Eine physische Maschine, die diese Übergänge selbständig vollzieht und die gemessenen Ereignisse ausgibt, bleibt zu konstruieren.

## 1. Vom verbleibenden Vektor zur phasenempfindlichen Eingabe

Wir verwenden die reelle Haar-Energievervollständigung am zulässigen Anker $p$ mit $E(v)=g(v,v)$. Die sechsarmige Born-Anordnung beginnt mit Bankzustand $(1,0)$. Bei Verfeinerung $j$ und Beobachtungslänge $m_j+w_j$, $m_j=j+2$, seien $Y_{j,A},Y_{j,B}$ die auf den Eingang zurückgezogenen beiden endlichen Effekte am vorbereiteten Zustand. $P_j$ behält Bank und Eingangspräfix. Mit

$$
u_j=(I-P_j)Y_{j,A},\qquad v_j=(I-P_j)Y_{j,B},\qquad
\pi(u,v)=\frac{E(u+v)-E(u)-E(v)}2
$$

setzen wir als **Ablesevorschrift**

$$
q_j=4\big(\pi(u_j,u_j),\pi(u_j,v_j)\big).
$$

Die Referenz ist der tatsächliche erste Rest. Die Orientierung am ersten Kanal und der gemeinsame Faktor 4 sind Kalibrierungen. Die Kontraste folgen aus den beiden Effektbildern. Wegen deren Orthogonalität gilt bereits endlich

$$
q_j=4\big(\operatorname{score}_{j,A}-E(P_jY_{j,A}),-g(P_jY_{j,A},P_jY_{j,B})\big).
$$

Man kann also den Einfluss des abgetrennten Anteils aus den behaltenen Daten und dem ersten Ausgangsgewicht rekonstruieren. Dafür braucht man weiterhin die beiden zurückgezogenen Komponenten. Eine anfangs fehlende Zählerbilanz wird damit nicht aus einer verborgenen Energie aufgefüllt.

Bei jeder festen linearen Referenz verschwinden die beiden Restpaarungen im Grenzwert. Auch das bloße Beimischen zum bisherigen kalibrierten Apparat hat unter den bewiesenen Schranken verschwindenden Mischterm. Die bewegte Referenz liefert dagegen bei Grenzgewinn $a$ die beiden Rohwerte $a/2-a^2/4$ und $-a^2/4$. Im langen Fenster, etwa $w_j=(j+2)^3$, folgt $q_j\to q_*=(1,-1)$. Für $w_j=j+2$ gehen beide Rohwerte gegen null. Diese Trennung ist eine Aussage über den Grenzübergang. Es wird keine starke Konvergenz der verbleibenden Vektoren auf einen ausgezeichneten Vektor behauptet.

[BornProbe.md](BornProbe.md) enthält Voraussetzungen, die Vorzeichenprüfung und die Gegenproben. Der Satz `retained` in [Preload.lean](Preload.lean) bindet die Eingabe direkt an die endlichen Daten.

## 2. Ein gemeinsamer Entwicklungsschritt und seine Zeitskalen

Für die Portkoordinaten $q=(x,y)$ bezeichne $V_p q$ die vorhandene isometrische Portkarte. $U$ ist `omegaHaarCompletion_responseStep` für die tatsächlichen Schnitte `ffBufferRead` und `ffRecordForeign` des binären Ports. Die vorhandene normierte Haar-Mode $h$ liegt quer zur Portebene und erfüllt $Uh=-h$. Für den präparierten Zustand gilt exakt

$$
X_0=V_p q+h,\qquad
X_k=U^k X_0=V_p q_k+(-1)^k h,\qquad
q_k=R^k q,\quad
R=\begin{pmatrix}c&-d\\d&c\end{pmatrix},
\quad c=-\frac34,\quad d=\frac{\sqrt7}4 .
$$

Die beiden Portkoordinaten gewinnt man nach Abzug der Markerkomponente durch Skalarprodukte. Die zusätzliche Mode erlaubt die Ablesung

$$
\epsilon_k=\frac{1-g(h,X_0)g(h,X_k)}4\in\{0,\tfrac12\}.
$$

Damit folgt die relative Parität aus genau demselben $U$. Die Besetzung von $h$ und die Verfügbarkeit einer Startreferenz sind Voraussetzungen. Eine beliebige von null getrennte Besetzung lässt sich relativ zu ihrem Anfangsquadrat auswerten. Aus der unmarkierten Portbahn entsteht diese Besetzung nie. Die Energie von $X_k$ bei Einheitsmarkierung beträgt $\|q\|^2+1$. Die Abbildung aus den Kontrasten nach $X_0$ ist keine nachgewiesene energieerhaltende Übertragung des Ausgangszustands der sechsarmigen Anordnung.

Jede tatsächliche geschützte Registerrunde enthält zwei Vorzeichenwechsel und lässt den Marker unverändert. Die Register sind sogar für die gesamte Markeramplitude blind. Das schließt eine stillschweigende Identifikation eines Antwortschritts mit einer vollständigen geschützten Schreibfolge aus. [SyncOmega.md](SyncOmega.md) enthält die genaue Operatorrechnung.

## 3. Die beiden ursprünglichen Zeitkomponenten

Sei $G$ der vorhandene positive Registergewinn. Die koordinatenweise Auswertung am kalibrierten Quellzustand $S(x_k,-y_k)$ bestimmt für jede erlaubte Nachlaufzeit die beiden Nullkomponenten und die signierte Vergleichsantwort

$$
A_k=Gx_k^2,\qquad B_k=Gy_k^2,\qquad \tau_k=Gx_ky_k.
$$

Hier werden die tatsächlich gespeicherten Zeilen durch `ahead`, `behind` und `compareRate` ausgewertet. Das Vorzeichen von $\tau$ hängt an der Orientierung der Karte. Diese Größen sind getrennt von $\epsilon_k$. Es gilt

$$
\begin{pmatrix}A_{k+1}\\B_{k+1}\\\tau_{k+1}\end{pmatrix}
=\begin{pmatrix}c^2&d^2&-2cd\\d^2&c^2&2cd\\cd&-cd&c^2-d^2\end{pmatrix}
\begin{pmatrix}A_k\\B_k\\\tau_k\end{pmatrix}.
$$

Insbesondere sind $\tau_k^2=A_kB_k$ und die Erhaltung von $A_k+B_k$ exakt. Ein einzelnes Paar verliert das Vorzeichen. Mit einer weiteren Ablesung folgt dagegen

$$
\tau_k=\frac{B_{k+1}-d^2 A_k-c^2B_k}{2cd}.
$$

Wendet man die bereits formalisierte komplexe Struktur der Portebene an, so geht $(1,-1)$ in $(1,1)$ über. Die beiden Anfangsgewichte stimmen überein, jede spätere Einzahlung vertauscht sich. Die isolierte komplexe Portgerade allein könnte diese gemeinsame Phasendrehung als Strahl nicht unterscheiden. Die festen reellen Messachsen sind wesentlich. Hier wird keine neue komplexe Struktur eingeführt.

Eine gemeinsame Rekursion impliziert keinen konstanten Boost. Für zwei benachbarte Präparationen ist

$$
(A_k+A_{k+1})(B_k+B_{k+1})-(\tau_k+\tau_{k+1})^2
=\frac7{16}(A_k+B_k)^2.
$$

Bei positiver Portenergie schließt das einen einzigen Boost aus, der beide signierten Antworten aus den jeweiligen symmetrischen Paaren erzeugt. Die beiden Nullkomponenten definieren damit keine zwei unabhängigen Laboruhren. [NullPair.md](NullPair.md) trennt den bedingten Einzelboost vom Ausschluss für zwei Schritte.

## 4. Ereignisablesung ohne mitgeführten Zähler

Setze $T=(x^2+y^2)/2>0$ und $w_A(q)=x^2/2$, $w_B(q)=y^2/2$. Dann sind $A_k=2G w_A(q_k)$ und $B_k=2G w_B(q_k)$. Der folgende Ausdruck ergibt sich durch Lösung der quadratischen Differenzgleichung für den bekannten Rotor und wird in [Primitive.lean](Primitive.lean) durch Einsetzen bewiesen.

$$
F_A(x,y)=\frac{d(y^2-x^2)+2cxy}{2\sqrt7},\qquad F_B=-F_A,
\qquad w_i(q)-T/2=F_i(Rq)-F_i(q).
$$

Daraus folgen Teleskopierung und Schranke

$$
W_i(k)=\sum_{t<k}w_i(q_t)=kT/2+F_i(q_k)-F_i(q),\qquad |F_i(q)|\le T/\sqrt7.
$$

Die verbleibende Größe nach Abzug ganzer Zweiertakte ist

$$
D_i(k)=\epsilon_k T+F_i(q_k)-F_i(q),\qquad -T<D_i(k)<2T .
$$

Die folgende **Wahl der Ablesung** verwendet drei Bereiche. Setze $\nu(D)=-1$ unter null, $\nu(D)=0$ von null einschließlich bis $T$ ausschließlich und $\nu(D)=1$ ab $T$. Der Signaltest ist

$$
2\epsilon_k+\nu(D_i(k+1))-\nu(D_i(k))=1.
$$

`Signal` in [Detector.lean](Detector.lean) erhält lediglich die beiden Zustände $X_0,X_k$ und wendet $U$ einmal auf den aktuellen Zustand an. Die Formulierung in Lean arbeitet mit zwei nichtnegativen Versatzindizes für die drei Möglichkeiten. Sie enthält weder $k$ noch einen früheren Zählerstand oder die Funktion `countStep`. `identified_signal` beweist die Bestimmtheit aus den benachbarten Komponentenpaaren am Anfang und zur Ablesung sowie der aktuellen Markerkomponente. Das Wort „lokal“ bezeichnet hier die wenigen benötigten Zustandsdaten. Es beinhaltet keine raumzeitliche Lokalität.

Für die kumulierte rechnerische Ablesung folgt

$$
N_i(k)=\lfloor k/2\rfloor+\nu(D_i(k)),\qquad
r_i(k)=D_i(k)-T\nu(D_i(k)),\qquad
W_i(k)=T N_i(k)+r_i(k),\quad 0\le r_i(k)<T.
$$

Damit ist $N_i(k)$ der größte finanzierbare ganzzahlige Stand. Der obige Test ist genau $N_i(k+1)-N_i(k)=1$. Die vertraute Schwellenrekursion folgt aus der eindeutigen Bilanzzerlegung. Auf der idealen Bahn kann die Auswahl konstruktiv im vorhandenen quadratischen Zahlkörper getroffen werden. Die allgemeinen Aussagen auf der reellen Vervollständigung sind Relationen und Äquivalenzen mit expliziten Existenznachweisen im genannten Geltungsbereich. Eine allgemeine Entscheidungsprozedur für Gleichheit beliebiger reeller Zahlen wird nicht verwendet.

Das Verfahren bestimmt auch den frühen Kontakt mit Anteil $81/337$ und den späten mit $256/337$. Der frühe Test ist $r_i(k)+(81/337)w_i(q_k)\ge T$. Ein aktives Signal ohne frühen Test fällt auf den späten Kontakt. [README_Counter.md](README_Counter.md) erläutert die Spezifikation und die zeitversetzte Gegenprobe.

## 5. Der zusammenhängende Satz und seine Grenze

In [Instrument.lean](Instrument.lean) stehen `long_instrument` und `cubic_instrument`. Mit $q_j$ aus Abschnitt 1 gilt für den konkreten kubischen Zeitplan

$$
\forall p\ \forall N\ \exists K\ \forall j\ge K:\quad
\operatorname{Instrument}(p,q_j,N).
$$

Das bedeutet im Einzelnen

1. Block 0 bleibt still. In jedem Block $1,\ldots,N+1$ liefert genau ein Kanal ein Signal. Die gesamte Folge stimmt punktweise mit der nativen konstruktiven Zählung überein.
2. Dieselbe Verfeinerung funktioniert für beide Arme, alle Früh- und Spätmasken und alle Fensterpaare innerhalb dieses Horizonts. Bei gleicher Blocknummer ist eine reine Signalkoinzidenz ausgeschlossen. Bei unterschiedlichen Blocknummern wird der versetzte Test exakt an die frühere Korrelation angebunden.
3. Die beiden Zeitkomponenten, die Rückgewinnung der signierten Antwort und der Ausschluss eines konstanten Boosts gelten für denselben Portzustand. Die Komponentenidentitäten gelten sogar für alle Schritte und alle Speicherhorizonte.

Der Beweis nutzt die strikten Schwellenabstände der kalibrierten Bahn an **beiden** Kontakten und eine endliche gemeinsame Verfeinerung. Die Schranken schließen das Vertauschen der Quantoren nicht ein. Ein festes endliches $j$ für alle Horizonte ist nicht nachgewiesen. $K$ wird hier nicht numerisch abgeschätzt.

[Calibration.lean](Calibration.lean) beantwortet zusätzlich den Einwand einer nachgeführten Schwelle. `fixed_threshold` beweist bei derselben endlichen Genauigkeitsaussage auch die unveränderte Einheitsschwelle für beide Zwischensalden. Für beliebige gemeinsame Schwelle $T_0>0$ und insgesamt $k-1$ Ausgaben nach $k\ge1$ Blöcken folgt aus exakter Bilanz

$$
k(T-T_0)=r_A(k)+r_B(k)-T_0,\qquad -T_0\le k(T-T_0)<T_0.
$$

Soll diese Gesamtzahl für alle $k$ gelten, erzwingt `necessary_scale` daher $T_0=T$. Dieser Umkehrschluss setzt die Gesamtzahl als Prüfkriterium ein. Er darf nicht zur Herleitung derselben Gesamtzahl benutzt werden.

### Was eine gemeinsame Kalibrierung voraussetzt

Die Ablesung verwendet die gemeinsame Skala $T=w_A(k)+w_B(k)$ aus dem Anfangszustand und eine gemeinsame Blockordnung. Die Maximalität der Ausgabe ist gesetzt. Für die Idealbahn kann jeder Arm im Voraus auf eins eingestellt werden. Als analytische Folgerung bestimmt auch ein einzelner Arm die Skala aus drei eigenen normierten Gewichten über $7T=8w_i(k)-2w_i(k+1)+8w_i(k+2)$. Die räumliche Verfügbarkeit der Zeitmarken und der Messdaten bleibt offen.

[Kalibrierung.md](Kalibrierung.md) unterscheidet getrennte Kalibrierung, verschiedene Schwellen und die Forderungen „höchstens eine“ und „genau eine“ Ausgabe. Die Zusatzrechnung und die neuen Schwellentests liegen außerhalb der unabhängigen Prüfung von `7f6ea7ba`. Der [Prüfbericht zum Aufbau](HANDOFF.md) nennt die genaue Reichweite und die Importfolge.

## 6. Noch zu beweisen

**Eine gemeinsame dynamische Realisierung** ist das verbleibende Ziel. Dafür müssen drei Übergänge am selben Zustand geprüft werden.

| Übergang | Bereits bewiesen | Offene Beweispflicht |
|---|---|---|
| Präparation | Die zwei Kontraste sind an endlichen Effektbildern und am erhaltenen Präfix berechenbar. | Erzeuge die orientierte Referenz, die Portladung und den Zeiger aus einer vorwärts laufenden Wechselwirkung mit ausgewiesener Energiebilanz. |
| Ablesung | Der Signaltest ist eine Funktion der verfügbaren Zustandsdaten im angegebenen Geltungsbereich. | Konstruiere zwei tatsächlich beschriebene Ereignisspeicher. Zeige für sie, wann alle verfügbaren Einheiten ausgegeben werden, ohne die Ausgaberegel schon als Übergang oder Randbedingung einzusetzen. Behandle Rückwirkung und Nachschub. |
| Zeitzuordnung | Dieselbe Antwortbahn erzeugt Komponenten und vorbereitete Parität. Die geschützte Runde sieht die Parität nicht. | Leite aus einem fortlaufenden Quell- und Detektorzustand die Zuordnung von Ableseschritt, Schreibkontakten, H-Ereignis, Ortsmarken und Laborzeiten her. |

Die Verzögerungsvariante zeigt die Unabhängigkeit der zweiten und dritten Frage von bloßen Raten. [Vergleich.md](Vergleich.md) bewertet den Test gegenüber der Originalarbeit. [HANDOFF.md](HANDOFF.md) enthält Nachweise und Prüfpfad.
