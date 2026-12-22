# Paper E · Welche Zählerregel erzwingen die Portgewichte?

Autor ChatGPT. Die vier Module trennen die Gewinnung der Gewichte, die mathematische Auswertung und die physikalische Realisierung eines Zählers. Der Satz über die Rekursion ist eine Äquivalenz. Er verlegt die offene Beweispflicht auf eine Eigenschaft, die an einem künftigen Detektormodell unabhängig von seiner Rekursion geprüft werden kann.

## 1. Kumulierte Gewichte und ganze Ausgaben

`IntrinsicCounter.lean` verwendet die native Folge `feed i n` mit den beiden Kanälen $i=A,B$ (`false`, `true`). Bei der kalibrierten Bahn gilt nach `Trajectory.lean`, `calibrated_deposit` und `ideal_history`

$$
w_i(n)=\operatorname{eval}(\texttt{feed}\ i\ n),\qquad
W_i(n)=\sum_{k<n}w_i(k)=\operatorname{acc}_i(q_0,n),\qquad q_0=(1,-1).
$$

$W_i(n)$ bezeichnet den Zufluss vor Block $n$. Die Wahl der Summe setzt voraus, dass alle relevanten Zuflüsse seit Beginn der Bilanz erfasst sind. `full_range` ergibt $0\le W_i(n)\le n$ aus $0\le w_i(k)\le1$. $W_i(0)=0$ gilt für diese Summe. Ein früherer ungemessener Zufluss oder ein zusätzlicher interner Vorrat ist darin nicht enthalten.

Bei der Einheitsschwelle bezeichne $m$ die bisherige Zahl ganzer Ausgaben und $r$ den noch verfügbaren Rest. Die vorhandene Spezifikation `ffDRPExactRealDrainSpec` lautet

$$
\operatorname{Spec}(W,m,r)\quad\Longleftrightarrow\quad
m+r=W,\qquad 0\le r<1,\qquad m\in\mathbb N_0.
$$

Die Einbettung des nativen `TreeN` in `TreeR QStar` wird in den Formeln unterdrückt. Die Bedingung $r<1$ hat echten Gehalt. Bis zum betrachteten Ablesepunkt muss jedes vollständig verfügbare Quantum ausgegeben worden sein. Das halboffene Intervall legt das Verhalten bei exakter Gleichheit fest.

### Konstruktion ohne vorherigen Zählerzustand

`Greatest W m` fordert $m\le W$ und $k\le m$ für jedes finanzierbare ganze $k\le W$. `paid` leitet dies aus jeder gültigen reellen Zerlegung ab. Für $W=\operatorname{eval}(z)$ mit $z$ in der vorhandenen Darstellung `Quad` von $\mathbb Q(\sqrt7)$ beweist `maximal_iff` auch die Umkehrung mit $r=W-m$. Diese Umkehrung verwendet die effektive Trennung vom Nullpunkt für von null verschiedene Werte des quadratischen Zahlkörpers.

`select z N` sucht ab der ganzzahligen Obergrenze $N$ abwärts. Die Entscheidung für $k$ verwendet `decideNonneg` auf $(z_1-k)+z_2\sqrt7$. Die Suche rekursiert über die Kandidatenzahl. Sie benötigt weder frühere Zählerstände noch `countStep`. `selected` beweist die Maximalität unter $0\le W<N+1$. Für die native Folge genügt $N=n$. `identified`, `identify`, `calibrated` und `drain_iff` ergeben eindeutig

$$
m_i(n)=\operatorname{pick}(i,n),\qquad
r_i(n)=\operatorname{eval}(\operatorname{carry}(i,n)).
$$

`no_initial_offset` ergibt $(m_i(0),r_i(0))=(0,0)$ für den genannten Bilanzbeginn. Die Aussage lässt den mikroskopischen Detektorzustand offen. Für beliebige konstruktive reelle Daten wird hier keine allgemein entscheidbare Abrundung behauptet.

### Aus einer Bilanz folgt die Rekursion

Für reelle $W,r,w,r'$ mit gültigem Ausgangszustand und $0\le w\le1$ beweisen `step_forced` und `update_iff`

$$
\operatorname{Spec}(W+w,m',r')\quad\Longleftrightarrow\quad
\begin{cases}
m'=m,\quad r'=r+w & r+w<1,\\
m'=m+1,\quad r'=r+w-1 & r+w\ge1.
\end{cases}
$$

Die natürliche Zahl $m$ bleibt finanzierbar. Weil $r+w<2$ gilt, kann höchstens ein weiteres Quantum ausgegeben werden. Die Zerlegung entscheidet damit auch die Seite der Schwelle. Monotonie und binäre Zuwächse sind Folgerungen. Der Beweis setzt zwei gültige Zerlegungen voraus oder konstruiert sie wie oben für die kalibrierte Bahn.

`pick_update` setzt die unabhängig bestimmten Maxima ein. Erst `agreement`, `coincides`, `pick_run` und `step_exact` identifizieren das Ergebnis mit `countStep` und `run` aus CL-288. `substep_spec` und `substep_forced` führen die Suche auch für die beiden Schreibkontakte mit Gewichtsanteilen $81/337$ und $256/337$ aus `WriteWeights.lean` durch. Am frühen Kontakt ist der Suchrahmen $n+1$ ausreichend. `contact_book` vergleicht beide Ablesungen mit dem bisherigen Kontaktzähler. Die Gültigkeit der Spezifikation an einem Zwischenkontakt ist für einen physikalischen Detektor eine stärkere Forderung als ihre Gültigkeit nur an Blockgrenzen.

## 2. Lokales Kriterium bei beliebiger positiver Schwelle

`LocalGate.lean` arbeitet ohne Division mit $T>0$. `Spec T W m r` fordert $mT+r=W$ und $0\le r<T$. Für zwei Ablesungen gelte

$$
W=tT+d,\quad W'=(t+p)T+d',\quad W'=W+u,\quad 0\le u\le T.
$$

$t,p$ sind ganze nichtnegative Zahlen. $p$ ist der ganzzahlige Übertrag der Uhr, während die halbe Phase unten die Werte $0,1/2$ annimmt. Ein Paar $(l,h)$ erfüllt `Fits`, wenn $0\le d+lT-hT<T$ gilt. Es genügt ein beliebiges passendes Paar an jedem Ende.

`unique` und `local_balance` ergeben $m+l=t+h$ sowie $r=d+lT-hT$. `increments` und `gate` liefern bei gültigen Zerlegungen an beiden Enden genau die beiden Möglichkeiten

$$
\begin{aligned}
m'=m&\iff p+h'+l=h+l',\\
m'=m+1&\iff p+h'+l=h+l'+1.
\end{aligned}
$$

Damit verschwindet $t$ aus der Ereignisentscheidung. Die Herkunft des gemeinsamen Takts wird in `SyncOmega.lean` und `RunningMeter.lean` behandelt. `gate` selbst setzt die beiden Darstellungen für $W,W'$ voraus.

## 3. Warum drei lokale Fälle genügen

`Band.lean` verwendet die echte Portrotation $(c,s)=(-3/4,\sqrt7/4)$ und die Potentiale aus `Primitive.lean`. Für $q=(a,b)$ ist $T=(a^2+b^2)/2$. Die Hilfsform $L$ ergänzt die phasenempfindliche Form $Q$.

$$
Q=s(b^2-a^2)+2cab,\qquad L=c(b^2-a^2)-2sab,\qquad
Q^2+L^2=(a^2+b^2)^2.
$$

`form_circle` beruht auf einer im Kernel geprüften Polynomidentität und $c^2+s^2=1$. Daher gilt nach `form_bound` und `potential_bound` für $F_A=Q/(2\sqrt7)$ und $F_B=-F_A$

$$
|F_i(q)|\le T/\sqrt7.
$$

`turn_norm` erhält $T$. `potential_change` und `change_strict` ergeben für $T>0$ und jedes $n$

$$
|F_i(q_n)-F_i(q_0)|\le 2T/\sqrt7<T.
$$

Mit $\phi_n\in\{0,1/2\}$ aus `ParityHit.canonical` folgt in `phase_band` die für die Ablesung ausreichende Schranke

$$
-T<d_n=\phi_n T+F_i(q_n)-F_i(q_0)<2T.
$$

Sie ist unabhängig von der Länge der Vorgeschichte. `offset_eq` aus `RunningMeter.lean` identifiziert $d_n$ mit dem Wert an den beiden Ablesepunkten. `ternary` beweist aus der Schranke und einer vorhandenen gültigen Zerlegung, dass eines der folgenden Paare passt. `offset_cuts` charakterisiert jedes Paar direkt.

| Bereich | $(l,h)$ | $m$ |
|---|---|---|
| $d_n<0$ | $(1,0)$ | $t-1$ |
| $0\le d_n<T$ | $(0,0)$ | $t$ |
| $T\le d_n$ | $(0,1)$ | $t+1$ |

Im ersten Fall erzwingt die Zerlegung $t\ge1$. Für die lokale Ermittlung der Indizes genügen zwei Schwellenvergleiche. Bei konstruktiv gegebenen beliebigen reellen Daten bleibt ihre Entscheidbarkeit ohne zusätzliche Zeugen offen. `ternary` ist eine Aussage in `Prop`. Das Modul beansprucht keinen universellen Algorithmus, der ohne solche Voraussetzungen jede exakte Grenzlage erkennt.

## 4. Gegenprobe mit einem Block Verzögerung

`Latency.lean` behält beide tatsächlichen Gewichtsfolgen bei. Kanal A bleibt unverändert. Kanal B zahlt stets einen Block später aus und erfasst das aufgeschobene Guthaben im Vorrat. Am Anfang sind beide Größen null. Für $n\ge0$ gilt

$$
\widetilde m_B(n+1)=m_B(n),\qquad
\widetilde r_B(n+1)=r_B(n)+w_B(n).
$$

`solvent`, `delayed_binary` und `marginal` belegen exakte Bilanz, $0\le\widetilde r_i(n)<2$, binäre Zuwächse und $0\le m_i(n)-\widetilde m_i(n)\le1$ für jeden Horizont. Nach Division durch $n>0$ ergibt sich unmittelbar ein Unterschied der Einzelraten von höchstens $1/n$. `deferred_credit` weist in jedem entsprechend verschobenen Fenster von vier aktiven Blöcken eine Stelle mit Guthaben von mindestens eins und verletzter Maximalität nach.

Die zeitliche Folge ändert sich systematisch. Der aktive Pulsindex $j$ bezeichnet Block $j+1$. Aus `TimeCorrelation.window_discrepancy` folgt für jedes aktive Fenster $|\sum(D_A-1/2)|<2$. Viermal dieselbe Seite würde die strikte Schranke verletzen. `no_four`, `reach` und `turn` liefern daher für jede Richtung einen Seitenwechsel innerhalb von sechs aufeinanderfolgenden Übergängen (`switch_within_six`). Nach `next_lagged` treffen in Block $j+2$ der A-Puls mit Index $j+1$ und der B-Puls mit Index $j$ zusammen. Für jedes $k\ge0$ liegen unter den Blöcken $k+2,\ldots,k+7$

- mindestens ein Doppelereignis (`repeated_double`),
- mindestens ein Block ohne Ereignis (`repeated_silence`).

Die Aussagen beziehen sich auf dieselbe unverschobene Zuordnung der Ereignisfenster in beiden Varianten. Ein experimentell vermessener und kompensierter Laufzeitunterschied wäre eine andere Zuordnung.

## 5. Offene Beweispflicht

Ein unabhängiges physikalisches Modell müsste den beobachteten ganzzahligen Speicherzuwachs, die gemeinsame Kalibrierung, den Bilanzbeginn sowie die vollständige Ausgabe aller finanzierbaren Einheiten bis zum jeweiligen Kontakt rechtfertigen. Ein Nachweis allein über kleine relative Zählfehler im Grenzwert reicht nach der Gegenprobe selbst bei exakter Bilanz und identischem Portsignal nicht aus. Insbesondere belegt das Potential einen phasenabhängigen Beitrag zum Zufluss. Die Identifikation eines verbleibenden Zustandsvektors mit einem unter der Schwelle gespeicherten Zählerrest verlangt ein weiteres dynamisches Argument.

## 6. Früher und später Kontakt auf der Ω-Bahn

`Contacts.lean` verbindet `ContactLimit.lean`, `Detector.lean` und `GateLedger.lean`. Für den Referenzzustand $x$ und den momentanen Zustand $y$ liest `EarlyVisible` die Kapazität $T$ aus $x$, die Abweichung $d$ aus `visible` und das Gewicht $w$ aus `deposit` der zurückgewonnenen Portkoordinaten von $y$. Die Bedingung lautet

$$
\exists(l,h)\in\{(1,0),(0,0),(0,1)\}\quad
0\le R=d+lT-hT<T,\qquad T\le R+\frac{81}{337}w.
$$

Hier bezeichnet $R$ den Ausdruck $d+lT-hT$. Die Definition benötigt keinen Blockindex, keine laufende Summe und keinen rekursiven Zählerzustand. `early_visible` identifiziert diese Ablesung bei positiver Kapazität und stabiler Anfangsgrenze des Blocks mit `Early`. Unter `Mid` stimmt sie nach `early_iff` mit der ersten Kontaktmarke der kalibrierten Bahn überein. Dazu wird die vollständige Zwischenbilanz um den gemeinsamen bisherigen ganzzahligen Anteil gekürzt. Im Fall einer ersten Ausgabe bleibt mindestens $T$ vor Auszahlung verfügbar, im anderen Fall strikt weniger.

Das späte Ereignis liegt vor, wenn `Signal` für den ganzen Block gilt und das frühe Ereignis ausbleibt. `late_iff` benutzt die Stabilität beider Blockgrenzen, `Mid` und die bereits bewiesene Identität zwischen der Summe beider Kontakte und dem binären Blockzuwachs. `VisibleGate` lässt beide Kontakte getrennt durch vorgegebene boolesche Masken zu. `visible_gate_iff` beweist die Übereinstimmung mit `GateLedger.selected`.

`gate_prototype` liefert bei der Langfensterbedingung für jeden festen endlichen Horizont $n$ ein gemeinsames $K$. Für alle Näherungen $j\ge K$, beide Arme, alle Masken und Blockindizes bis $n+1$ einschließlich des stillen Startblocks gilt die Zuordnung. Gleich indizierte Blöcke liefern kein gemeinsames Signal. Die Quantoren erlauben eine von $n$ abhängige Genauigkeit.

`visible_isolation` setzt zusätzlich voraus, dass die beiden sichtbaren Signale innerhalb der jeweiligen Zeitfehler $e_A,e_B$ um ihre Blockzeiten und innerhalb $w_A,w_B$ um eine gemeinsame Referenzzeit liegen würden. Der Abstand verschiedener geordneter Blockzeiten muss strikt größer als $e_A+w_A+e_B+w_B$ sein. Dann ist eine gemeinsame sichtbare Registrierung ausgeschlossen. Der Satz erzeugt weder die Referenzzeit eines experimentellen Triggers noch diese Fehlergrenzen. Er betrifft die definierten Signale ohne Zusatzereignisse.
