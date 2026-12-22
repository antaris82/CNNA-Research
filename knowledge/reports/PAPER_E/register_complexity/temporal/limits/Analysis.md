# Welche Grenzen kontrollieren Zählerereignisse?

**Status.** §§1–3 erläutern die genannten Lean-Sätze. Der explizite ganzzahlige Fehlermodul, die Kreisintegrale, die zweiseitige Fortsetzung und der Ausschluss einer stetigen Ablesung sind analytische Herleitungen in der üblichen reellen Darstellung. Die numerischen Prüfungen stehen gesondert in [numerics.log](evidence/numerics.log). Für den Zusammenhang der verwendeten Portkarte mit Ω siehe [ElasticPort](ElasticPort.md).

## 1. Die Schwelle ist das Problem

Der vorhandene Zähler addiert den Eingang $u$ zum aktuellen Rest $r$. Bei $r+u\ge1$ meldet er einen Zuwachs und zieht eins ab. Vorausgesetzt sind $0\le r<1$ sowie $0\le u\le1$. Für die zusammengefasste Abrechnung beliebig großer nichtnegativer Summen verwenden wir die produktive Spezifikation $m+r=x$, $m\in\mathbb N$, $0\le r<1$. Das ist die euklidische Zerlegung einer reellen Größe mit ganzzahligem Quotienten. Die Existenz für alle reellen Eingaben ist konstruktiv anspruchsvoll. Die Eindeutigkeit für gegebenen Nachweis gilt nach `exact_bin_unique` ohne diese Voraussetzung.

Aus der Bilanz bei leerem Start folgt $0\le W_n-N_n<1$. Das kontrolliert die Rate. Zwei um beliebig wenig voneinander entfernte Summen können dennoch auf verschiedenen Seiten einer ganzzahligen Schwelle liegen.

Setze $\sigma=\sqrt7$, $\cos\theta=-3/4$, $\sin\theta=\sigma/4$. Schreibe $z_k=(x_k,y_k)=(\cos k\theta,\sin k\theta)$ für die vorhandene native Bahn. Es gelten

$$
w_A(k)=\tfrac12+x_ky_k,\quad w_B(k)=1-w_A(k),\qquad
W_n=\sum_{k<n}w_A(k)=\frac n2+\frac{-3/4-\cos((2n-1)\theta)}{\sigma}.
$$

$W_0=0$. Das B-Gewicht ist $n-W_n$. Früh liegt für A der Wert $V_n=W_n+\lambda w_A(n)$ vor, mit $\lambda=81/337$, spät $W_{n+1}$. Die beiden Werte für B erhält man durch Konjugation in $\mathbb Q(\sqrt7)$. Die Sternoperation in diesem Abschnitt wechselt das Vorzeichen von $\sqrt7$. Sie ist von der komplexen Konjugation der Portkarte zu unterscheiden.

* Früh ist der rationale Anteil $(n+\lambda)/2$ wegen $0<\lambda<1$ keine ganze Zahl. Die eindeutige Darstellung in $\mathbb Q(\sqrt7)$ schließt jede genaue Schwelle aus.
* Spät beträgt die erste Summe $1/2$. Bei allen weiteren Summen ist der $\sqrt7$-Koeffizient ungleich null. Dies benutzt die bereits bewiesene Nichtrückkehr der Phase.
* **Späterer Beginn.** Für jede Startposition $m\ge1$ und jede positive Länge $n$ ist $W_{m+n}-W_m$ irrational. Ein rationaler Wert würde gleiche Beiträge der irrationalen Koeffizienten verlangen, folglich $v_{m+n-1}=v_{m-1}$ mit $v_j=\cos((2j+1)\theta)$. Nach `v_injective` ist das unmöglich. Die Differenz zweier dieser Kosinuswerte ist bis auf einen Faktor zwei das Produkt zweier nichtverschwindender Sinuskomponenten. Dasselbe Resultat gilt für B.

Ein verdeckter Beginn wird damit ohne besondere Wahl eines Startphasenindex zugelassen. Bei einem früheren gemeinsamen Nullstart gibt es nach einem Block ein positives Restpaar mit Summe eins. Seine Summe bleibt eins. Ab dann hat jeder Block genau einen Zuwachs. Der Beweis verwendet die tatsächliche Zählregel und den paarweise komplementären Zufluss. Die vorherige Gleichheit der Restsumme mit eins wird per Induktion gewonnen. Innerhalb des Blocks gilt sie im Allgemeinen nicht.

## 2. Die Quantoren der Robustheit

Für den kalibrierten Nullstart bei Index null, beide Arme und beide Kontakte zeigt `all_contacts`

$$
\forall H\ \exists j\ \forall n\le H\ \forall i\in\{A,B\},\ e\in\{\mathrm{früh},\mathrm{spät}\}:
\quad m_{i,e,n}+2^{-j}\le W_{i,e,n},\quad W_{i,e,n}+2^{-j}<m_{i,e,n}+1.
$$

Der Zählerstand $m_{i,e,n}$ wird in der Originalrekursion gebildet. Für alle Approximationen mit entsprechend kleinem **kumuliertem** Fehler ergibt sich derselbe Stand. Die positive Toleranz wird über rationale Zwischenwerte und endliche Maxima in der nativen Ordnung gewonnen. Der Satz ist eine Existenzaussage in Prop. Ein numerischer Algorithmus folgt unten.

`approximate_trains` verwendet die bereits vorhandenen Fehlerbudgets für Züge rationaler Eingaben. Für `finite_trace_limit` reicht punktweise Konvergenz der kumulierten Summen nichtnegativer rationaler Eingaben. Dann gibt es für jedes $H$ eine einzige Näherungsstufe $K$, ab der sämtliche Stände bis $H$ stimmen. Die Eingabelisten im Satz dürfen für verschiedene Präfixe verschieden sein. Für eine Ereignisfolge müssen sie verträgliche Präfixe eines Laufs darstellen. Aufeinanderfolgende Differenzen liefern dann sämtliche Einzelzuwächse, und jede endliche daraus gebildete Korrelation stimmt exakt. Ein kleiner konstanter Fehler pro Summand kontrolliert die Summe nur mit einem zusätzlichen Längenfaktor.

**Direkter Anschluss an Ω.** In `Deep` bezeichnet $Y_{n,j}$ die Projektion eines festen benannten Zustands auf eine endliche, disjunkte Familie immer tieferer Seitenregionen. Ihre Anzahl darf wachsen. Für jedes feste $n$ muss die kleinste Tiefe mit $j$ gegen unendlich wandern. Dem tatsächlichen CL-300-Eingang $S_n$ wird $Y_{n,j}$ zugefügt. Die Auslesung erfolgt nach vier geschützten Runden und einer beliebigen weiteren Speicherdauer $h(n,j)$. Die Normierung bleibt auf die ungestörte Eingangsenergie $2G$ kalibriert. Die verglichene Größe lautet

$$
\widetilde w_i(n,j)=\frac{\|P_i U^{4+h(n,j)}(S_n+Y_{n,j})\|^2}{2G}.
$$

Es gilt $\widetilde w_i(n,j)\to w_i(n)$ nach `signal_limit`. Für jedes endliche $H$ stabilisiert sich der eindeutige Quotient der aufsummierten Werte auf allen Blockgrenzen bis $H$ nach `deep_identification`. Die starken Voraussetzungen und der scharfe Mischterm stehen in [HiddenFeed](HiddenFeed.md). Der Satz behandelt eine additive Störung, keine allgemein gegebene Reduktionsabbildung. Für einen festen Zustand $X$ und die Reduktion $X-Y_j$ kann man separat die allgemeine Armschranke auf $-Y_j$ anwenden. Eine störungsabhängige Normierung ist ein anderer Test. Der direkte Tiefensatz gilt an **Blockenden**. An den beiden Einzelkontakten betrifft der Robustheitssatz eine nachgewiesene Approximation der jeweiligen Zwischensummen. Ein zusätzlicher Eingang kann auch außerhalb der beiden Sollkontakte schreiben.

**Explizite Untergrenze außerhalb von Lean.** Schreibe $x_k=A_k/4^k$, $y_k=\sigma B_k/4^k$. Die ganzzahlige Rekursion lautet $(A_{k+1},B_{k+1})=(-3A_k-7B_k,A_k-3B_k)$ ab $(1,0)$. Aus $W_{k+1}=(k+1)/2+\sigma B_kB_{k+1}/(2\cdot16^k)$ und $V_k=W_{k+1}-(1-\lambda)w_A(k)$ folgt für beide Kontakte ein gemeinsamer Nenner $D_k=674\cdot16^k$ der beiden rationalen Koeffizienten. Für einen der Werte $X$ und die nächstgelegene ganze Zahl $m$ ist $D_k^2(X-m)(X^\ast-m)$ eine ganze Zahl ungleich null. Für beide Kontakte gilt $|X-X^\ast|\le\sigma/2$, früh durch Konvexität aus $V_k=(1-\lambda)W_k+\lambda W_{k+1}$. Daher gilt gleichzeitig bis einschließlich $H$

$$
\mathrm{dist}(X,\mathbb Z)\ \ge\ \frac{2}{(1+\sigma)D_H^2}>\frac{1}{2D_H^2}.
$$

Die Schranke ist sehr konservativ. Das Skript [check.py.txt](check.py.txt) bestimmt jede Distanz mit ganzzahliger Quadratwurzel in einem Intervall der Länge $2^{-64}$. Es rundet negative irrationale Beiträge nach unten. Für die Blöcke 0 bis 2047 beträgt das kleinste frühe Intervall in Einheiten $2^{-64}$ abgerundet 3122635956207111, das späte 5763142489223776. Ein kumulierter Fehler von höchstens $2^{-13}$ ist damit auf diesem Ausschnitt für beide Kontakte sicher. Diese Aussage erfordert keine Dezimalrundung.

## 3. Warum die Logikstärke vom Ziel abhängt

Bei dem hier benutzten benannten Energieraum liegen bereits Approximationsinformationen vor. Die Vervollständigung ist von der Frage zu trennen, welche Grenzinformationen aus bloß beschränkten Daten konstruiert werden können. Eine abzählbare Familie von Richtungen oder Tiefen ändert durch eine Entscheidung über eine Folge ihre Mächtigkeit nicht. Schon abzählbar beschriebene Approximationen können einen überabzählbaren Raum von Grenzwerten präsentieren.

* Im Projekt behandelt G746BoundedEnergyTailTightLPO die allgemeine Gewinnung von Restkontrolle aus einer Energieschranke. `r27RationalTailTight_iff_LPO` gilt für die dortige rationale Klasse. Die reelle Äquivalenz hat im Satz den Zusatz SequenceLifting. CL220RegionalLogic unterscheidet regionale Entscheidbarkeit (WLPO) von Auflösung und starker Aussage (LPO). Diese unterschiedlichen Problemstellungen sind keine pauschale Voraussetzung jeder Rechnung mit Ω.
* LPO bezeichnet hier für jede binäre Folge die Alternative, dass ein positiver Eintrag existiert oder alle Einträge null sind. In der produktiven GenesisDRPExactRealDrain ist die Existenz der exakten halboffenen Restzerlegung für **jedes** reelle $y\in[0,1]$ zu LPO äquivalent. Bei $y=1$ ist der Gleichheitsfall entscheidend. Eine bloße abgeschlossene Restmenge würde Mehrdeutigkeit an den Rändern zulassen.
* `variable_pulse_iff_lpo` führt diese Grenze auf eine reale Familie desselben Apparats zurück. Die anfangs beidseitig dunkle Quelle $S(x,0)$ liefert im A-Register $Gx^2$. Bei **fester** Einheit $G$ durchläuft $x^2\le1$ das ganze Einheitsintervall, denn die native nichtnegative Wurzel existiert. Eine fallweise Normierung auf die eigene Pulsenergie würde diese Variation entfernen.
* `unknown_load_iff_lpo` untersucht ausdrücklich die zusätzliche Regel, die Energie dieser verdeckten Komponente in Einheiten $2G$ als Anfangsladung $x^2/2$ zu verbuchen. Zusammen mit dem regulären ersten Block lautet die zu zerlegende Summe $(1+x^2)/2$. Exakte Entscheidung für alle solchen Ladungen ist wiederum äquivalent zu LPO. Das Verdoppeln der Summe überträgt die Entscheidung auf $x^2<1$ oder $x^2=1$. Die Gleichheit der Norm mit einem Guthaben ist eine Hypothese. Eine doppelte Gutschrift derselben später eintreffenden Energie wäre unzulässig.

Die beiden Äquivalenzen sind Reduktionen von Aufgaben. Weder wurde LPO als Axiom verwendet noch ist damit ein allgemeines physikalisches Unmöglichkeitsresultat bewiesen. Die spezielle kalibrierte Bahn vermeidet den problematischen Gleichheitsfall.
