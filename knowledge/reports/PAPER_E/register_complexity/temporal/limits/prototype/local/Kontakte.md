# Kontaktbilanzen des geschützten Ω-Registers

Die beiden Dateien `ContactDynamics.lean` und `ContactMerge.lean` arbeiten im Namensraum `CNNA.PaperEContact`. Die Frage ist, ob der geschützte Schreibvorgang den Zeitpunkt einer ganzzahligen Ausgabe festlegt. Die Beweise trennen drei Ebenen.

* Die tatsächliche Registerdynamik speichert das gesamte zugeführte quadratische Gewicht.
* Für dieselben beiden Schreibkontakte eines Blocks existieren verschiedene Ablesungen mit gleicher Bilanz am Blockende. Ein konkretes Beispiel liegt auf der idealen Ω-Bahn und auf hinreichend genauen Präparationen mit langem Born-Fenster.
* Eine zusätzliche Forderung an das Zusammenlegen gleicher Eingabebilanzen bestimmt den Stand bei jedem idealen Kontakt eindeutig. Für alle ganzzahligen Vielfachen dieser Bilanzen wird eine solche Fortsetzung konstruiert. Dass die Detektordynamik diese Forderung physikalisch erfüllt, ist offen.

## 1. Was im geschützten Register geschieht

`ContactDynamics` importiert `SeedBounds`, darüber `Calibration` aus dem Prototyp. `protected_total` setzt `g.arity = TreeN.zero` voraus und gilt für jeden Zustand `x` in `OmegaHaarNamedEnergyCompletion p`, jeden Schrittparameter `f`, jeden Arm `i` und jede endliche Präfixlänge `n`. Sei $U$ die geschützte Runde, $d_{i,r}$ die reelle Registerkoordinate mit Alter $r$ und $z_i(x)$ die frisch einlaufende Koordinate. Dann gilt unmittelbar aus `ff_drp_exact_regional_update`

$$
S_i(x,n)=\sum_{r<n}d_{i,r}(x)^2,\qquad
S_i(Ux,n+1)=S_i(x,n)+z_i(x)^2 .
$$

Links wächst die erfasste Länge um eins. Dies ist eine Aussage über mitgeführte Präfixe. Bei einem festen Fenster müsste der hinauswandernde Randterm berücksichtigt werden.

Soll dieselbe unveränderte Bilanz außerdem eine Ausgabe von $m$ Einheiten zum positiven Preis $P$ finanzieren, würde

$$
mP+2S_i(Ux,n+1)=2S_i(x,n)+2z_i(x)^2
$$

gelten. `no_register_debit` erzwingt $m=0$. Der Faktor zwei entspricht der Konvention des Registergewichts. Die Aussage betrifft eine zusätzliche Entnahme aus genau diesen Freiheitsgraden. Sie lässt eine Umklassifikation gespeicherter Anteile, eine andere Energiereserve oder eine Dynamik mit Rückwirkung offen. Die Bilanz bezieht sich auf die quadratische Modellgröße. Eine physikalische Energiemessung in Joule ist damit nicht bewiesen.

## 2. Zwei Kontakte derselben Kalibrierung

Der Blockindex $k$ beginnt bei null. Für die Orientierung $q$ der Quelle liefert `recover p (journey p q k)` nach `read_journey` das Paar $q_k=(x_k,y_k)$. Die kalibrierte Registerquelle verwendet $(x_k,-y_k)$. Damit gelten

$$
w_A(k)=x_k^2/2,\quad w_B(k)=y_k^2/2,\quad
T=\mathrm{capacity}(q)=w_A(k)+w_B(k),\quad
W_i(k)=\sum_{\ell<k}w_i(\ell).
$$

Der Referenzfall ist $q=(1,-1)$, also $T=1$. Im Code ist `false` der Arm A und `true` der Arm B. Beim Kontaktargument `e` steht `true` für früh und `false` für spät. `energy` ist zweimal das Quadrat von `fresh` am Rundenindex 2 bzw. 3 des geschützten Laufs. Mit $G=\mathrm{ffDRPRecordGain}(\mathrm{apparatus},1)>0$ und $d=2G$ liefern `binding`, `sum` und `cash_eq` über `write_split` und `hardware`

$$
e_i^f(k)=d\,\eta w_i(k),\qquad e_i^s(k)=d(1-\eta)w_i(k),
\qquad \eta=\frac{81}{337}.
$$

$$
\begin{aligned}
C_i^f(k)&=dW_i(k)+e_i^f(k),\\
C_i^s(k)&=C_i^f(k)+e_i^s(k)=dW_i(k+1).
\end{aligned}
$$

Die Größen $C_i^e$ heißen `cash`. Es sind kumulierte Eingabebilanzen bis einschließlich des jeweiligen Kontakts. Die neuen Summanden beruhen auf den tatsächlichen geschützten Runden. Das Aufsummieren über Blöcke geschieht im Präparations- und Ableseprotokoll. Die Gleichung setzt keinen durchgehend betriebenen Apparat voraus, der die Folge aller kalibrierten Quellenläufe autonom aus einem einzigen Anfangszustand erzeugt.

## 3. Derselbe Block mit verschiedenen Ausgabezeitpunkten

Mit $m_k=\mathrm{pick}(i,k)$ und $r_k=W_i(k)-m_kT$ beschreibt `Stable` den Zustand $0\le r_k<T$. Für die frühe Zwischenablesung mit kumuliertem Stand $a$ und Rest $r$ fordert `Ledger`

$$
\begin{aligned}
d(aT+r)&=C_i^f(k),\\
d(m_{k+1}T+r_{k+1})&=d(aT+r)+e_i^s(k),\\
0&\le r<2T,\qquad
a-m_k,\ m_{k+1}-a\in\{0,1\}.
\end{aligned}
$$

Die Blockrandstände sind absichtlich fixiert. Der Spielraum $r<2T$ erlaubt eine noch nicht ausgegebene Einheit. Die konkurrierenden Regeln betreffen nur den Zwischenstand. Beide haben für jedes gemeinsame Blockende exakt dieselben kumulierten Ausgaben und damit dieselbe Rate über volle Blöcke.

Unter $T>0$ und `Stable` an beiden Blockrändern zeigt `delayed` die Zulässigkeit von $a=m_k,\ r=r_k+\eta w_i(k)$. Der frühe Stand braucht dabei keine künftige Eingabe. Die späte Ausgabe verbucht den Blockzuwachs. Unter der zusätzlichen Zwischenbedingung `Mid` zeigt `immediate` die Existenz einer Ablesung mit $r<T$. `Mid` setzt die korrekte Lage des Referenzstands in der frühen Zelle voraus. Im idealen Fall wird sie in `ideal_midpoint` bewiesen.

`alternatives` zeigt bei $r_k+\eta w_i(k)\ge T$, dass sich die beiden Stände um genau eins unterscheiden, ihre Reste um $T$. Der Referenzindikator `fires` und die aus den Ω-Zuständen rekonstruierte Frühbedingung `EarlyVisible` gelten gleichzeitig. Zwei physisch verschiedene Gesamtentwicklungen werden dafür nicht benötigt. Formal verglichen werden zwei Ablesungen derselben Bahn.

### Exakter Zeuge

Im vierten Block $k=3$ des Arms A liefern `SeedBounds.third`, `acc₃` und `w3`

$$
D_3=-15\sqrt7/64,\qquad
W_A(3)=3/2+D_3,\qquad
w_A(3)=1/2-(3/4)D_3 .
$$

Aus $5/2\le\sqrt7\le 8/3$ folgen $7/8\le W_A(3)<1$ und $w_A(3)\ge3/4$. Schon $\eta(3/4)\ge1/8$ genügt für den frühen Übertritt. Die Beweise verwenden die exakte Ordnung der quadratischen Erweiterung und den Polynomprüfer. `before`, `first_contact`, `after`, `ideal_alternatives` und `ideal_fire` ergeben

$$
m_3=0,\qquad
(a,m_4)=(1,1)\ \text{oder}\ (0,1).
$$

Die Ausgabe ist also entweder früh oder spät möglich. `born_alternatives` zeigt dieselbe Mehrdeutigkeit für jede Fensterfolge mit `LongWindow` ab hinreichender Genauigkeit. Daraus folgt keine gleichmäßige Aussage für alle zukünftigen Blöcke.

## 4. Wie sich die maximale Ausgabe charakterisieren lässt

`ContactMerge` importiert `ContactDynamics` und `Drift`. `Repeatable P W m` ist eine zusätzliche Verträglichkeitsforderung an einen einzelnen kumulierten Stand $m$ bei Eingabebilanz $W$ und Preis $P>0$. Sie betrifft hypothetische Vielfache derselben Bilanz. Die Folge der aufeinanderfolgenden, im Allgemeinen verschiedenen Inputs der Phasenbahn ist davon zu unterscheiden.

Es soll eine Folge ganzzahliger, nichtnegativer Stände $A_n$ und eine von $n$ unabhängige endliche Schranke $R$ geben, so dass

$$
A_0=0,\quad A_1=m,\qquad
0\le nW-A_nP\le R,\qquad
A_{n+1}\le A_n+m+1.
$$

Die letzte Ungleichung fordert, dass eine weitere identische Kopie höchstens eine zusätzliche Einheit über die Summe der beiden Einzelstände hinaus ermöglicht. Der Wert von $R$ ist frei. Es gibt keine Voraussetzung $R<P$ und keine Annahme der maximalen Auszahlung. Umgekehrt enthält das Zusammenlegungsgesetz eine substanzielle Einschränkung. Die Existenz einer Fortsetzung wird pro Kontakt verlangt. Die Definition liefert weder einen experimentellen Kopiervorgang noch ein einheitliches dynamisches Gerät für verschiedene Eingaben.

Durch Induktion ist $A_n\le n(m+1)$, also

$$
n\bigl(W-(m+1)P\bigr)\le R.
$$

Mit dem archimedischen Satz `slope` folgt in `closed_band`

$$
mP\le W\le (m+1)P.
$$

Liegt $W$ zwischen $jP$ und $(j+1)P$ strikt im Inneren, erzwingt `merge_unique` die Gleichheit $m=j$. Damit ist $m$ die größte bezahlbare Anzahl. Die strikte Untergrenze hat eine echte Funktion. `boundary` beweist bei $W=P$ sowohl die Zulässigkeit von $m=0$ als auch von $m=1$, mit $A_n=\max(n-1,0)$ bzw. $A_n=n$. Eine zusätzliche Regel für exakte Schwellentreffer wäre allgemein nötig.

## 5. Erfüllbarkeit und Anwendung an den beiden realisierten Kontakten

`merge_of_cells` leitet die Fortsetzbarkeit aus einer ganzen Familie halboffener Zellen $A_nP\le nW<(A_n+1)P$ ab. Dies ist die umgekehrte Beweisrichtung. Für die Notwendigkeit in Abschnitt 4 werden solche Zellen nicht vorausgesetzt.

Die idealen Eingaben $W=C_i^e(k)/d$ haben eine explizite Darstellung $z$ in $\mathbb Q(\sqrt7)$. Die Beweise `quad_cells` und `quad_repeat` verwenden bei Preis eins für $nW$ die vorhandene exakte Vergleichsentscheidung und eine endliche Suche `select` mit Obergrenze $n(j+1)$, sobald $j\le W<j+1$ gilt. In dieser Schranke bezeichnet $j$ den kumulierten Referenzstand. Seine Zelle folgt in `ideal_interior` aus `contact_interior`, `ledger` und `crossing_input`. Die Existenz der Fortsetzung ist damit konstruktiv bewiesen, ohne dass Abrundung beliebiger reeller Zahlen entscheidbar sein müsste.

`reprice_iff` zeigt die Invarianz unter gemeinsamer positiver Skalierung von Preis und Gewicht. Mit `contact_price` und `contact_output` erhält man für den idealen Fall, alle Standorte $p$, beide Arme, jeden Block und beide Kontakte

$$
\mathrm{Repeatable}\bigl(dT,C_i^e(k),m\bigr)
\quad\Longleftrightarrow\quad m=\mathrm{book}(i,e,k)_1 .
$$

Hier bezeichnet die tiefgestellte Eins die erste Komponente des Paars in Lean. Die Referenzstände sind damit unter der Fortsetzungsforderung eindeutig. Die ausgegebenen Einheiten lassen sich als Standdifferenzen ablesen. `delay_fails` schließt gerade die sonst bilanzverträgliche Verschiebung der Frühmarke aus Abschnitt 3 aus.

`finite_output` liefert für einen beliebig vorab festgelegten endlichen Horizont und Präparationen $q_j\to(1,-1)$ dieselbe Eindeutigkeit ab hinreichend großem $j$, wenn die Preise beider Arme nach Division durch $d$ jeweils gegen eins konvergieren. `local_born_output` spezialisiert die Aussage auf lange Born-Fenster und die getrennten Preise $d\,2w_i(0)$. Die Genauigkeit kann vom Horizont abhängen. Für beliebige reelle Näherungen wird nur die Eindeutigkeit unter der Fortsetzungsforderung gezeigt. Der konstruktive Existenzbeweis über alle Wiederholungen gilt für die quadratischen Eingaben.

## 6. Offene Beweispflicht

Die Anfangsbilanz, die Gewichtsskala als Preis und die Verwendung eines kumulierten ganzzahligen Registers legen bereits fest, welche Ablesungen betrachtet werden. Das geschützte Schreiben allein begründet weder die Preiswahl noch das Zusammenlegungsgesetz. Zu zeigen wäre, welche internen Detektorfreiheitsgrade und welche Wechselwirkung bei einem Kontakt eine solche Fortsetzung erzwingen, oder wie ein anderer Mechanismus denselben Stand festlegt. Dabei müsste erklärt werden, ob eine Ausgabe lediglich einen gespeicherten Anteil markiert oder ein tatsächlich belastbares Reservoir verändert. Die Modellrechnung liefert keine Gleichsetzung von Blockindex und experimenteller Zeit und keinen Nachweis eines physikalischen Einzelphotonenklicks.
