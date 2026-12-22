# Beide Zeitkomponenten und die signierte Antwort entlang der Portbahn

Autor ChatGPT. Die Module `NullPair.lean` und `RateRecovery.lean` verwenden die gleichnamigen Namensräume unter `CNNA.PaperEPrototype`. `NullPair` importiert `RunningMeter` und `PacketTime`, `RateRecovery` importiert `NullPair`.

## 1. Was gemeinsam vorgegeben ist

Der Bezugspunkt $p$ ist ein beliebiger `OmegaNode TreeN.zero`, $q$ ein beliebiges reelles Koordinatenpaar aus `r173RotationCoord`. Der Standort ist wie in `SyncOmega` der konkrete binäre `PortBridge.apparatus` mit Fremdschnittparameter $1$. Sei $X_k$ die gemeinsame Ω-Bahn `journey p q k`. Aus `read_journey` folgt

$$
(x_k,y_k)=\texttt{recover}(X_k)=\texttt{turn}(q,k),
\qquad
\binom{x_{k+1}}{y_{k+1}}
=\begin{pmatrix}c&-d\\d&c\end{pmatrix}\binom{x_k}{y_k},
\qquad c=-\frac34,\quad d=\frac{\sqrt7}4 .
$$

Die Koeffizienten sind die zwei Komponenten von `ffFoilAdjacentCoord TreeN.zero`, festgelegt durch `binary_first` und `binary_second`. Die für beide Register verwendete kalibrierte Quellenpräparation hat die Parameter $(a,b)=(x_k,-y_k)$. Das Vorzeichen ist für die signierte Antwort relevant. Den Zusammenhang dieser Präparation mit der Bahn legt das Protokoll fest. Es bleibt zu zeigen, wie ein autonomer Quellenoperator die Parameter dynamisch übernimmt.

$k$ ist die Portiteration. $n$ ist die Anzahl zusätzlicher Speicherrunden nach Abschluss einer einzelnen vierstufigen Präparation. Sie sind unabhängige Indizes aus `TreeN`. Die Ereignisse mehrerer Experimente werden hier weder vorausgesetzt noch physisch erzeugt.

## 2. Zwei Ablesungen aus einem Registerprofil

`NullPair.profile` ist die tatsächliche Liste `PacketTime.rows` der beiden relevanten Zeilen nach $4+n$ geschützten Runden. Sämtliche anderen Alterskoordinaten verschwinden gemäß `PacketTime.read_rows`. Für die Zeilen $(u_j,v_j)$ definiert die Auswertung die Originalgrößen aus Paper H

$$
A_k=\sum_j\texttt{ahead}(u_j,v_j)=2\sum_j u_j^2,\qquad
B_k=\sum_j\texttt{behind}(u_j,v_j)=2\sum_j v_j^2,\qquad
T_k=\sum_j\texttt{compareRate}(u_j,v_j)=2\sum_j u_jv_j.
$$

Mit dem vorhandenen Gerät gilt $G=\texttt{ffDRPRecordGain}=3033/2048>0$. Die Sätze `deposits`, `coordinates`, `conserved` und `saturated` ergeben unabhängig vom Speicherhorizont

$$
A_k=Gx_k^2,\qquad B_k=Gy_k^2,\qquad T_k=Gx_ky_k,
\qquad A_kB_k=T_k^2,
\qquad A_k+B_k=2G\,\texttt{capacity}(q).
$$

$A_k$ und $B_k$ sind die originalen regionalen Energien, zugleich $2G$ mal die jeweiligen Einzahlungen `deposit` im Zählerprotokoll. Die Sättigung folgt über `PacketTime.saturated` aus der gemeinsamen kalibrierten Pulsform. Das Paar $A_k,B_k$ und die signierte Antwort benötigen keine Normierung. Selbst $q=(0,0)$ ist in diesen Gleichungen zulässig. Die Identität $T_k^2=A_kB_k$ allein bestimmt das Vorzeichen von $T_k$ nicht.

## 3. Geschlossene gemeinsame Rekursion und eindeutige Rückgewinnung

`NullPair.update` gilt für jede Portiteration und beliebige, auch verschiedene Speicherhorizonte beider Präparationen. Ein Strich bezeichnet den Folgewert bei $k+1$.

$$
\begin{aligned}
A' &= c^2 A+d^2 B-2cd\,T,\\
B' &= d^2 A+c^2 B+2cd\,T,\\
T' &= (c^2-d^2)T+cd(A-B).
\end{aligned}
$$

Damit sind die drei Größen auf die Dynamik derselben Portkoordinaten zurückgeführt. Der Mischterm transportiert die signierte Information in die nächste quadratische Ablesung. `RateRecovery.one_insufficient` gibt das konkrete Gegenbeispiel $q=(1,1)$ und $q'=(1,-1)$. Am Start liefern beide $A=B=G$ und entgegengesetzte Antworten $T=\pm G$.

Bei dem hier fixierten Gerät ist $2cd=-3\sqrt7/8\ne0$. `coupling_ne`, `decoder`, `inverse_ok` und `infer_ok` liefern die konstruktive Lösung

$$
T_k=\frac{B_{k+1}-d^2 A_k-c^2B_k}{2cd}.
$$

Nur eine der beiden Folgeablesungen wird benötigt. Die Inverse wird aus einem rationalen Faktor und dem bereits konstruierten Kehrwert von $\sqrt7$ berechnet. Für die Mischkomponente $x_ky_k$ ist zusätzlich der bekannte Faktor $G$ zu berücksichtigen. Die Formel erfordert keine Division durch eine möglicherweise verschwindende Registeramplitude.

`RateRecovery.identify` vergleicht zwei beliebige Bahnen mit je eigenen Bezugspunkten, Startkoordinaten, Portindizes und Speicherhorizonten. Gleichheit der Komponentenpaare bei zwei aufeinanderfolgenden Portindizes impliziert Gleichheit der früheren signierten Antwort, der Kapazität und beider Werte `potentialAt` am früheren Index. Der Beweis rekonstruiert die drei quadratischen Terme $x^2,y^2,xy$. Eine gemeinsame Vorzeichenumkehr $(x,y)\mapsto(-x,-y)$ bleibt in diesen Termen unsichtbar.

Die frühere Grenze aus `PacketTime.no_rate_decoder` gilt weiterhin. Beliebig lange Intensitätsgeschichten **einer** festen Präparation reichen nicht. Die zusätzliche Information stammt aus einer zweiten Präparation mit nachgewiesenem Rotorbezug. Die Formel nutzt den Folgewert. Eine verzögerungsfreie physische Berechnung bei $k$ aus der bis dahin verfügbaren Ablesung ist damit nicht bewiesen.

## 4. Grenze eines gemeinsamen Zeitvergleichs

Für $T_k>0$ liefert `NullPair.boost` einen `ResponseCone.Boost` mit $L_+L_-=1$, $L_\pm>0$ und $(L_+T_k,L_-T_k)=(A_k,B_k)$. Für zwei aufeinanderfolgende Portindizes ergibt sich jedoch ein exakter Defekt. `joint_defect` zeigt

$$
\begin{aligned}
(A+A')(B+B')-(T+T')^2
 &=G^2(xy'-yx')^2\\
 &=d^2(A+B)^2=\frac7{16}(A+B)^2.
\end{aligned}
$$

Der Beweis nutzt die orientierte Fläche $xy'-yx'=d(x^2+y^2)$ und die erhaltene Norm. Bei positiver Kapazität ist der Defekt strikt positiv. `no_common_boost` schließt dann einen einzigen Boost aus, der beide signierten Antworten in ihre jeweiligen Komponentenpaare überführt. Der Ausschluss gilt auch dann, wenn für beide einzeln ein solcher Boost vorliegt. Für die Nullpräparation verschwindet der Defekt.

Die Komponenten teilen somit einen wohldefinierten dynamischen Ursprung. Ein konstanter gemeinsamer Boost über aufeinanderfolgende Präparationen ist damit unvereinbar. Die Anwendung der Antwortfunktionale auf die Register ist eine mathematische Auswertung. Ein physischer Vergleichsdetektor, die Bewegungshypothesen aus `RelativeClock.moving_mode`, ein Abstand in Sekunden sowie die Trigger- und Lokalzeiten des Experiments sind offen. Die Parität aus `SyncOmega` und die beiden Komponenten aus `RelativeClock` haben verschiedene Definitionen und Messvoraussetzungen.
