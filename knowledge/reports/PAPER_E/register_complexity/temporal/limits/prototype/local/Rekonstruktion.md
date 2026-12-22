# Welche Information trägt ein einzelnes Register?

## Messwerte und Voraussetzungen

**SingleArm.lean** knüpft an den binären Apparat von `Calibration` an. Ein unbekannter reeller Portzustand $q=(x,y)$ durchläuft gemäß `free` aus **Trajectory.lean** die Rotation mit $c=-3/4$ und $d=\sqrt7/4$. Die Portkoordinaten entwickeln sich nach

$$
q_{k+1}=(c x_k-d y_k,d x_k+c y_k),\qquad q_0=q.
$$

Für die Eingabe $(x_k,-y_k)$ liefert die regionale Registerenergie `ffDRPRecordE` nach Multiplikation mit dem festen Normierungsfaktor $1/(2G)$ die Gewichte $w_A(k)=x_k^2/2$ oder $w_B(k)=y_k^2/2$. Dabei bezeichnet $G$ die Registerverstärkung `ffDRPRecordGain` des festen Apparats. `row_eq` und `row_pair` binden diese Größen auch an die entsprechenden Komponenten von `NullPair.pair`. Die Speicherdauer jedes einzelnen Wertes darf beliebig variieren. Die Reihenfolge der Präparationen, die Rotationsparameter und die Verstärkung sind bekannt. Zeitindizes zählen Modellblöcke. Der Nachweis setzt die einzelnen Registerversuche entlang derselben Bahn zusammen. Er konstruiert keinen autonomen Wiederanlauf der Quelle.

## Drei aufeinanderfolgende Werte genügen und sind im Allgemeinen nötig

Mit $T=(x^2+y^2)/2$, $w_j=w_i(k+j)$ und $F_j=\mathrm{potentialAt}(i,q_{k+j})$ gelten für jeden Arm und jeden Startindex die Identitäten

$$
\begin{aligned}
7T   &=8w_0-2w_1+8w_2,\\
7F_0 &=w_0-5w_1+4w_2,\\
7F_1 &=4(w_0-w_1).
\end{aligned}
$$

Die Beweise `scale`, `start_value` und `next_value` verwenden die konkrete Rotation und die Potentialdifferenz. `calibrated`, `first_eq` und `following_eq` liefern die inversen Formeln direkt auf den Registerwerten. `separate` zeigt Gleichheit der beiden lokalen Rekonstruktionen von $T$ sogar bei verschiedenen Fensteranfängen.

**MinimalArm.lean** widerlegt einen universellen Decoder aus den beiden ersten Gewichten bei unbekannter positiver Skala. Wähle im ersten Arm $q=(d,t)$, im zweiten für den jeweiligen Gegenbeweis $q=(-t,d)$, jeweils mit $t=0$ oder $t=2c$. Die ausgewählte Koordinate startet bei $d$ und nimmt danach $cd$ bzw. $-cd$ an. Beide Präparationen liefern also dieselben ersten beiden Gewichte bei strikt verschiedenen positiven Skalen $(d^2+t^2)/2$. `two_insufficient` schließt jede Funktion dieser beiden Messwerte aus. Bei bekannter Norm, eingeschränkten Präparationen oder zusätzlicher Vorzeicheninformation ist das Argument nicht anwendbar.

## Vorhersage und Ablesung

**ArmSignal.lean** rekonstruiert den Zustand $(T,F_{\mathrm{Anfang}},F_k,w_k,m_k)$ mit dem bereits vorhandenen Ω-Marker $m_k$. Die ersten beiden Komponenten bleiben fest, die übrigen folgen gemäß `induced` exakt der Rekursion

$$
F_{k+1}=F_k+w_k-T/2,\qquad
w_{k+1}=w_k-7F_{k+1}/4,\qquad m_{k+1}=-m_k.
$$

`predict` rekonstruiert damit die ganze Bahn aus den ersten drei Messwerten samt Anfangsmarker. Aussagen über die ersten drei Blöcke sind rückblickend. Ab Block $k=3$ reichen nach der Kalibrierung bereits die beiden unmittelbar vorherigen Gewichte und der gegenwärtige Marker für `local_decision`. Ein Messwert aus der Zukunft ist hierfür entbehrlich.

Der abgelesene Versatz ist $(1-m_k)T/4+F_k-F_{\mathrm{Anfang}}$. Die bereits definierten Vergleiche mit dem Restintervall $[0,T)$ sowie dem Frühanteil ergeben `block_iff`, `early_iff` und `detected_iff`. Sie reproduzieren das bisherige Ereignisprädikat. Die Wahl der Vergleichsregel und die physische Erzeugung eines Signals bleiben eigenständige Fragen. `finite_protocol` überträgt für jedes feste endliche Beobachtungsfenster die Übereinstimmung mit dem Zählprotokoll auf alle hinreichend späten Präparationen unter `LongWindow`. Die Vorlaufgrenze darf vom Horizont abhängen.

## Gerichtete Rückkehr für die Kalibrierungsfrage

**TinyBounds.lean**, **BoxStep.lean** und **ReturnStep.lean** arbeiten auf der tatsächlichen Einheitsbahn $z(k)$. Für beliebiges $r>0$, $N$ und $\varepsilon>0$ liefert `together`

$$
\neg\neg\exists\,p,m\in\mathbb N\quad
p>N\ \land\ 0\le pr-m\le\varepsilon
\land\ |z_1(p)-1|\le\varepsilon
\land\ |z_2(p)|\le\varepsilon .
$$

Man dünnt die unbeschränkte Relation $|kr-j|\le1$ nacheinander nach dem Rest und den beiden Phasenkoordinaten aus. Weit auseinanderliegende Indizes in derselben kleinen Zelle liefern durch Differenzbildung und die Rotationsgruppenregel eine gemeinsame Rückkehr. Bei negativem Rest liefert eine noch engere, spätere Rückkehr nach erneuter Differenzbildung die verlangte Richtung. Die doppelte Negation genügt für Widerspruchsbeweise. Sie liefert keinen ausführbaren Suchalgorithmus oder expliziten Zeithorizont.

**ActualReturns.lean** instanziiert mit $r=a/2$ für jedes $a>0$. Für die ideale Präparation $(1,-1)$ überführen `Stereo.shift_bound`, `Stereo.minus_two`, `SeedBounds.first` und `Stereo.escape` die Rückkehr in sämtliche Bedingungen von `Step` in **ReturnLaw.lean**, einschließlich des Ausschlusses einer dauerhaft nichtpositiven Potentialdifferenz auf der jeweiligen Teilfolge. `actual_returns` benötigt weder eine Verteilungsannahme noch eine vorausgesetzte Zählerfolge.

Im Einzelnen bezeichne $D(k)=F_A(q_k)-F_A(q_0)$ und $e>0$ die Zieltoleranz. Der Beweis wählt die interne Genauigkeit so, dass ihre Verdopplung sowohl unter $e$ als auch unter $1/128$ liegt. Für denselben Rückkehrschritt gelten

$$
\begin{aligned}
0&\le pa/2-m\le e,\\
D(k+p)&\le D(k)+e\quad\text{für alle }k,\\
D(1+p)&\ge -e,\\
p=k+2&\Longrightarrow D(k)\le D(3)+e,\\
&\forall k\quad\neg\forall j\quad D(1+k+jp)\le0 .
\end{aligned}
$$

Die letzte Zeile ist eine Negativaussage. Eine Gleichverteilung der Kontaktzeiten ist damit nicht nachgewiesen. Die Rolle der Rückkehr liegt darin, einen behaupteten dauerhaften Summenzuwachs der beiden Zähler an beliebig späten Blöcken prüfen zu können. Welche der möglichen Ausgaben ein tatsächlicher Detektor realisiert, wird durch diese Prüfung allein nicht entschieden.

## Koinzidenzfreiheit ohne vollständige Registrierung

**Thinning.lean** untersucht die ideale Präparation mit $T=1$ und die vorausgesetzte maximale ganzzahlige Ablesung. Für jeden positiven ganzzahligen Faktor $D=d+1$ realisiert `divDown d` den Quotienten mit Abrundung. Bezeichnet $N_i(k)$ den bisherigen Stand zur Einheitsschwelle, so folgt aus den Quotientenschranken

$$
M_i(k)=\left\lfloor\frac{N_i(k)}{D}\right\rfloor,
\qquad D M_i(k)\le W_i(k)< D(M_i(k)+1).
$$

Damit erfüllt $M_i$ exakt die Zählvorschrift zur Schwelle $D$ auf demselben kumulierten Zufluss $W_i$. Ein unveränderter Ausgangsstand lässt auch den Quotienten unverändert. `no_double` schließt so für beliebige positive ganzzahlige Faktoren jede gleichzeitige Zunahme beider Zähler aus.

Sind beide Faktoren mindestens zwei, bleibt nach einer Quotientenzunahme der nächste Einheitszuwachs desselben Arms ohne Ausgabe. In drei aufeinanderfolgenden Blöcken mit Ausgaben müsste mindestens ein Arm zweimal angesprochen haben. Wegen der einzigen ursprünglichen Zunahme je aktivem Block fehlt der nötige zusätzliche Zwischenschritt. `gap_in_three` beweist daher in jedem Dreierfenster einen gemeinsamen Leerblock, insbesondere für die Schwellen zwei und drei aus `two_three`. Das Gegenbeispiel trennt Koinzidenzfreiheit von vollständiger Registrierung. Es betrifft Blockzählungen und keine zeitverschobenen Koinzidenzen.
