# Vom Schreibabstand zur Lage der gespeicherten Moden

Die Prüfmodule `CausalRead.lean` und `CausalTrace.lean` verwenden den Namensraum `LocalStar.Rootless.CausalRead`. `WriteWeights.lean` gehört zu `CNNA.PaperETemporal`. Die drei Dateien untersuchen verschiedene Fragen. Aus der Lage der abgelegten Moden lässt sich der Abstand zweier Schreibvorgänge rekonstruieren. Aus ihren Quadraten lässt sich die zeitliche Aufteilung des regionalen Gewichts bestimmen. Die Identifikation eines solchen Vorgangs mit einem physikalischen Klick bleibt offen.

## 1. Voraussetzungen und Gegenstand

Für die Adresssätze ist $g$ eine beliebige `FFLateralSite`. Der Bezugspunkt $p$ der Energievervollständigung ist frei. Für die operative Fortschreibung wird $g.\mathrm{arity}=0$ benötigt. $f$ ist der native Parameter des geschützten Schritts. Die kalibrierte Familie verwendet zusätzlich $g.\mathrm{arity}\le f$ in der projektinternen Pfadordnung. Diese Bedingung folgt bei binärem $g$ aus der Nichtnegativität von $f$. Die Indexgrößen sind `TreeN`, Höhen und Defekte sind `TreeZ`, Amplituden sind `TreeR QStar`.

Sei $W_n(X)$ die tatsächliche Iteration `ffDRPProtectedRounds p g f X n`. Für $i=A,B$ entsprechen die Booleschen Indizes `false` und `true`. Mit der ankommenden Koordinate $F_i(n)$ und dem nach $t$ Runden ausgelesenen Wert $D_i(t,j)$ im Speicheralter $j$ bezeichnen wir

$$
F_i(n)=\operatorname{ffDRPSourceCoordinate}(p,g,W_n(X),i),\qquad
D_i(t,j)=\operatorname{ffDRPRecordCoordinates}(p,g,W_t(X),i,j).
$$

$F_i(n)$ wird im Übergang $n\to n+1$ geschrieben. $D_i$ ist vorzeichenbehaftet. Die Verwendung des Buchstabens $D$ führt hier keinen binären Detektor ein.

Die entscheidenden Projektquellen sind

- `PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean` mit `ffDRPRegisterMode`, `ffDRPRegisterPacket`, `ffDRPRecordCoordinates` und `ff_drp_exact_regional_update`.
- `PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean` mit `ffDRPBurstAge` und `PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean` mit `ffDRPSourceOnly`.
- `Interfaces/LocalGlobalBridge/Rootless_Global/G249ResponseClockVersusHeight.lean` mit der Höhenformel und der ankerunabhängigen Green-Antwort sowie `PHASE_II/RESEARCH_R237_GENESIS_DYNAMICS/R237_HeightResponse.lean` mit `r237_height_response_square_defect`.
- `knowledge/reports/PAPER_E/register_apparatus/RegisterHistory.lean`, `FullLedger.lean` und `ConcreteRun.lean` aus CL-300. Die Beweise verwenden die Originalmodule.

## 2. Die Adresse folgt aus dem Registermodus

Sei $v_i(m)$ die Funktion `center g i m`. Sie liest den Knoten des tatsächlich verwendeten Pufferwortes aus. `mode_at_center` führt den Modus in der Energievervollständigung durch `r228_block_reanchor` und `r249_ancestor_rebase` auf den am Knoten $v_i(m)$ verankerten Haarblock zurück. Für $m=0$ ist dies die Wurzel des Registers. Die beiden Wurzeln entstehen an den Kindern 2 und 4 von $g.\mathrm{node}$. Jede Erhöhung von $m$ folgt dem Kind 0 des vorigen Knotens.

Ein Registerpaket besteht aus zwei benachbarten Moden. `read_address` zeigt durch Entfaltung der produktiven Ablesung, dass im Alter $j$ die Modenindizes $m(j)=2+2j$ und $m(j)+1$ auftreten. Wir nennen $L_i(j)=v_i(m(j))$ den ersten Anker. Diese Auswahl des ersten Modus dient der einheitlichen Angabe des Paketorts. Die Knotenformeln gelten ebenso für alle Paarungen mit dem zweiten Modus. Die Auswertung des vollständigen Pakets enthält weiterhin beide Moden. Eine punktförmige räumliche Unterstützung folgt aus der Verankerung nicht.

Für zwei Knoten $x,y$ seien $H=h(y)-h(x)$ und $R=\operatorname{omegaComputedDistance}(x,y)$. Die nativen Längen $d,u$ der beiden Arme zum Verzweigungspunkt bestimmen

$$
H=u-d,\quad R=d+u,\quad H^2-R^2=-4du.
$$

Die Green-Dipolform ergibt für **jeden** Bezugspunkt denselben Wert $R$ nach Einbettung in `QStar`. Der Beweis berechnet den tiefsten gemeinsamen Vorfahren und beide Längen über ein Zertifikat des primitiven Baumes. Disjunktheit der beiden Kindkegel und Vergleichbarkeit der Vorfahren schließen einen tieferen gemeinsamen Knoten aus.

| Vergleich | $d$ | $u$ | $H$ | $R$ | $H^2-R^2$ |
|---|---:|---:|---:|---:|---:|
| $v_i(m)\to v_i(m+r)$ | $0$ | $r$ | $r$ | $r$ | $0$ |
| $v_A(m)\to v_B(q)$ | $m+1$ | $q+1$ | $q-m$ | $m+q+2$ | $-4(m+1)(q+1)$ |

`opposite_arms`, `same_arm`, `opposite_clocks` und `same_clocks` enthalten diese Resultate. Quer ist die Ungleichung strikt für alle $m,q$. Längs fällt bei $r=0$ der Knoten mit sich selbst zusammen. Bei $r>0$ ergibt sich eine nichttriviale Nullrelation.

## 3. Ein gemeinsamer Ablesezeitpunkt für zwei Schreibvorgänge

Für beliebiges $X$ liefert `transport` zugleich

$$
D_i(n+k,j+k)=D_i(n,j),\qquad
H(L_i(j),L_i(j+k))=R(L_i(j),L_i(j+k))=2k.
$$

Im zweiten Schritt setzt `lag_read` zwei Schreibvorgänge in **einer** späteren Auslesung zusammen. Für $n,k,j\ge0$ und $t=n+k+1+j$ gilt

$$
D_A(t,j+k)=F_A(n),\qquad D_B(t,j)=F_B(n+k).
$$

An den beiden ersten Paketankern $x=L_A(j+k)$ und $y=L_B(j)$ ergibt sich

$$
h(x)-h(y)=2k,\qquad R(x,y)=6+2k+4j,\qquad
H^2-R^2=-4(3+2j+2k)(3+2j)<0.
$$

Die Reihenfolge im ersten Ausdruck ist A minus B. Das früher beschriebene Paket ist bei gemeinsamer Ablesung tiefer im Speicher. Die Formeln für $R$ und den Defekt schreiben die in Lean verwendeten Ausdrücke mit $m(j)$ aus. `lag_from_height` beweist die Äquivalenz $h(x)-h(y)=2k'\iff k=k'$. `lag_response_growth` beweist den Zuwachs von vier Kanten pro zusätzlicher Runde. Die Höhe enthält somit den Schreibabstand unabhängig vom Nachlauf. Die Antwortlänge enthält auch die seit dem späteren Schreiben verstrichene Speicherdauer.

Das Ergebnis gilt auch für leere Slots. Die physikalische Relevanz der gewählten Adressen ist daher separat an deren Belegung zu prüfen.

## 4. Nichtverschwindende zeitversetzte Paare in der kalibrierten Präparation

Jetzt sei $X=\operatorname{ffDRPSourceOnly}(p,g,f,a,b)$ und $c=\operatorname{ffRecordSelfAmplitude}(g,f)$. Für streng positiven Abstand $\ell$ folgt aus `strict_write_support`

$$
F_A(n)\ne0\ \land\ F_B(n+\ell)\ne0
\quad\Longleftrightarrow\quad
n=2\ \land\ \ell=1\ \land\ c\ne0\ \land\ a\ne0\ \land\ b\ne0.
$$

Lean parametrisiert $\ell$ als Nachfolger von $k$. Der Beweis schließt jeden möglichen Randfall über `PortBridge.all_writes` aus. Bei $\ell=0$ können beide Seiten zu den Schreibindizes 2 und 3 belegt sein. Für $c=0$ oder bei einem dunklen Kanal ist die Bedingung für das zeitversetzte Paar verletzt. Die Erreichbarkeit von $c=0$ durch zulässige Geräteparameter wird dabei nicht behauptet.

`strict_trace_support` ersetzt in derselben Äquivalenz den Wert $\ell=1$ durch die Höhendifferenz 2 der gespeicherten ersten Anker. `calibrated_lag` spezifiziert die Werte für jedes $j\ge0$,

$$
D_A(4+j,j+1)=c^3a,\qquad D_B(4+j,j)=cb.
$$

Die Antwortlänge beträgt $8+4j$. Beispielsweise ergibt $c=-3/4$, $a=1$, $b=-1$ die Werte $-27/64$ und $3/4$ mit Produkt $-81/256$. Dieses signierte Paarprodukt prüft die zeitliche Zuordnung. Es ist keine Ereigniswahrscheinlichkeit.

## 5. Zeitliche Aufteilung des Born-Gewichts

`WriteWeights.lean` verwendet den konkreten binären Standort `PortBridge.apparatus` mit $f=1$. Für die beiden Schreibstellen sei $Q_{i,t}=2F_i(t)^2$. Der Faktor 2 stammt aus dem Energieansatz des zweimodigen Pakets in `PortBridge.finite_ledger`. Die Sätze `write_factor` und `write_ledger` zeigen für beliebiges $a,b$

$$
Q_{i,2}=c^4Q_{i,3},\qquad E_i=Q_{i,2}+Q_{i,3}.
$$

Damit ist die Aufteilung eines positiven Registergewichts eindeutig. Für ein dunkles Register bleiben beide Gleichungen mit Nullwerten gültig. Aus `PortBridge.site_c` und `splitQ_exact` folgen $4c=-3$ sowie die beiden Gleichungen

$$
(3^4+4^4)q_2=3^4,\qquad (3^4+4^4)q_3=4^4.
$$

`earlyQ` ist $81/337$, `lateQ` ist $256/337$, beide in `QStar`. `splitQ_pos` und `splitQ` liefern strikte Positivität und Summe eins. `write_split` verwendet die multiplikativen Gleichungen $Q_{i,t}=q_t E_i$. Eine Division durch einzelne möglicherweise verschwindende Kanalgewichte entfällt.

Die zusätzliche Familie von Präparationen wird durch die vorhandene native Bahn aus `PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean` parametrisiert. Für $z_k=(x_k,y_k)=\operatorname{phasePoint}(\operatorname{phaseOrbit}(k))$ wählen wir $a_k=x_k+y_k$, $b_k=x_k-y_k$. Mit `RegisterTransfer.calibrated_phase_weight` aus `BornBridge.lean` ergibt `weighted_writes` für die positive anfängliche quadratische Norm $E(X_k)$

$$
Q_{A,t}=E(X_k)\,q_t\,\operatorname{eval}(\operatorname{weight}(k)),\qquad
Q_{B,t}=E(X_k)\,q_t\,\operatorname{eval}(\operatorname{counterWeight}(k)),\qquad t\in\{2,3\}.
$$

Die Unterteilung folgt aus der tatsächlichen Pulsform und Registerablesung. Ob ein Zähler diese normierten Gewichte in zwei Teilschritten erhält, ist eine zusätzliche Kopplungsentscheidung. Eine einzelne CL-300-Präparation hat nach Index 3 keine weiteren aktiven Schreibkontakte. Der Bahnindex $k$ in diesem Abschnitt parametrisiert eine Folge von Präparationen. Seine Identifikation mit dem Speicheralter $j$, einer physikalischen Zeit oder einem fortlaufend aus demselben Eingang gewonnenen Zählertakt wäre unbegründet.

## 6. Aussagegrenzen und Prüfung

Der R237-Defekt ist eine Größe auf Paaren von Baumknoten. Er erlaubt im gesamten Knotenbereich nur Null oder negatives Vorzeichen. Der positive Zeittyp eines separat datierten Speicherverlaufs verwendet eine andere Abbildung, siehe `RegisterDuration.lean`. Beide Rechnungen können auf denselben Registerzuständen unterschiedliche Fragen beantworten. Ein Schluss auf raumartig getrennte Laborereignisse würde zusätzlich erfordern, die lokalen Klicks, ihre Weltlinien und eine physikalisch kalibrierte Zuordnung der Ereignisse zu Messorten und Zeiten auszuweisen. Das spätere Wandern der Speicheradressen kann eine solche Zuordnung allein nicht liefern.

Die drei Module wurden mit Lean 4.35.0 und Warnungen als Fehler übersetzt. Der separate Aufruf von `leanchecker --verbose CausalRead CausalTrace WriteWeights` hat alle drei Module mit Rückgabewert 0 wiederholt. Die 26 öffentlichen Sätze wurden einzeln mit `#print axioms` geprüft. Es traten höchstens `propext` und `Quot.sound` auf. Die für die Registergeschichte verwendeten kompilierten Module `PortBridge` und `RegisterHistory` stimmten byteweise mit der erneuten Übersetzung aus den CL-300-Quellen überein. Die zusätzliche produktive Abhängigkeit `RESEARCH_R237_GENESIS_DYNAMICS.R237_HeightResponse` ist vor `CausalRead` zu bauen. `CausalTrace` importiert `CausalRead` und `RegisterHistory`. `WriteWeights` importiert `ConcreteRun` und `BornBridge`.
