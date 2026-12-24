# Energiefreisetzung, Rotation und zwei Zeitablesungen

[Review 16, offene Punkte 1 bis 4](https://github.com/antaris82/CNNA-Research/blob/ddfb9de1801d4f095ef21cb7529acf0bd4a009a7/knowledge/reports/PAPER_E/measurement_prototype/OBLIGATIONS.md) unterscheidet lokale Erreichbarkeit und Uhren, ein unabhängig geladenes Arbeitsreservoir, ein robustes Einzelereignis und die kubische Antwort. Für den zweiten Punkt betrachten wir drei Teilfragen. Welche Energie bleibt bei stillem Eingang gespeichert? Wie verändert das Signal die Abgabe? Wie bleibt ein geschriebener Eintrag erhalten und wie wird die Ladung erneuert? Die hier geprüften Teilergebnisse betreffen die Ω-Energie und bestimmte regionale Ausgaben. Die Zuordnung zu physikalischer Arbeit und zu einem Einzelereignis bleibt offen. H17 und H19 dienen auf dem genannten Prüfzweig als Vergleich. Der Beweis importiert sie nicht.

## Was bereits im Katalog steht

Der neu aufgebaute Katalog auf `692daf13` führt CL-134, CL-178 und CL-277 als offen. Sie betreffen die Vorräte im geschützten Speicher, das Verbinden zweier Schritte und eine gemeinsame Reserve mit Fortschritt und Persistenz. CL-193 und CL-204 sind ebenfalls offen, obwohl einschlägige Spezialfälle bereits in den integrierten Dateien zu CL-205 und CR-chatgpt-66c3a130 stehen. Beide letztgenannten Einträge sind geschlossen. Für den Kontakt ist CL-295 angenommen. Die Zuordnung von Spektralgrößen zu Arbeit in CL-298 ist teilweise bearbeitet. CL-303, CL-305 und CL-307 betreffen Zeitvergleich, verborgene Anteile und Synchronisation. Diese drei Einträge waren auf der Ausgangsbasis offen. Die offenen Fragen zur globalen positiven Energie und zur physikalischen Detektorzeit stehen auch in CL-267, CR-chatgpt-6dd24a86 und CR-chatgpt-490a6189.

Stand der Gegenprüfung auf `7a77065f` vom 24.12.2026. CL-300 bis CL-304 sind als Kandidaten angenommen. CL-305 ist für Dot in Bearbeitung. CL-306 bis CL-315 sind offen. Die ursprüngliche Recherche bezog sich auf `692daf13`. Der Kurzname `CR-chatgpt-66c3a130` bezeichnet `CR-chatgpt-66c3a1308a784c0abb33c78e6b539e7c`. Das Ereignis `e805e1423e8f4646b960d064a4ee614e` schließt diesen Eintrag.

Die Abstände der Ablesungen in CL-303 lassen sich relativ ausdrücken. Für die dort vorausgesetzten vier Phasen $k,k+1,k+3,k+4$ und $0<W_1=t_3-t_2<W_2=t_4-t_1$ hängt die um Offset und lineare Drift bereinigte Gleichung nach Division durch $W_2$ nur noch von $W_1/W_2$ ab. Die Phasenlage und das Verhältnis der Zeitintervalle sind Eingaben. Daraus erhält man keine absolute Taktfrequenz und noch keine Identifikation der beiden Uhren mit der Zeit eines Materialdetektors. CL-304 verwendet stattdessen Fehlerschranken für Zähler auf einem festen endlichen Messzug. Der zulässige Fehler hängt vom Abstand zu den jeweiligen Schwellen ab.

## Welche Entwicklung getestet wird

Die Bezeichner in dieser Studie liegen in `LocalStar.Rootless.ClockCharge` und `LocalStar.Rootless.ClockGeometry`. Die Pfade der Bestandsmodule beginnen im Projektverzeichnis.

* `PHASE_III/Phase3_0172/GenesisLateralNamed.lean` liefert die orthogonalen Auslaufmoden $X_j$, den starken Grenzoperator $V=\text{ffLateralLimit}\ p\ g\ \text{true}$ und seine Inverse. Die Richtung ist für diesen Test gewählt. Für $j\ge 0$ gilt $V X_{j+1}=X_j$. Am Rand geht $X_0$ in die Einlaufmode $Y_0$ über.
* `PHASE_III/Phase3_0173/GenesisLateralCaptureLaws.lean` liefert `ff_lateral_limit_pair` und `ff_lateral_limit_capture_energy`. Der Operator $P$ ist die tatsächliche Reminimierung auf `ffComplexCut g`. Die Sektorenergie $C(x)=E(Px)$ kann sinken, während die volle Ω-Energie $E(x)$ erhalten bleibt.
* $q_j(x)=\langle X_j,x\rangle^2$ und $R_n(x)=\sum_{j<n}q_j(x)$ sind dimensionslos. `exact_release` und `no_exterior_switch` ergeben für beliebige vollständige Zustände
  $$
  C(x)=C(V^n x)+R_n(x),\qquad
  Pu=0\ \Longrightarrow\ R_n(x+u)=R_n(x).
  $$
  Eine Ladung $x=X_j$ bleibt bis einschließlich Schritt $j$ vollständig im Sektor und verlässt ihn beim nächsten Schritt. Das geschieht auch bei $u=0$. Der Zustand bewegt sich bereits während der Wartezeit. Allein diese Verzögerung belegt keine Metastabilität.

## Wie der unendliche Rest eingeht

`deep_modes` bindet alle späteren Rückflüsse an die Projektion $P_m$ auf `ffTailArm`. Die Identität gilt bei jedem endlichen Horizont $d$ und enthält den Rücklauf des gesamten projizierten Außenvektors.

$$
R_{m+d}(x)-R_m(x)=R_d(V^mP_mx)\le E(P_mx).
$$

Für festes $x$ und jede Präzision $k$ gibt es laut `uniform_tail` ein gemeinsames $b$ für **alle** zulässigen Sites $g$, alle $m\ge b$ und alle $d$. Dann beträgt der Zuwachs höchstens $2^{-k}$. Der Nachweis nutzt `GenesisLateralWindow.ff_window_front_contains` und `GenesisLateralTailModulus.ff_tail_uniform_sector` in Phase 3.0172. Das ist eine Aussage pro Arm, keine Abschätzung einer unendlichen Summe über verschiedene Arme. Die Familie $x=X_m$ widerlegt die Vertauschung der Quantoren. Jeder Zustand hat Energie eins und gibt diese nach beliebig langer Verzögerung ab. Die präparierte Mode wandert mit der Reduktion.

Auf dem binären Arm ist die Wiederholung eines festen isometrischen R181-Ausdrucks anders eingeschränkt. `fixed_orbit` und `actual_window` zeigen mit `CL205GGlobalClock.clockCell_commutes`, dass ab der Ausdrucksgrenze `clockBound` jede Besetzung und jede endliche gewichtete Fenstersumme bei allen Iterationen fest bleibt. Das gilt auch für das konkrete Paar fester Ω-Reflexionen aus G564–565. Der starke Grenzshift $V$ ändert solche Besetzungen in beliebiger Tiefe. Die allgemeinere Nichtdarstellbarkeit durch einen einzigen endlichen Ausdruck steht bereits in `PHASE_III/Phase3_0212/CR19b74LateralNonfinite.lean`, Satz `cl104_lateral_not_cut_expr`.

## Natürliche Einheiten und der Wert einer späten Abgabe

Ein Tick ist eine Anwendung von $V$. Die Einheit der Zahlobservable ist der Stufenabstand des normierten O6-Generators. `PHASE_III/Phase3_0244/CL205GGenerator.lean` liefert `clock_unique`, `clock_square` und `clock_nonneg` auf dem endlichen Armkern. Die Eindeutigkeit setzt den Grundwert null und den Einheitskommutator mit der Verschiebung voraus. Für $Q_k(x)=\sum_{j<k}j q_j(x)$ liefert `level_return`

$$
Q_k(Vx)+R_k(Vx)=Q_k(x)+kq_k(x).
$$

Der Randterm stammt aus der ersten ausgelassenen Mode. `delay_cost` und `delayed_cost_exact` ergeben

$$
m\bigl(R_{m+d}(x)-R_m(x)\bigr)\le Q_{m+d}(x)-Q_m(x),\qquad Q_{m+1}(X_m)=m.
$$

Die verzögerte Einheit kostet also mindestens $m$ in dieser Zahlobservable. Eine endliche Ω-Norm liefert noch keine gleichmäßige Schranke für $Q_k$. Der positive O6-Generator auf dem Arm legt keine global nach unten beschränkte äquidistante Leiter für beide Richtungen fest. Das zeigt bereits `PHASE_III/Phase3_0204/FoilO6BilateralEnergyObstruction.lean`, Satz `ff_o6_uniform_transport_unbounded_below`. Eine Sekunde, eine Joule-Skala oder eine materialabhängige Frequenz ist damit nicht festgelegt.

## Vom Lorentz-Generator zum lokalen Oszillator

Für jede zulässige Position $g$ und jeden Schnitt $k\ge2$ gilt auf der ganzen Vervollständigung nach `turn_from_cut`

$$
K=[N_k,B],\qquad Kx=\langle X_0,x\rangle X_1-\langle X_1,x\rangle X_0 .
$$

$N_k$ bezeichnet den O6-Zahloperator des Schnitts. $B$ ist die in `Phase3_0244/CL205HArmBoost.h_arm_boost_action` realisierte vorzeichenbehaftete Lie-Wirkung des 12-Bivektors. Für den binären Spezialfall identifiziert `turn_binary` denselben Operator mit der globalen Ableitung aus `CL205ArmRotation.arm_turn_eq`. Die Verallgemeinerung über alle Positionen gilt hier für die Schnitte. Ein einzelner gewählter Arm beschreibt keinen Abschluss aller Richtungen von Ω.

Auf der aktiven Ebene ist $K^2=-1$, auf ihrem orthogonalen Komplement verschwindet $K$. Diese komplexe Struktur der reellen Ebene liefert den Oszillator mit Einheitsfrequenz in der gewählten Normierung. `Phase3_0246/CR66c3a130GeometryBridge.plane_stiffness` und `CR66c3a130DynamicsCore.energy_graph` liefern die Steifigkeit und den Hamiltonwert auf dem Graphen $v=Kx$. Mit `graph_two_ticks`, `graph_as_debit` und `second_tick` folgt

$$
H_K(x,Kx)=E(Kx)=q_0(x)+q_1(x)=R_2(x)=C(x)-C(V^2x),\qquad Q_2(x)=q_1(x).
$$

Die lokale Hamiltonfunktion misst exakt die nächsten beiden Abgaben. Ihre Addition zum Vorrat würde dieselben Anteile erneut zählen. Für $k\ge2$ beweist `invariant_iff`, dass $aQ_k+bH_K+cC$ unter $V$ für alle Zustände genau dann erhalten bleibt, wenn $a=b=c=0$. Dafür genügen die Übergänge $X_1\to X_0$, $X_2\to X_1$ und $X_0\to Y_0$. Die volle Ω-Energie und andere mögliche Invarianten liegen außerhalb dieser Aussage.

### Welche Symmetrien tragen die Rechnung?

* Die quaternionische Wirkung auf dem Viererrahmen steht in `Interfaces/LocalGlobalBridge/Rootless_Global/G647HaarQuaternionLieBridge.r175QuaternionAction_global`. Die Multiplikation der gelifteten Einheiten steht in `PHASE_III/Phase3_0126/SpinHamilton.p3eb_hamilton_lift_mul`. `rotation_breaks_level_symmetry` benutzt `CR66c3a130HSpinClock.spin_zero_lock`. Die Eigenwerte 0 und 1 in demselben Rahmen verhindern sowohl die Kommutation mit der gesamten betrachteten linken Spinwirkung als auch die mit dem 12-Boost. Die Spinwirkung hier ist die konkret geliftete endliche Gruppe.
* `Phase3_0244/CL205HLorentzClock.h_lie_energy_skew_iff` trennt die Lie-Wirkungen aus dem Clifford-Modell nach der positiven Metrik. Der Boost selbst erzeugt keine positive isometrische Drehung. Erst der Kommutator oben ist schiefadjungiert. Der Mittelpunktschritt $X_0\to X_1$ lässt $H_K$ und $E$ gleich, wechselt das signierte Quadrat von $+1$ auf $-1$ und hebt $Q_k$ von null auf eins (`arm_exchange`). `CR66c3a130ArmCausality.no_strict_timestamp` schließt eine streng wachsende Zustandsuhr entlang des dortigen Zyklus aus.
* `zorn_on_arm` identifiziert die Norm der Quaternioneneinbettung mit der positiven Ω-Energie des geschriebenen Rahmens. Für die Verdopplung im spaltoktonionischen Zorn-Modell gilt $N(q,r)=E(wq)-E(wr)$ nach `Phase3_0137/ZornQuaternion.p3ep_double_norm`. Bei $q=r=1$ ergibt das null bei Einzelenergie eins (`split_cancellation`). Diese Norm liefert keine positive gemeinsame Reservoirbilanz.

### Zwei Zeitablesungen

Auf den tatsächlichen Armamplituden $x_j=\langle X_j,x\rangle$ wählt `clock_interval` die beiden Nullkoordinaten $A=2q_0$, $D=2q_1$ gemäß der Ablesung aus `knowledge/reports/PAPER_H/relational_motion/src/RelativeClock.lean`. Das Intervall zwischen Ursprung und Ablesung bleibt unter jedem gegebenen `ResponseCone.Boost` gleich $AD=(2x_0x_1)^2$. Das Vorzeichen der Vergleichsrate bleibt dabei unbestimmt. Das signierte Portverfahren aus `ModeClock.rate_from_ports` und die Grenze `knowledge/reports/PAPER_E/register_complexity/temporal/PacketTime.no_rate_decoder` betreffen eigene Messanordnungen. Die Übertragung der Modeninterpretation aus `RelativeClock.moving_mode` verlangt zusätzlich die normierte Eigenmode. Die beiden Ablesungen ersetzen weder den Schrittindex noch eine eigenständig abgeleitete lokale Detektoruhr. Hier bleiben die Fragen aus CL-290, CL-292 und CL-303 relevant.

## Anschluss an den beidseitigen Rücklauf aus CL-160

`ClockInlet.lean` verwendet dieselben Einlaufmoden $W_j$ wie `PHASE_III/Phase3_0250/CL160NativeClosedReturn.lean` durch Vertauschung der Armbezeichner am zweiten Anschluss. Die Gleichheit betrifft die Ablesungen. Der gesamte Rundenoperator $U$ enthält weitere Kontakte. Mit $I$ für den aktuellen Slot, $D_n$ für den kumulierten Zufluss, $A_n$ für den aktiven Bestand und $J_n$ für die kumulierte Emission gelten nach `TailLedger.slot_read`, `ClockInlet.supply`, `two_payments`, `exact_chamber` und `installed_balance`

$$
q_j(x)=I(U^{j+1}x)^2,\quad D_{n+1}=I(x)^2+R_n,\quad
A_{n+1}+J_{n+1}=A_0+D_{n+1},\quad
A_3+J_3=A_0+I(x)^2+H_K(x,Kx).
$$

Alle Formeln gelten für beliebige vollständige Eingangszustände. `live_tail` und `delayed_cost` übertragen die uniforme Restkontrolle und die Verzögerungskosten auf diesen realen Zufluss. Bleibt die frische Ausgabe in jeder Folgerunde exakt null, verschwinden alle diese $Q_k$, $R_n$ und $H_K$ nach `dark_spectrum` und `FullReturn.dark_stock_later`. Außerhalb dieser Ablesungen kann weiterhin Energie liegen.

Ein auf die beiden Einlaufmoden angewandter Mittelpunktskontakt verändert den kumulierten Zufluss ab Runde drei überhaupt nicht. Für $W_0\to W_1$ wechselt $D_2$ von eins auf null (`rotation_supply`, `timing_at_inlet`). Das demonstriert eine Änderung des Termins. Die Emission kann wegen der anschließenden Dynamik gesondert vom Termin abhängen. Die Wahl dieses vorangestellten Kontakts ist noch kein aus dem Signal erzeugter Schalter.

## Was schwache Anregung im Zahlmoment kostet

Für den Zug aus `WeakTrain.lean`, `SmallTurns.lean` und `LongTrigger.lean` seien $N=2^k$, $\delta=1/N$ und $d$ der Versatz. Für $j<N$ ist die Amplitude $f_j=\delta/(1+j(j+1)\delta^2)$ zwischen $\delta/2$ und $\delta$. Für $k\ge1$ ergibt `TrainMoment.lean` durch die letzten $N/2$ Beiträge

$$
 E(x)\le 2^{-k},\qquad
 \frac1{16}\le Q_{d+N}(x)\le(d+N)2^{-k}.
$$

Oberhalb des Zuges bleibt das Zahlmoment gleich (`settled`). Bei $d=0$ liegt es dort stets zwischen $1/16$ und $1$ (`spread`). Für jedes **feste** Fenster $m$ gilt dagegen $Q_m\le 2^{-r}$ sobald $k\ge r+m$ (`fixed_cut_small`). Die konkrete Familie wird in der Ω-Norm beliebig klein und bleibt im vollständigen Zahlmoment vom Nullwert getrennt. Das liefert keine universelle Energieschwelle für andere Auslösefolgen.

`InfiniteMoment.lean` prüft einen einzelnen Zustand $y$, dessen Koeffizienten auf allen aufeinanderfolgenden Blöcken genau den obigen Amplituden entsprechen. `extract` isoliert jeden Block ohne Annahme über die übrigen Richtungen. Aus dem Zuwachs von mindestens $1/16$ pro Block ab $k=1$ folgt für $d_k=\text{offset}(k)$

$$
Q_{d_{n+1}}(y)\ge n/16,\qquad
\forall a\in\mathrm{TreeR}\ \mathrm{QStar}\ \exists r\ \forall m\ge r,\quad Q_m(y)>a .
$$

Die Beweise `accumulated` und `divergence` benötigen ausschließlich diese Koeffizientenidentitäten. Damit fällt dieser Zustand aus jeder Modellklasse mit beschränktem erstem O6-Moment heraus, auch wenn er zum Ω-Energieraum gehört. Ob die physikalische Energie ein solches Moment verlangt, bleibt offen.


## Gegenprobe mit anderer Zugform

Die Schranke $1/16$ für den ersten Zug könnte eine allgemeine Stabilität bei beschränktem Zahlmoment nahelegen. `SlowTrigger.lean` liefert ein Gegenbeispiel innerhalb derselben zusätzlichen Kontaktregel aus `LoadedContact`. Es setzt $M=2^{h+1}$ und durchläuft $M$ Abschnitte. Abschnitt $i$, beginnend bei $2^i-1$, enthält $2^i$ Kontakte. Jeder Teilkontakt erhöht die Cayley-Koordinate um $1/(M2^i)$. Die Amplitude ergibt sich wie in `SmallTurns.advance` durch Division des Inkrements durch $1+u_\text{alt}u_\text{neu}$. Damit endet die Koordinate nach Abschnitt $i$ exakt bei $(i+1)/M$.

Der kombinierte Beitrag aus Ω-Energie und erstem O6-Moment ist in Abschnitt $i$ höchstens

$$
2^i\cdot 2^{i+1}\cdot (M2^i)^{-2}=2/M^2 .
$$

Für jedes $h$ konstruiert `CNNA.SlowTrigger.weak_both` einen Eingang $a$ mit

$$
\forall m,\quad E(a)+Q_m(a)\le 2/M=2^{-h}.
$$

Zum geladenen Zustand mit Anzeige $(r,0)$ und Pilotamplitude eins addiert, ergibt er die Anfangsenergie $r^2+1+E(a)$. Ab Runde $2^M$ zeigt das System dauerhaft $(0,r)$ an. Bei $r\ne0$ schließt das eine positive Schwelle selbst für die kombinierte Größe aus, sofern man beliebig lange Züge zulässt. Die angegebene Dauer ist eine konstruktive obere Schranke für diese Familie. Eine Aussage über optimale Dauer oder den Preis eines materiellen Schaltvorgangs folgt daraus nicht. Der gegenläufige unendliche Zug in `InfiniteMoment` und diese Folge jeweils endlicher Eingänge haben verschiedene Quantoren.


## Ein einzelner Eingang mit summierbarem erstem Moment

`SparseSequence.lean` verteilt die nächste Vierteldrehung in Gruppe $k$ auf $2^k$ Abschnitte. Mit $d_k=2^k-1$ und $a=d_k+i$ für $0\le i<2^k$ beginnt Abschnitt $a$ bei Modennummer $d_a$ und hat $2^a$ Glieder. Das Inkrement der Cayley-Koordinate beträgt $2^{-k-a}$. Bei der gewählten Kontaktregel, Pilotamplitude eins und Stand $(r,0)$ nach der ersten Runde ergibt `Sparse.alternating` die exakten Ausgangswerte null und $r^2$ im Wechsel zu den Zeiten $t_k=1+d_{d_k}$.

Auf denselben Einlaufkoeffizienten lässt sich das Interesse am unendlichen Rest präzise prüfen. Setze $J_m=R_m+Q_m=\sum_{j<m}(j+1)q_j$. Nach `SparsePrice.lean` trägt ein Abschnitt höchstens $2\cdot 4^{-k}$ und die gesamte Gruppe höchstens $2\cdot 2^{-k}$ bei. Deshalb gelten für denselben Zustand

$$
\forall m,\quad J_m\le4,\qquad
\forall n\ge m\ge d_{d_{k+2}},\quad
0\le Q_n-Q_m\le J_n-J_m\le 2^{-k}.
$$

`Sparse.both` und `Sparse.uniform_tail` verwenden ausschließlich die angegebenen Einlaufkoeffizienten. Insbesondere zählt $J_m$ keine Energie in orthogonalen Komponenten wie dem geladenen Speicher. Der erste Moment des Einlaufs hat damit einen expliziten Cauchy-Modul. Bei $r\ne0$ verhindert diese Kontrolle die wiederholte Umschaltung nicht. Dabei sind die Koeffizienten gezielt präpariert. Über die Häufigkeit solcher Zustände oder über Störungen eines realen Materials sagt das Beispiel nichts aus.


## Zweites Moment und tatsächlicher O6-Operator

Die Gewichtung aus `SecondMoment.lean` lässt sich auf demselben Einlaufarm operatorisch ausrechnen. `ClockSquare.operator_identity` beweist für jeden vollständigen Zustand $x$ und jeden Schnitt $m$ die Identität

$$
M_{2,m}(x)=\sum_{j<m}(j+1)^2q_j(x)
          =R_m(x)+2Q_m(x)+E(N_m x).
$$

$N_m$ ist die Darstellung des vorhandenen `clockCut`. Der Term $E(N_m x)$ folgt aus Selbstadjungiertheit und Orthogonalität der nächsten Zelle zum bisherigen Schnitt. Das Quadrat der Stufen inklusive Grundwert ist damit auf die Ω-Operatoren zurückgeführt. Für den in `SecondMoment.complete` normierten endlichen Zug mit Einheitsladung und Einheits-Pilot, Versatz $d$, Länge $n$ und vollständigem Umschlag gilt $M_{2,d+n}\ge (d+1)/4$. Die Zuordnung dieses Moments zu physikalischer Arbeit ist weiterhin offen.

Für den unendlichen Eingang aus `SparseSequence` zeigt schon der letzte Abschnitt jeder Gruppe ein anderes Verhalten als beim ersten Moment. In Gruppe $k$ trägt jedes seiner Glieder mindestens $2^{-2k-2}$ zum zweiten Moment bei. Die Abschnittslänge beträgt mindestens $2^{2k}$. Daher folgen aus `ClockSquare.gain`, `accumulated` und `operator_divergence`

$$
M_{2,d_{d_k}}(x)\ge k/4,\qquad
\lim_{m\to\infty}E(N_m x)=+\infty .
$$

Die zweite Folgerung nutzt $R_m+2Q_m\le8$ aus der vorigen Rechnung. Sie gilt für jeden Zustand mit genau diesen Einlaufkoeffizienten, unabhängig von seinen übrigen Komponenten. Beschränktes erstes Zahlmoment und beschränkte Normen der abgeschnittenen Zahloperatoren stellen damit verschiedene Anforderungen an einen einzelnen Ω-Zustand. Welche dieser Anforderungen ein physikalisches Reservoir erfüllen muss, ist aus dieser Unterscheidung allein nicht entschieden.


## Wann der abgeschnittene Rest die Anzeige nur wenig ändert

`UniformMeter.lean` verwendet `SecondMoment.orbit_bound` und die tatsächliche Ω-Reduktion $x_d=\text{trim}_d(x)$ aus `IsometricLimit.lean`. Für Pilotamplitude eins, normierte Anfangsanzeige und $M_{2,j}(x)\le M$ für alle $j$ bezeichnet $u_n(x)$ das reelle Anzeigepaar nach $n$ Runden. Dann gilt nach `quantitative`

$$
(d+1)\,\|u_n(x)-u_n(x_d)\|^2\le 8M
\qquad\text{für alle }d,n .
$$

Bis einschließlich Runde $d+1$ stimmen die Anzeigen exakt überein. Danach bleibt die Anzeige der Reduktion bei $u_{d+1}(x)$ stehen. Für jedes natürliche $q\ge8M$ genügen daher alle Schnitte $d\ge q\,2^k$, um den quadratischen Fehler für alle Zeiten auf $2^{-k}$ zu begrenzen. Die Wahl der Tiefe in `uniform_stability` gilt gemeinsam für alle zulässigen Orte, Kopplungsindizes und Zustände mit derselben Schranke $M$. `late_orbit` liefert die entsprechende Cauchy-Abschätzung für die ungekürzte Anzeige. Eine Konvergenz zu einem bestimmten Ausgang und die Entstehung eines einzelnen Klicks folgen daraus nicht.
