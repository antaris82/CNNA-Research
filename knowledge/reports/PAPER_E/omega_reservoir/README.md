# Paper E · Eine vorgeladene Ω-Reserve und die Grenze der autonomen Auslösung

23.12.2026 · ChatGPT · unversiegelte native Studie · CL-311 bis CL-315 vorgeschlagen. Reviewbasis `8e4b83003a63a6365c0b11ce235be6579283e2d3`. Unabhängige Prüfung und Integration stehen aus.

**[Review 17 – neue Resultate und Annahmen](REVIEW17.md)** · [Dateien und Sätze](INDEX.md) · [Prüflauf](REPLAY.txt) · [Prüfsummen](SHA256SUMS)

Die 36 Lean-Module der zuvor unveröffentlichten Studie bleiben unverändert. Die 20 neuen Module mit Präfix `Res17` verbinden die Ausstrahlung mit der lokalen Oszillatorenergie. Sie begrenzen die Wirkung beliebig langer Störungen auf die geladene Reserve, trennen die Drehung einer Anzeige von einer Entladung und behandeln den Schutz gegen einen unendlichen späteren Einlauf. Der Dreipunkttest schließt eine additive Realisierung der gemessenen Entladung durch eine gemeinsame positive quadratische Form aus. Details folgen in [Review 17](REVIEW17.md).

**Ergebnis.** Ein anfänglich geladenes System kann im vorhandenen linearen Port früher und phasenabhängig Energie abgeben. Seine stille Vergleichspräparation verliert selbst Energie. Eine exakt dunkle Ausgabe, deren Besetzung die gesamte zugeführte Signalanregung übersteigt, ist für gemeinsame paarungserhaltende Dynamik und dieselbe regionale Projektion ausgeschlossen. Der Beweis lässt den gesamten unendlichen Ω-Zustand zu.

Mit einem zusätzlich gewählten zustandsabhängigen Kontakt am bestehenden Rücklauf gelingt eine echte Übertragung der Ω-Energie aus einer separat geladenen Mode in den auslaufenden Arm. Die Besetzung ist am entwickelten Gesamtzustand nachweisbar. Der neue Kontakt erhält die Norm jedes Laufs, verändert jedoch die Paarung verschiedener Läufe. Seine Auswahl durch die primitive Dynamik und die Identifikation der abgegebenen Ω-Energie mit physikalischer Arbeit bleiben offen.

## 1. Was geprüft wurde

Der [Messprototyp in Review 16](https://github.com/antaris82/CNNA-Research/tree/ddfb9de1801d4f095ef21cb7529acf0bd4a009a7/knowledge/reports/PAPER_E/measurement_prototype) ist die Vergleichsfassung. In `OBLIGATIONS.md`, Review 16, Punkte 1–4, und `unit16/Unit16Installation.lean` sind unterschiedliche Probleme erkennbar. H19 bindet die realen H17-Zeilen und eine unitäre Bank. Das dortige Anfangskonto verschwindet bei der Nullzeile. Zum offenen Punkt 2 gehören eine unabhängige Ladung, ihr Hamiltonoperator, eine auslösersensitive Entladung und der Schutz oder die Erneuerung der Einträge. Die Punkte 1, 3 und 4 betreffen lokale Erreichbarkeit und Uhren, Einzelereignis und kubische Antwort.

Der aus den Ereignissen auf der Basisrevision neu aufgebaute Katalog enthielt 352 Änderungen ohne Konflikte. Die Auswahl der Anschlussstellen erfolgte vor der Erweiterung. Der Zieltext bleibt entscheidend, auch wenn zu einem offenen Eintrag schon Teilsätze existieren.

| Bestand | Bedeutung für den Test |
|---|---|
| P61, CL-134, CL-277 | Bereits vorhandene Dunkel-, Lade- und Abgabesätze. Ein gemeinsamer irreversibler Aufwand für zwei konkurrierende Markierungen ist eine stärkere Forderung. |
| CL-159 offen, CL-160 geschlossen, CL-178 offen | Der integrierte geschlossene Rücklauf liefert den realen Schritt. Der Übergang verschiedener Protokolle unter einer gemeinsamen Paarung ist eigens zu prüfen. |
| CL-205 und CR-chatgpt-66c3a130 geschlossen, CL-285 angenommen | Armoperatoren, Kovarianz und Fehler durch ausgelassene Einlaufmoden. |
| CL-295 angenommen, CL-298 teilweise bearbeitet | Der vorhandene nichtlineare Überlappungskontakt liefert die Drehformel. Seine Verdrahtung sowie die Energiedeutung verlangen eigene Nachweise. |
| CL-303 bis CL-310 offen | Speicheralter, Zellphase, Zählung, Koinzidenzen und tatsächliche Kontaktzeiten. Die hier bewiesene Besetzung ersetzt keinen Zahlungssatz. |

Die Bestandsquellen umfassen insbesondere `PHASE_III/Phase3_0185/GenesisDRP{Metastability,ReservoirObstruction,PhasePreparation,PhaseRelease,ReservoirPhase}.lean`, `Phase3_0186/GenesisDRPReserveTrace.lean`, `Phase3_0206/FoilO6RewindBudget.lean`, `Phase3_0250/CL160NativeClosedReturn.lean` und `CL160ReturnDecay.lean`. Aus Paper H werden die fünf unveränderten Studienmodule `SixArm`, `JointStep`, `TreeCellCoordinates`, `OmegaCellTreeN` und `ContactTreeN` gebaut. Die Datei [Geometry.md](Geometry.md) ordnet die weiteren Strukturbeweise ihren Quellen zu.

### Träger, Unendlichkeit und Zeit

Der tatsächliche Typ in `GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean` ist `OmegaNode axis` mit Stammkoordinate `TreeZ`, Seitenwort und ausgehenden Labels `TreeN`. Auch `ChildOmega` in `Foundation/PathRationals/TreeNumbers/PathTriples.lean` ist `TreeN`. Arität meint die Anzahl ausgehender Kanten. Die natürliche oder ganzzahlige Nummerierung der abzählbar vielen Kinder ist davon zu unterscheiden. Die lokale Auswahl `Child (r248Arity b)` umfasst $b+2$ Labels. Das Beispiel `SixArm.six` stellt sechs verschiedene Arme bereit. Der Umgebungsraum bleibt `OmegaHaarNamedEnergyCompletion p` aus G546. Alle Zustände haben endliche Ω-Energie $E(x)=\langle x,x\rangle$. Das setzt keine endliche Trägerausdehnung voraus.

[SignedBranches.lean](SignedBranches.lean) realisiert die ganzzahlige Nummerierung der Kinder durch $n\mapsto 2n$ für nichtnegative Labels und $-(n+1)\mapsto 2n+1$. Die Inversen, die eindeutige Eltern-Kind-Zuordnung und sämtliche Höhen in `TreeZ` sind bewiesen. Daraus entsteht keine Invarianz eines ausgewählten Response unter Verschiebung der Labels. Die Auslaufalter sind seit dem jeweiligen Kontakt vergangene Schritte und daher nichtnegativ.

Ein Schritt des jeweils angegebenen Operators ist die Zeiteinheit. Amplituden und Besetzungen stehen in der Ω-Normierung. Es gibt hier weder einen Umrechnungsfaktor in Sekunden noch eine Energiekalibrierung. Die Orientierung des Einlaufs, das markierte Armpaar, die lokale Drehebene und die Systemgrenze sind explizite Wahlen. Ein abgeschnittener Arm wird durch tatsächliche Reminimierung und Residualbildung behandelt. Dies ist keine gleichzeitige Abschätzung einer Summe über alle denkbaren Armwahlen.

## 2. Der lineare Bestand und sein unendlicher Rest

### 2.1 Geladener Port

[PortDischarge.lean](PortDischarge.lean) führt den bestehenden Zug aus Pumpfolge und Signal autonom bis zum Kontakt. `same_residual` vergleicht dieselbe Vorgeschichte für verschiedene letzte Amplituden. Der binäre Fall mit Pumpfolge $[1]$ hat $c=-3/4$ und Speichervorrat $7/16$. Die Spalte rechts ist neue Abgabe abzüglich stiller Abgabe und Signalenergie.

| Signal $a$ | neue Abgabe | verbleibender Vorrat | Überschuss |
|---:|---:|---:|---:|
| $0$ | $49/256$ | $63/256$ | $0$ |
| $3/4$ | $1$ | $0$ | $63/256$ |
| $-3/4$ | $1/64$ | $63/64$ | $-189/256$ |

Die Anpassung maximiert die frühe Abgabe nach Abzug der Signalenergie. [PortAfterglow.lean](PortAfterglow.lean) beweist für den binären Port und beliebige Pumpfolgen den kumulierten Überschuss nach $n$ weiteren stillen Takten als $(9/16)^n$ mal den anfänglichen Überschuss. Er geht gegen null. Eine frühe Abgabe kann also den Eindruck eines zusätzlichen Energiegewinns erwecken.

### 2.2 CL-160 ohne leeren Außenzustand

Es gelten $T=\mathrm{ClosedReturn.round}$, $x_n=T^nx$, $I_n=\mathrm{slot}(x_n)$, $X_n=\mathrm{activeEnergy}(x_n)$. $W_j$ sind die tatsächlichen rechten Einlaufmoden, $J_n$ ist die kumulierte frische Emission und $D_n=\sum_{j<n}I_j^2$. Für **jedes** benannte $x$ folgen aus [TailLedger](TailLedger.lean), [FullReturn](FullReturn.lean) und [ReturnLimit](ReturnLimit.lean)

$$
I_{j+1}=\langle W_j,x\rangle,\qquad
X_n+J_n=X_0+D_n,\qquad X_n\longrightarrow0,\qquad J_n-D_n\longrightarrow X_0.
$$

Zum Beweis wird der tiefe Einlaufkegel ab $l$ über $P_l$ projiziert. Der Rest $x-P_lx$ wird nach endlich vielen Schritten einlauffrei. Die aktive Energie seines weiteren Verlaufs fällt nach dem vorhandenen CL-160-Satz ab. $E(P_lx)$ wird bei festem $x$ klein. Paarungserhaltung begrenzt den Beitrag des weggelassenen Vektors für alle späteren Zeiten. Die beiden Grenzübergänge werden mit expliziten Präzisionen geführt. Bei dauerhaft verschwindender frischer Amplitude sind $X_n$ und $I_n^2$ für alle $n$ null. Das schließt keinen Speicher in anderen Moden aus.

[IsometricLimit.dark](IsometricLimit.lean) verschärft den Vergleich. Für jede gemeinsame paarungserhaltende Abbildung $U$, jeden Vorrat $r$, jede Störung $u$ und jede der nativen Projektionen $P$ gilt

$$
P U(r)=0 \quad\Longrightarrow\quad E(P U(r+u))\le E(u).
$$

Die Voraussetzung betrifft die ganze stille Projektion. Ein dunkler Zähler oberhalb einer Schwelle, ein unbeschränkter Arbeitsoperator, eine nichtadditive Präparation oder das kumulierte Mehrfachzählen derselben Mode fallen nicht automatisch darunter. `all_future` gibt für $T^n$ ein einziges Fehlerbudget für alle späteren Zeiten, Projektionen und normierten Einzelmoden.

### 2.3 Effektive Dekohärenz und Rückkehr eines Phasenterms

[TailCoherence.lean](TailCoherence.lean) benutzt das O6-Paket $W_{n+1}+tW_n$. Nach $n+1$ Schritten liegen die beiden Komponenten getrennt als $W_0$ und $tV_0$ vor. Die angegebene regionale Algebra liefert dieselbe quadratische Ablesung wie das Gemisch. Nach zwei weiteren Schritten beträgt der Unterschied der frischen Energien zwischen kohärenter und getrennter Rechnung

$$
-2\alpha^2\beta^2 t,\qquad \alpha=\mathrm{cl104A}(b),\quad \beta=\mathrm{cl104Beta}(b).
$$

Die Messbarkeit hängt vom erlaubten Zugriff ab. Die gemeinsame Fortsetzung stellt Zugriff auf den Kreuzterm her. `TailLedger.optimal_excess` optimiert die frühe Überschussabgabe auf diesem Paket. Die Parameter von CL-160 gehören zu einem anderen Operator als der binäre DRP-Koeffizient $-3/4$.

## 3. Vom Vorrat zur auslaufenden Ω-Energie

### 3.1 Gewählte Kopplung und ihre Herkunft

Seien $L_j$ die orthonormalen Moden eines im ursprünglichen $T$ ruhenden Arms und $K$ die vorhandene Bankmode `cl104U`. Die Präparation

$$
R=r L_0+u L_2,\qquad x=R+t W_d
$$

hat auch bei $t=0$ dieselbe Ladung $r^2$ und dieselbe Referenzenergie $u^2$. Der Kreuzterm mit $W_d$ verschwindet. Die Ladung ist vorgegeben. Die hier bewiesene Vorladung des DRP-Ports aus Abschnitt 2 präpariert diese neue Mode nicht automatisch.

Die verwendete Drehung kommt aus `ContactTreeN.turn` in Paper H. Die Identifikation ihrer Argumente und der gedrehten Ebene ist die zusätzliche Annahme. Der Zeitschritt erfolgt auf dem gemeinsamen Ω-Träger ohne nachträgliche Fallwahl, ohne externen Umschaltzeitpunkt und ohne Zugriff auf zukünftige Signalamplituden.

$$
q(x)=\langle L_2,x\rangle I(x),\quad
C(q)=\frac1{1+q^2}
\begin{pmatrix}1-q^2&-2q\\2q&1-q^2\end{pmatrix},\qquad
F(x)=T\big(C_{L_0,K}(q(x))x\big).
$$

Die Ebenendrehung belässt den orthogonalen Rest. Der Kontakt verändert die aktive Bank, diese wirkt in der nächsten Runde auf die Ladung zurück, falls der Kontakt wieder öffnet. Einlauf und Referenz bleiben vom Drehteil unberührt. [RadiativeContact.lean](RadiativeContact.lean) beweist Umkehrbarkeit, Ω-Energieerhaltung und den tatsächlichen Zulauf aus $W_j$. Präparation, Orientierung und Referenz werden nicht aus einer universellen Ω-Auswahlregel gewonnen. Bei beliebigen reellen $r,u,t$ gibt es keine angebaute diskrete Schwelle.

### 3.2 Eine Bilanz für jeden vollständigen Zustand

[LiveLedger.lean](LiveLedger.lean) behandelt auch spätere Rückflüsse. Sei $x_n=F^nx$, $V_j$ die rechten Auslaufmoden und

$$
S(x)=\langle L_0,x\rangle^2+X(x),\qquad
A_n(y)=\sum_{j=1}^n\langle V_j,y\rangle^2 .
$$

Für alle $x,n$ gilt nach `all_inputs`

$$
S(x_n)+A_n(x_n)=S(x)+D_n(x).
$$

$D_n$ ist genau derselbe tatsächliche Zufluss wie im linearen Rücklauf. Die übrigen Freiheitsgrade sind nicht als zusätzliche Energiequellen verbucht. Die Aussage `permanent` gilt auch bei weiterem Einlauf

$$
\langle V_{j+1},x_{n+1+j}\rangle=\mathrm{fresh}(x_{n+1}).
$$

Damit sind frühere signierte Amplituden am richtigen Alter erhalten. Die Persistenz betrifft den mitwandernden Eintrag. Ein festes lokales Fenster kann ihn später verlieren. Aus dieser Relation folgt weder eine digitale Entscheidung noch thermodynamische Irreversibilität. Die Inverse bleibt explizit.

### 3.3 Vollständige Entladung und Gegenprüfung

[LiveDischarge.lean](LiveDischarge.lean) und [OutletLimit.lean](OutletLimit.lean) verfolgen den ganzen Lauf einschließlich der Ausbreitung. Das isolierte Signal $tW_d$ erreicht den Slot nach $d+1$ Schritten. Der nächste Schritt öffnet die Kopplung. Der Anteil der anfänglichen Ladung, den der Drehteil vor der nächsten CL-160-Runde in die Bank überträgt, beträgt

$$
\eta(ut)=\frac{4u^2t^2}{(1+u^2t^2)^2},\qquad
\lim_{n\to\infty} A_{n+1}(F^{d+2+n}x)=t^2+r^2\eta(ut).
$$

Hier liegt der Schwerpunkt auf dem Einzelsignal. Die Abwesenheit späterer Eingaben folgt in diesem Fall aus der expliziten Eingangspräparation und der Verschiebung der orthogonalen Moden. Für allgemeinen weiteren Zustrom gelten die Bilanz aus 3.2 und die Schranken aus [Review 17](REVIEW17.md). Der Einzelpulsgrenzwert ist dann nicht zugesichert.

Für $ut=1$ gelten gemeinsam die Aussagen aus `autonomous_release`.

* Das geladene $R$ ist ein exakter Fixpunkt. Jede der betrachteten Auslaufbesetzungen ist im stillen Lauf null.
* $E(F^nx)=r^2+u^2+t^2$ zu jeder Zeit. Bis einschließlich $d+1$ stimmt der Lauf mit dem unveränderten $T$ überein.
* Ab $d+2$ ist die Ladungsmode leer. Die Auslaufbesetzung konvergiert gegen $r^2+t^2$. Die bezahlte Referenzenergie $u^2$ verbleibt im System.
* Die Paarung der beiden Anfangszustände ist $r^2+u^2$. Nach dem Umschlag ist sie $u^2$.

Für $r\ne0$ schließt die letzte Gleichung jede gemeinsame paarungserhaltende Realisierung auf diesen Zuständen mit dieser Ablesung aus. Ein bloßes Vergrößern um dieselben unkorrelierten orthogonalen Reservemoden erhält diese Differenz. Eine abweichende Einbettung oder eine andere physikalische Energiedefinition bedürfte eines eigenen Beweises.

Ein Zahlenbeispiel in natürlichen Modellgrößen ist $r=3,u=10,t=1/10$. Die Gesamtbilanz beträgt $109{,}01$, die späte Auslaufbesetzung $9{,}01$ und der Referenzbestand $100$. Die große Referenz ist ein realer Aufwand dieser Präparation. Für **festes** $u$ geht $\eta(ut)$ mit $t$ gegen null. Vollständiges Auslösen bei beliebig schwachem Einzelpuls und festem Referenzbestand ist damit nicht gezeigt. Der stille Fixpunkt ist eine exakt invariante Präparation. Die Umgebungsschätzung aus [Res17Neighbourhood](Res17Neighbourhood.lean) gilt für emittierte Energie und Ladungsverlust. Für physikalische Metastabilität fehlen eine Dynamik der Präparation, ein Störungsmodell, eine Aktivierungsbarriere und eine Lebensdauer.

## 4. Die Außenmoden einer einzigen Welt

Für den Stabilitätstest greift die gleiche Kontaktform an $L_0,L_1$ an, anstelle des auslaufenden Bankports. Dieser zweite Schritt $F_{\rm M}$ und sein Meter $z=(\langle L_0,x\rangle,\langle L_1,x\rangle)$ sind in [LoadedContact](LoadedContact.lean), [DelayedPulse](DelayedPulse.lean) und [ContactBoundary](ContactBoundary.lean) definiert. Seine aktiven CL-160-Ablesungen stimmen mit $T$ überein. Ein weiterer passender Kontakt kann den Eintrag zurückdrehen. Die folgenden Aussagen betreffen den ruhenden Arm. Den Unterschied zum Strahlungskontakt belegt [Res17Separation](Res17Separation.lean) an identischen Eingangsvektoren.

Für Einheitspilot und Einheitsladung erzwingt vollständige Übertragung nach $n$ Kontakten $2\le4nE_{\rm in}$. Ein Zug der Länge $N=2^k$ mit $f_j=N/(N^2+j(j+1))$ erreicht sie mit $E_{\rm in}\le1/N$. Die Drehungen folgen exakt der Cayley-Koordinate $j/N$. [SlowTrigger.weak_both](SlowTrigger.lean) verteilt die Drehung über mehrere solche Abschnitte. Für jede Präzision $h$ lässt sich die Summe aus Zulaufenergie und jedem abgeschnittenen ersten Moment unter $2^{-h}$ halten. Der vollständige Umschlag ist spätestens zum Takt $2^{2^{h+1}}$ erreicht, danach bleibt der endliche Eingang leer. Das ist eine hinreichende Dauer für diese konkrete Folge.

**Festes $x$ statt wechselnder Außenpräparation.** Das erste Beispiel [SingleWorld.one_world](SingleWorld.lean) besitzt endliche Ω-Energie und unbeschränktes erstes Zahlmoment. Das stärkere Beispiel [SparseWorld.fixed_finite_moment](SparseWorld.lean) besitzt eine einheitliche Fehlerschranke für den Rest des ersten Moments. Beide werden konstruktiv aus einer Folge benannter Vektoren aufgebaut. Die benötigten gemeinsamen Cauchy-Namen kommen im zweiten Beispiel aus rationalen Koeffizienten. Setze

$$
M_{1,m}(x)=\sum_{j<m}(j+1)|\langle W_j,x\rangle|^2,\qquad
M_{2,m}(x)=\sum_{j<m}(j+1)^2|\langle W_j,x\rangle|^2.
$$

Der stärkere Zustand erfüllt $M_{1,m}\le4$ für jedes $m$. Die Ablesung wechselt an den Gruppenenden $\tau_k=2^{2^k-1}$ zwischen $0$ und $r^2$. Für die Schnitte $l=\tau_{2k}-1$ ist der reduzierte Zustand $x-P_lx$ exakt aus diesem einen Vektor gewonnen. Der Fehler in der Ω-Norm geht gegen null. Die Anzeigen stimmen bis einschließlich $l+1$ überein. Die geschnittene Anzeige bleibt danach dunkel, die volle erreicht bei $\tau_{2k+1}$ wieder $r^2$. Die Rückwirkung ist in den ursprünglichen Koeffizienten enthalten. Diese spezielle Folge ist eine vorbereitete kohärente Folge und keine Aussage über typische Umgebungen.

**Gegenprobe mit einer stärkeren Voraussetzung.** [ClockSquare](ClockSquare.lean) stellt $M_{2,m}$ als $R_m+2Q_m+E(N_mx)$ über die bereits vorhandenen abgeschnittenen Zahloperatoren dar. Beim stärkeren Gegenbeispiel divergiert $E(N_mx)$. Für Einheitspilot, normierte Anfangsanzeige und $M_{2,m}\le M$ für alle $m$ beweist [UniformMeter.quantitative](UniformMeter.lean) dagegen für jeden Zeitpunkt $n$ und jeden Schnitt $d$

$$
(d+1)\,\|z(F_{\rm M}^n x)-z(F_{\rm M}^n(x-P_dx))\|^2\le8M.
$$

Das liefert eine gemeinsame Tiefe für alle Zeiten und alle so beschränkten Präparationen. Die hinreichende Bedingung ist keine bewiesene notwendige Bedingung und keine aus Ω abgeleitete thermische Randbedingung. [Geometry.md](Geometry.md) erläutert den Zusammenhang mit dem lokalen Oszillator, der reellen Drehebene, den Clifford- und Lie-Wirkungen, Spin, Quaternionen, den Zorn-Matrizen der Spaltoktonionen, den Lorentzablesungen und den Uhren. Keine dieser Strukturen liefert allein die fehlende Auswahl des Kontakts.

## 5. Prüfkarte und nächste Beweispflicht

Die Tabelle ordnet die 36 ursprünglichen Module zu. [Review 17](REVIEW17.md) und der [Index](INDEX.md) ergänzen die 20 neuen Module und den Prüfauftrag.

| Aufgabe | Primäre Dateien und Prüfpunkte |
|---|---|
| CL-311 | `PortDischarge`, `PortAfterglow`, `FullReturn`, `TailLedger`, `ReturnLimit`, `IsometricLimit`. Identische Pumpe, Leckage, vollständiger Außenvektor, Vorzeichen bei Abzug der Eingabe. |
| CL-312 | `TailCoherence`, `ClockCharge`, `ClockGeometry`, `ClockInlet`, `SignedBranches`. Erlaubte Algebra, Modenalter, Rücklauf, Zuordnung der beiden Uhren, Höhen und Kinder. |
| CL-313 | `LoadedContact`, `DelayedPulse`, `ContactBoundary` für den Meter. `RadiativeContact`, `OutletLimit`, `LiveDischarge`, `LiveLedger` für den Auslauf. Prüfen, welche Paarung bei welchem Schritt verloren geht, und ob Auslaufalter, Vorrat und Eingabe in derselben Entwicklung gebucht sind. |
| CL-314 | `WeakTrain`, `SmallTurns`, `LongTrigger`, `DurationBound`, `TrainMoment`, `SlowTrigger`, `SecondMoment`. Taktversatz, normierte Präparation und Preis des Referenzmodus. |
| CL-315 | `InfiniteBlocks`, `BlockLimit`, `InfiniteRead`, `InfiniteMoment`, `SingleWorld`, `BoundedSynthesis`, `SparseSequence`, `SparsePrice`, `SparseWorld`, `ClockSquare`, `UniformMeter`. Ein gemeinsamer Cauchy-Name, Schnitt desselben Zustands, erste und zweite Momente, Quantoren der uniformen Abschätzung. |

**Offener Anschluss an H19.** Eine Herleitung muss aus dem tatsächlichen Quellen- und Rücklaufzustand die Kopplung an die reservierte Mode auswählen. Die Wahl der aktiven Bank gegenüber der zweiten ruhenden Mode ist bereits eine physikalische Zusatzentscheidung. Für eine gemeinsame unitäre Mikrodynamik sind die messbare Arbeitsgröße, die Einbettung des Still- und des Signallaufs und der Umgang mit der in Abschnitt 2 bewiesenen Schranke explizit zu bestimmen. Ein lokaler Hamiltonwert des bestehenden Oszillators ist bereits durch die nächsten beiden Abgaben belegt. Seine erneute Addition wäre Doppelzählung. Zu prüfen bleiben die Präparation und der Unterhalt der Referenz, eine positive Arbeitsbilanz im gewählten Energiebereich, Schutz bei Störungen und die Erneuerung. Die angegebene Zusatzdynamik wurde nicht aus einer unitären H19-Erweiterung gewonnen.

CL-277 bleibt für einen einheitlichen irreversiblen Aufwand, Erreichen und Überleben einer Marke offen. Die Zustandsabbildung auf H19-`Exchange.actual`, MI1, MI2, ein einzelnes beobachtetes Ereignis, die kubische Gesamtantwort und die früheren Koinzidenzzahlen erhalten durch diese Studie keine Freigabe. Die Messprototyp-Dateien wurden nicht geändert. Die vorgeschlagenen CL-Ziele bleiben nach Katalogaufnahme offen. Als Nächstes sind Reservierung und unabhängige Reproduktion eines Kandidaten auf dem veröffentlichten Stand erforderlich. Alle neuen Beweise sind ChatGPT zuzurechnen. Die oben genannten Vorgängermodule bleiben unverändert.

### Reproduktion

Vom Repository-Stamm mit der vorhandenen Lean-4.35.0-Werkzeugkette ausführen.

```sh
cd knowledge/reports/PAPER_E/omega_reservoir
sha256sum --check SHA256SUMS
python3 -B replay.py
```

[replay.py](replay.py) baut die benötigten Projektimporte über Lake, dann die fünf Vorgänger und die 56 Studienmodule in einem frischen temporären Verzeichnis. Es prüft die exakte Replay-Menge per `leanchecker` sowie die Axiome aller deklarierten Konstanten einschließlich privater und generierter Deklarationen. Der zusätzliche Ausdruck ausgewählter Axiome erleichtert die Sichtkontrolle. [checks.py](checks.py) verwendet ausschließlich rationale Python-Arithmetik. Die Kontrollen für allgemeine Drehungen enthalten auch rationale Einheitskreispunkte als algebraische Gegenprobe. Diese Werte werden nicht als zusätzliche physikalische Portparameter ausgegeben. [probe17.py](probe17.py) prüft den binären Spezialfall mit exakten Paaren rationaler Zahlen in $\mathbb Q(\sqrt7)$. Die Protokolldatei [REPLAY.txt](REPLAY.txt) ist ein lokaler Studiennachweis. Ein integrierter Host-Export oder eine unabhängige Annahme wird damit nicht behauptet.
