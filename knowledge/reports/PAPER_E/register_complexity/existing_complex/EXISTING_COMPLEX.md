# Ergänzung/Korrektur: die vorhandenen komplexen Strukturen am konkreten Messapparat

22.12.2026 · Autorenstudie, unversiegelt. Diese Ergänzung setzt die bereits gewonnenen komplexen Strukturen ein. Der generische Rangbeweis in `NoComplex.lean` bleibt gültig, beantwortet aber die Frage nach der tatsächlich ausgezeichneten Struktur nicht. Er ist nicht der Ausgangspunkt dieser Ergänzung. Keine Änderung der unabhängig geprüften CL-300-Quellen.

## 1. Zwei vorhandene Strukturen, nicht eine neue Wahl

**Native Spektralstruktur.** `Rootless_Global.G571HaarComplexSpectralFiber` definiert `omegaHaarSpectralComplex p a d r = r [P_a,P_d]`. `G572HaarSpectralCliffordPlane` liefert die komplexe Wirkung auf der tatsächlich erzeugten Winkelebene. `Phase3_0199.GenesisFoilAdjacentTransport` definiert `ffFoilAdjacentJ`, `ffFoilAdjacentNormalizer`, `ffFoilAdjacentChart` und beweist ihre Wirkung und Koordinatenisometrie. `Phase3_0200.FoilNativeFlow` identifiziert die tatsächliche Response-Dynamik mit der komplexen Multiplikation durch `ffFoilAdjacentCoord`. Das sind produktive Definitionen und Sätze. Sie sind nicht als globaler Skalar auf dem ganzen nativen Ω-Träger bewiesen.

**Global ausgezeichnete Struktur.** Paper H `triple/GLOBAL_TIME.md` §§2–4 verwendet den bereits festgelegten gewichteten Abwärtsshift in Richtung der Verzweigung, $S e=\sum_j w_j f_j(e)$, mit $w_0^2=w_1^2=1/8$ und $w_j^2=\rho_{j+1}^2-\rho_j^2$ für $j\ge2$, $\rho_q=1-1/q$. Die bestehende Struktur ist

$$K=S-S^*,\quad H=|K|,\quad J_0(Hx)=Kx,\quad J_0^2=-I.$$

Für diesen festgelegten Generator und nichtnegative Energie ist die komplexe Struktur mit der dortigen Konvention $i=-J_0$ eindeutig. Die Konstruktion und der Lokalitätssatz sind analytisch formuliert auf der spezifizierten reellen Kanten-Hilbertraumrealisierung, mit der dort dokumentierten Gewichtungsannahme; sie sind nicht als native Kernel-Sätze desselben Operators ausgegeben. Der Status von CL-267 bleibt unangetastet. Keine neue J-Definition und keine Änderung der Gewichte.

## 2. Die bestehende native Phase ist exakt die Quelle des Messapparats

In `ExistingComplex.lean` seien v = `(ffBufferRead g.node g.arity g.out).root`, $b=g.arity$, c₀ das erste Kind, f=succ b. Die tatsächlichen Portprojektionen sind $P=P_{v,b+2}$ und $Q=P_{v\cdot c_0,b+3}$ in tatsächlichen Arithmetiken. Der Portwinkel `ffRecordAngle` ist exakt die bereits definierte Größe `ofQ (ffGapAdjacent b)` (`port_angle`); `port_normalizer` benutzt die alte `ffFoilAdjacentNormalizer` ohne ein neues Normierungsprinzip. Der folgende Gleichheitsbeweis gilt auf dem vollen nativen Träger:

$$J_{\rm port}\,\mathcal R_{v\to p}x=\mathcal R_{v\to p}\,\texttt{ffFoilAdjacentJ}(v,b,c_0)x,$$

wobei $J_{\rm port}$ lediglich als Abkürzung für `omegaHaarSpectralComplex p (ffBufferRead ...) (ffRecordForeign ...) (ffFoilAdjacentNormalizer b)` verwendet wird, und $\mathcal R$ die vorhandene isometrische Rebasierung ist. Das ist `port_native_J_rebase`, kein neuer J-Operator.

`port_mouth_rebase` identifiziert den tatsächlichen Quellenmund `ffLateralOut p g zero` mit dem bereits vorhandenen Generator der Foil-Ebene, `r249Eta v b [c₀]`, nach Umankerung. `port_native_chart_rebase` identifiziert die vollständige bestehende Foil-Ebene mit der Winkelebene am Quellenmund. Auf dieser gilt `port_native_J_square`. Mit `port_native_transverse` wird auch das Vorzeichen der tatsächlichen Gedächtniskoordinate exakt bestimmt:

$$J_{\rm port}u=-r\,m,\qquad r=\texttt{ffFoilAdjacentNormalizer}(b),$$

mit $u$ der normierten Mundmode, $m=\texttt{ffRecordTransverse}$ (unnormiert). `port_native_rotor` liefert für den tatsächlichen Reflexionsschritt vor der lateralen Weiterleitung

$$R\Phi(x,y)=\Phi(\operatorname{Re}(\zeta(x+iy)),\operatorname{Im}(\zeta(x+iy))),\quad\zeta=\texttt{ffFoilAdjacentCoord}(b).$$

In der konkret geprüften binär-ternären Anordnung ist $\lambda=1/8$, $r=8/\sqrt7$ und $\zeta=-3/4+i\sqrt7/4$. Genau diese bereits produktiv verwendete Phase liegt CL-288 zugrunde, nicht eine nachträglich eingesetzte Vergleichsrotation. Der vollständige Messschritt enthält zusätzlich den Transport und die Schreiber. Die Portebene ist nicht als invariantes System unter dem vollständigen Schritt ausgewiesen.

Die vorherige `BornBridge.calibrated_phase_weight` verbindet die normierten CL-300-Registergewichte mit denselben CL-288-Phasengewichten. Der neue Anschluss zeigt nun auch **die Herkunft der Phase am tatsächlichen Port**. Dennoch ist die Einspeisung aufeinanderfolgender Phasenwerte in die kalibrierte Quellfamilie noch kein autonomer Vorgang; die Zähler benötigen die bisherigen Initialisierungsannahmen.

## 3. Direkte Anwendung des bestehenden globalen J₀ auf die Register

Die drei nativen Sätze `register_anchor_left`, `register_anchor_right`, `register_width` identifizieren die vollständigen Registerprojektionen exakt mit harmonischen Sektoren der tatsächlichen Breite sechs an den beiden ausgewählten Kindern. Der binäre Quellenort darf nicht mit der tatsächlichen Registerbreite verwechselt werden. Der vorhandene analytische Satz in Paper H `triple/LOCALITY.md` gilt daher **ohne neue Wahl einer komplexen Struktur** auf beiden Registern:

$$\|(I-P_i)J_0P_i\|\ge L_6:=\sqrt{55/216}\left(\frac12-\frac2{\sqrt{23}}\right)>0.$$

$L_6\simeq0.041868$. Das ist eine direkte Spezialisierung des vorhandenen Satzes (keine neue native Lean-Behauptung über die analytische Polarstruktur). Hier wird die Nichtkommutation der tatsächlichen globalen Struktur mit den tatsächlichen Ablesungen festgestellt, nicht bloß eine Nichtverträglichkeit einer hypothetischen Struktur mit zwei Operatoren. Über $[J_0,U]$ für den separaten geschützten Rundenschritt folgt daraus allein nichts. Insbesondere wird dieser nicht mit der globalen Gruppe $\exp(tK)$ gleichgesetzt.

## 4. Analytisch: der tatsächliche Quellenmund trennt die beiden Strukturen

Die Portstruktur und die global ausgezeichnete Struktur sind nicht ohne Prüfung als identisch zu behandeln. Für den binären Mund $u$ folgt sogar eine konkrete Trennung. Nach `port_mouth_rebase` und der bereits dokumentierten Kantenformel in Paper H `transport/MIX.md` §1 ist er, bis auf Orientierung, genau die normierte harmonische Fortsetzung der ersten beiden entgegengesetzten Kanten eines binären Sektors. Die amplitudenbezogene Definition `r249Table` liefert $(1,-1)$; ihre primären Kantendifferenzen sind $(-1/2,1/2)$.

Sei $v$ Mundanker. Die beiden lokalen Projektionen liegen im harmonischen ternären Sektor am selben v (die zweite beginnt an dessen Kind null). Somit $J_{\rm port}u\in\operatorname{ran}P_{v,3}$ und hat insbesondere keine Koordinate auf ausgeschlossenen Kindlabels $j\ge3$. Der vorhandene ausgeschlossene-Kind-Test in `LOCALITY.md` liefert dagegen für den **gleichen normierten Mund** $u$ mit $c=(w_0+w_1)/2=1/\sqrt8$:

$$\|(I-P_{v,3})J_0u\|\ge \sqrt{5/18}\left(\frac12-\frac1{\sqrt7}\right)>0.$$

Denn im dortigen Test ist die Normierung $\sqrt{\rho_2}$, die Abschätzung des positiven Koeffizienten $1/2-c/\sqrt{1-c^2}$, und die Summe der quadrierten Gewichte für $j\ge3$ beträgt $1-\rho_3^2=5/9$. Damit $J_0u\ne\pm J_{\rm port}u$. Die Untergrenze etwa 0.064318 ist analytisch, nicht empirisch. Das ist eine Gegenprüfung an einem konkreten Zustand der Messkonstruktion, kein neu gewähltes J.

## 5. Analytisch: sogar ein konkret gespeicherter CL-300-Zustand dient als Zeuge

Spezialisiere auf die geprüfte binär-ternäre Kopplung c=−3/4 und den vollkommen hellen linken Kanal b=0, a≠0. Normalisiere den fertigen Zustand $\psi$ nach der vierten Runde. Aus `ff_drp_source_calibrated_vectors`, `ffDRPStored` und `ffDRPRegisterPacket` besteht er auf der linken Seite aus den vier orthonormalen Modi $V_j,V_{j+1},V_{j+2},V_{j+3}$ mit Koeffizienten proportional zu $-ca,-ca,c^3a,c^3a$. Alle vier liegen in $P_A$. Entsprechend ist $\|P_A\psi\|^2=1$, und der Betrag des letzten Koeffizienten ist

$$|\beta|=\frac{|c|^3}{\sqrt G}=\frac9{\sqrt{674}},\qquad G=2c^2(1+c^4).$$

`ffBufferWord`/`p3jdSpineWord` setzen die vier Modenzentren auf die Kette mit wiederholtem erstem Kind innerhalb des Registersektors. Am tiefsten dieser vier Zentren vertausche die beiden ersten Kinder samt labeltreuer Fortsetzung. Die reale unitäre Involution $\Sigma$ erhält den Registersektor der Breite sechs und kommutiert mit dem bereits festgelegten Shift $S$ (weil $w_0=w_1$) und damit mit $K,H,J_0$ nach dem Polarargument aus `GLOBAL_TIME.md`. Die Projektionsabbildung $M_-=(I-\Sigma)/2$ kommutiert daher mit $P_A,J_0$. Dies ist eine Testsymmetrie, keine zusätzliche Wahl der physikalischen Dynamik.

Die drei älteren Moden haben in diesem tiefsten Teilbaum eine konstante gleichmäßige Fortsetzung und sind unter $\Sigma$ invariant (siehe `transport/MIX.md` §1). Für die vierte, deren Randamplitude $(1,-1/5,-1/5,-1/5,-1/5,-1/5)$ ist, hat die antisymmetrische Komponente die Randamplituden $(3/5,-3/5,0,0,0,0)$ und Normquadrat $\rho_6\,2(3/5)^2=3/5$. Somit ist $M_-\psi$ bis auf das Vorzeichen $\beta\sqrt{3/5}$ mal der normierten harmonischen Fortsetzung der ersten Zweikantenkontraste an diesem Zentrum. Der ausgeschlossene-Kind-Zeuge von `LOCALITY.md` für q=6 liegt auch außerhalb des vollständigen Registersektors (weil der ausgeschlossene Kindindex an einem tatsächlich zugelassenen Nachfahren auftritt). Er liefert

$$\|(I-P_A)J_0\psi\|\ge\|(I-P_A)J_0M_-\psi\|\ge\frac9{\sqrt{674}}\sqrt{3/5}\,L_6 =:\delta>0.$$

Folglich geben die beiden Zustände $\psi$ und $J_0\psi$ derselben Kurve der globalen komplexen Phase verschiedene native Ablesungen:

$$\|P_A\psi\|^2=1,\qquad\|P_AJ_0\psi\|^2\le1-\delta^2,$$

mit $\delta\simeq0.011243$, $\delta^2\simeq1.26398\cdot10^{-4}$. Dies ist eine Untergrenze unter der bisherigen Hilbertrealisierung und Gewichtungswahl, keine gemessene Zahl. Die reproduzierte Struktur ist genau der bereits existierende positive-Energie-J₀. Der analytische Satz verwendet das konkrete von CL-300 erzeugte Registerpaket; **nicht** gezeigt ist die Zugänglichkeit von $J_0\psi$ als separat autonom erzeugte kalibrierte Quelle/Endpräparation, oder eine Ablesung nach einem solchen realen Phaseneingriff. Ebenso keine Lösung der Ereignisbildung. Keine Aussage über beliebige physikalische Quantenzustände. Die analytische Folgerung bedarf unabhängiger Prüfung.

## 6. Status und Reproduktion

`ExistingComplex.lean`: elf öffentliche Sätze, Lean 4.35.0, Warnungen als Fehler, `leanchecker --verbose ExistingComplex`, Axiomabfragen für alle elf Sätze; nur `propext` und `Quot.sound` (die drei Registeranker-Sätze axiomfrei). Cache der unveränderten relevanten produktiven Imports aus `6e926761`, Quellen geprüft gegen f8363d53. Die globalen Folgerungen §§3–5 sind analytisch und keine Lean-Kernelsätze. §5 ist eine neue bedingte Gegenprüfung, noch nicht von Claude geprüft. Prüfen: insbesondere Kantenformel, Symmetrie am tiefsten Modenzentrum, Vorzeichen/Normierung und die Invarianz von $P_A$ unter dem labeltreuen Tausch; weder aus einer plausiblen physikalischen Deutung noch aus dem Kernel einen experimentellen Befund ableiten.

Die vorige allgemeine Rang-drei-Aussage bleibt als zusätzliche Strukturgrenze erhalten. Sie ersetzt nicht die hier direkt eingesetzten vorhandenen komplexen Strukturen. Der bestehende Paper-E-Messaufbau und CL-300 bleiben unverändert; dies ist eine Ergänzung auf dem separaten unversiegelten Forschungszweig, keine Integration oder Registrierung unter fremdem Namen.
