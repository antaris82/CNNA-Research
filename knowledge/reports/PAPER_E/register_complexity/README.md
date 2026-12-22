# Paper E · Komplexitätsgrenze und konstruktive Zählbrücke des Registerapparats

**22.12.2026 · Autorenstudie, unversiegelt, nicht produktiv, nicht unabhängig geprüft.**

Basis: `f8363d532d6ba5361326a4e52cc1867608aeac04` (Vorschlag CL-300, seinerseits auf `638c76a1`). Keine Änderung an der unabhängig geprüften Registerstudie, kein Katalogereignis, keine neue Reservierung. Die beiden neuen Ergebnisse hängen an den produktiven Operatoren, nicht an einer Ersatzrekursion. Die wissenschaftliche Unterscheidung zwischen Modenfluss, Zählprozess und Detektorereignis bleibt bestehen.

**Korrektur/Ergänzung:** [Vorhandene komplexe Strukturen am konkreten Messaufbau](existing_complex/EXISTING_COMPLEX.md) ist jetzt die vorrangige Untersuchung zur tatsächlichen CNNA-Komplexstruktur. Sie bindet den Quellenport an die produktive Foil-Struktur und wendet die bereits analytisch gewonnene globale Polarstruktur auf die genauen Register sowie einen konkret gespeicherten Zustand an. Der generische Rangbeweis unten ist eine zusätzliche Grenze, keine Rekonstruktion des vorhandenen J.

## 1. Was neu ist

| Behauptung | Erkenntnisstatus |
|---|---|
| Ein vollständiger geschützter Rundenschritt hat von außerhalb jedes der beiden Register in das Register hinein einen exakt dreidimensionalen reellen Übertragungsraum. | `Transfer`, `Writer`, `Range`: Lean, einschließlich beliebiger Anfangszustände außerhalb des betreffenden Registers. |
| Keine reell-lineare komplexe Struktur mit Quadrat −I kann zugleich mit diesem vollständigen Rundenschritt und auch nur einer der beiden nativen Registerprojektionen kommutieren. | `NoComplex.no_complex_round_and_cut`: Lean. Keine Orthogonalität oder Stetigkeit von J vorausgesetzt. |
| Tatsächliche normierte Registerenergien der CL-300-Quellenfamilie lassen sich exakt an die beiden konstruktiven, phasenabhängigen Zählgewichte aus CL-288 binden. | `BornBridge.calibrated_phase_weight`: Lean als divisionsfreie Identität. |
| Zählbilanz, Kollisionfreiheit und genau ein Zählimpuls pro Tick bei den genannten Anfangsresten. | Bestehende produktive Sätze CL-91 bzw. CL-288; nicht neu bewiesen. |
| Quantitative Kommutatorschranke, phasengemittelte Ablesung, zeitaufgelöste Gewichte und endliche Frequenzschranken. | Analytische Folgerungen in Abschnitt 4–6, noch nicht in Lean formalisiert. |
| Autonome Quellfolge, native Detektorverstärkung, physikalische Herkunft der korrelierten Zählerreste, echte Einzelereignisse, Trigger-/Koinzidenzstatistik. | Offen. |

## 2. Tatsächlicher Operator und vollständiger Übertragungssatz

Die Trägermenge ist die benannte reelle Ω-Haar-Energievervollständigung `OmegaHaarNamedEnergyCompletion p`, Skalare `TreeR QStar`, Bilinearform `omegaHaarCompletion_pair`. Sei `g : FFLateralSite` binär (`g.arity = TreeN.zero`), `f : TreeN` beliebig, `b : Bool` die ausgewählte Registerseite. Wir schreiben in konventioneller reeller Hilbertraumnotation

- P = `omegaHaarCompletion_reminimize p (ffDRPRegisterCut g b)`;
- D = `ffDRPRecordAdvance p g f`;
- W = `ffDRPWriteRegisters p g`;
- U = `ffDRPProtectedRound p g f` = D² W;
- V_j = `ffDRPRegisterMode p g b j`, Y_j = `ffDRPRegisterInMode p g b j`;
- Q = `ffDRPPacket p g 0 b`, K_j = V_j + V_{j+1} (`ffDRPRegisterPacket`).

V_j und Y_j sind jeweils orthonormal, Q ist orthogonal zu den Y_j und zur Registerregion, K_j hat Normquadrat 2. Q hat ebenfalls Normquadrat 2. Die Komplementärseite und der gemischte Antwortschritt werden im Beweis nicht weggelassen: `lateral_split`, `mixed_fixes_read`, `mixed_fixes_in` und `advance_cut` kontrollieren deren Beiträge.

Für beliebiges x gilt

$$P D x = D P x + \langle Y_0,x\rangle V_0,$$
$$P D^2 x = D^2 P x + \langle Y_0,x\rangle V_1 + \langle Y_1,x\rangle V_0.$$

Dies nutzt die tatsächliche Registerverschiebung und den Eintritt aus der zugehörigen Einlaufregion. `writer_inlet` beweist, dass der Schreiber die Einlaufkoordinaten nicht verändert; `writer_cut` beweist für Px=0

$$P W x = \tfrac12\langle Q,x\rangle K_0.$$

Einsetzen liefert (`protected_cut_dark`)

$$\boxed{P U x = \tfrac12\langle Q,x\rangle K_2 + \langle Y_0,x\rangle V_1 + \langle Y_1,x\rangle V_0\quad (Px=0).}$$

Die drei Eingangsvektoren Q,Y_0,Y_1 und die drei Ausgangsvektoren K_2,V_1,V_0 sind in jedem Tripel paarweise orthogonal. Der Eingangsvektor aQ+tY_0+uY_1 ist registerdunkel und wird auf aK_2+tV_1+uV_0 abgebildet. Die drei Koeffizienten sind am Ausgang durch Paarung eindeutig zurücklesbar. `image_iff` und `out_triple_injective` beweisen die exakte Bildbeschreibung und Eindeutigkeit. Deshalb hat T = P U (I−P) reellen Rang exakt drei, nicht nur mindestens drei. Die Übertragung ist eine partielle Isometrie: nach Normierung Q und K_2 durch √2 werden drei orthonormale Eingangsvektoren auf drei orthonormale Ausgangsvektoren abgebildet, und T verschwindet auf dem orthogonalen Komplement ihres Eingangsraums.

Die Aussage gilt für die komplette native Runde (inklusive beide Register, Vorschübe, Quelle/Gedächtnis) und für beliebige x, nicht nur für die kalibrierte Pulsfamilie. Anders als bei den Energieidentitäten ist keine Quellenkalibrierung, kein `hf : PathLE g.arity f` und kein nichtverschwindender Kalibriergewinn notwendig. Sie betrifft genau die definierten regionalen Schnitte und die native Rundentaktung; andere Schnitte, eine andere grobe Zeitschrittbildung oder eingeschränkte erreichbare Zustandsräume sind gesondert zu prüfen.

## 3. Komplexe Struktur

Annahme J: reell-linear, J0=0, J²=−I, JP=PJ, JU=UJ. Dann JT=TJ. Insbesondere bleibt das dreidimensionale Bild von T invariant. `image_stable` beweist dies ohne Wahlaxiom. `triple_map` stellt die eingeschränkte Abbildung als reelle 3×3-Koeffizientenmatrix M dar. Nach `out_triple_injective` folgt M²=−I₃. Die native Determinantenmultiplikativität `LocalStar.Zorn.det3_mul` liefert (det M)²=−1, im geordneten reellen Körper unmöglich. `no_complex_round_and_cut` formalisiert den gesamten Widerspruch.

Der ältere Satz `Phase3_0173.GenesisComplexCutObstruction.ff_complex_no_cut_transport` betrifft den bloßen lateralen Transport und dessen Rang-eins-Schnitt. Der neue Satz betrifft den vollständigen Messrundenoperator und einen tatsächlichen Registerschnitt. Ein einzelner Schnitt genügt, unabhängig von der Wahl der anderen Seite. Das ist keine Folgerung allein aus dem Endzustand oder der Symmetrie zweier speziell präparierter Eingänge.

**Bedeutung und Grenze:** Eine mögliche global ausgezeichnete komplexe Struktur des nativen Trägers (etwa aus einem anderen Generator bzw. aus ausgewählten nativen projektiven Daten) kann nicht zugleich den hier verwendeten vollen Rundenschritt und die native regionale Ablesung komplex-linear machen. Die Existenz einer zu U kommutierenden komplexen Struktur allein oder eines positiven Hamiltonoperators für U allein wird weder behauptet noch ausgeschlossen. Wir identifizieren keine bislang separat gewonnene komplexe Struktur unbesehen mit einer Struktur des Messapparats. Das Resultat ist kein No-Go gegen komplexe QM schlechthin: Auf H_R⊕H_R lassen sich U und P diagonal verdoppeln und mit J(x,y)=(−y,x) komplexifizieren. Auch andere Kodierungen oder effektive Observablen bleiben möglich. Die Verdopplung ist eine Darstellungsmöglichkeit, keine hergeleitete physikalische Verdopplung und kein Minimalitätssatz. Standard-QM kann die terminalen Gewichte darstellen. Unser Satz betrifft die gleichzeitige Erhaltung von Träger, Operator und nativer regionaler Ablesung.

## 4. Quantitative analytische Erweiterung (noch nicht formalisiert)

Im gewöhnlichen reellen Hilbertraum sei J eine orthogonale komplexe Struktur. E=ran T ist dreidimensional. Die Kompression P_E J|_E ist reell schiefsymmetrisch, also singulär. Es existiert y∈E, ||y||=1, mit Jy⊥E. Die partielle Isometrie T besitzt ein Urbild x mit ||x||=1, Tx=y. Daher

$$\|[J,T]x\|^2=\|Jy-TJx\|^2=1+\|TJx\|^2\ge1.$$

Mit T=PU(I−P), ||U||=1 und der Kommutator-Produktregel folgt

$$\boxed{2\|[J,P]\|+\|[J,U]\|\ge1.}$$

Somit ist unter JU=UJ die Abweichung der nativen Ablesung von komplexer Linearität mindestens 1/2 in Operatornorm; unter JP=PJ die Dynamikabweichung mindestens 1. Die Schranken betreffen alle normierten Zustände des vollen Trägers, nicht notwendig den erreichbaren kalibrierten Quellspan. Die Hilbertraum-Interpretation (Operatornorm und unitäre Normierung) ist explizite Voraussetzung dieser analytischen Folgerung.

Als einfache mögliche effektive Ablesung kann man P mit J*PJ mitteln: A=(P+J*PJ)/2. A ist eine positive komplex-lineare Kontraktion, aber unter JU=UJ keineswegs projektiv, denn A−A²=(P−J*PJ)²/4, also ||A−A²||≥1/16. Für eine beliebige phaseninvariante Ablesefunktion w auf Einheitsvektoren gilt wegen w(Jx)=w(x), dass ihre maximale Abweichung von ⟨x,Px⟩ mindestens ||P−J*PJ||/2≥1/4 beträgt (unter JU=UJ). Diese Konstruktion ist eine mathematische Vergleichsoperation; ein physikalisches Mittelungsgesetz oder die Erreichbarkeit der maximierenden Zustände ist nicht gezeigt. Die Konstanten sind unter den genannten Prämissen Untergrenzen, nicht als optimal bewiesen.

## 5. Konstruktive Born-Gewichte und Anschluss an CL-288

Die produktiven Sätze `Phase3_0187.GenesisDRPSourceCalibration`, `Phase3_0189.GenesisDRPExclusiveRecord` und `Phase3_0193.GenesisDRPRecordPullback` liefern für die kalibrierte Quelle X(a,b), das tatsächliche U und beide Schnitte ab Runde 4:

$$E_A=Ga^2,\quad E_B=Gb^2,\quad E(X)=G(a^2+b^2),\quad G=2c^2(1+c^4).$$

Die zurücktransportierten regionalen Projektionen (über die native inverse Entwicklung) trennen die beiden Quellachsen, sind auf diesem Quellspan orthogonal und vollständig. Die Messbasis wird damit aus der konkreten Dynamik und den tatsächlichen regionalen Ablesungen rekonstruiert, nicht zusätzlich als abstrakte Projektorbasis für die Quelle gewählt. Die Anordnung ebenso wie die kalibrierte Quelle sind weiterhin spezifiziert, nicht autonom als natürlicher Messapparat abgeleitet. Der Gewinn G muss für Quotienten ungleich null sein (z.B. c=−3/4 im konkreten Durchlauf). Auf dem Quellspan sind die normierten Gewichte dieselben wie bei einer reellen projektiven Zweikanalmessung. Das ist noch keine Wahrscheinlichkeitsinterpretation.

**Neuer formaler Anschluss.** `Phase3_0261.CL288NativeBinaryPhaseCounter` prüft den tatsächlichen binären Phasenumlauf z_k=x_k+i y_k=(−3/4+i√7/4)^k und seine reellen Komponenten. In CL-288 ist die Phase an eine konkrete Ω-Antwortiteration gebunden (`phase_actual_read`); die beiden Zähleingaben sind w_A(k)=1/2+x_k y_k, w_B(k)=1−w_A(k). Dort liegen die entsprechenden Registerenergien ursprünglich am vorgeschriebenen C109-Zuführer.

`BornBridge.calibrated_phase_weight` wählt für die **CL-300-Quelle** explizit a_k=x_k+y_k, b_k=x_k−y_k. Mit G wie oben, binärer Stelle, `PathLE g.arity f` und beliebigen Nachlaufhorizonten n beweist Lean divisionsfrei:

$$E(X_k)=2G,\qquad E_A(4+n;X_k)=E(X_k)w_A(k),\qquad E_B(4+n;X_k)=E(X_k)w_B(k).$$

Die Gleichungen benutzen direkt `ffDRPSourceOnly`, `ffDRPRecordE` und die tatsächlichen Gewichtsdefinitionen von CL-288. Der Index k der Phasenfolge ist vom Nachlauf n der Messrunde getrennt. Es wird keine automatische Zuordnung der Phase zur Präparation behauptet: Die Abbildung (x_k,y_k)↦(a_k,b_k) ist eine vorgeschriebene Kalibrierung. Die Identität gilt auch bei verschwindendem G; die normierten Gewichte nur bei G≠0. Der Anschluss an vorhandene Zählsätze ist exakt, aber ein physikalischer bzw. nativer Rückkopplungsprozess ist nicht enthalten.

CL-288 (`run_ledger`, `next_threshold_noncollision`, `each_tick`, `total_counts`, `left_residue_strict`) beweist in der exakten konstruktiven Arithmetik für Startrest r_A(0)∈{1/4,3/4}, r_B(0)=1−r_A(0) und komplementäre Gewichte die Rekursion

$$d_i(k)=\lfloor r_i(k)+w_i(k)\rfloor,\quad r_i(k+1)=r_i(k)+w_i(k)-d_i(k).$$

Die Schwellenkollision ist für die genannte Phasenfolge ausgeschlossen, d_A(k)+d_B(k)=1 für jeden Tick des Zählmodells, 0<r_i(k)<1. Die Bilanz N_i(N)=Σ_{k<N}w_i(k)+r_i(0)−r_i(N) liefert analytisch

$$\left|N_i(N)-\sum_{k<N}w_i(k)\right|<1.$$

Keine allgemeine Entscheidbarkeit beliebiger reeller Schwellen wird angenommen. Die Zähler benutzen die spezielle Arithmetik Q(√7); die Seed-Korrelation und die Gewichtseinspeisung sind Voraussetzungen. CL-91 (`ff_ew_odd_grid_run`,`ff_ew_run_ledger`) liefert analog bei festem rationalem w_A=m/q, w_B=1−m/q und komplementären Anfangsresten (j+1/2)/q bzw. 1−(j+1/2)/q Kollisionsfreiheit und |N_A(N)/N−m/q|<1/N für N>0. Die Quellengewichte E_A/E(X)=a²/(a²+b²) lassen sich für rationale Zielgewichte mittels konstruktiver Quadratwurzeln entsprechend wählen; diese Rekonfiguration ist keine autonome Präparation. Für die rotierende CL-288-Folge ist Σ x_k y_k = (1/2) Im Σ z_k²; geometrische Summe ergibt |Σ x_k y_k|≤2/√7, also |N_A(N)−N/2|<1+2/√7. Das ist eine deterministische Frequenzbilanz für genau dieses Protokoll, keine Stochastik und kein universeller Born-Nachweis für alle Quantenzustände.

Das Gewicht und die Zählausgabe sind nun durch eine explizite, exakte mathematische Brücke verbunden. Die offene physikalische Frage ist die Entstehung der Zählerreste, der autonom generierten Präparationsfolge und der Übernahme der aus der Registerdynamik resultierenden Gewichte durch native, örtliche Detektorelemente. Der Zählimpuls ist noch kein MI1-Ereignis. Die komplementäre Initialisierung ist insbesondere beim Nachweis physikalischer Antikoinzidenz keine abgeleitete Korrelation; eine bedingte Statistik auf einen tatsächlichen dritten Trigger fehlt.

## 6. Zusätzliche zeitaufgelöste Struktur (analytisch)

CL-300 `FullLedger.ledger_support` und `finite_ledger` bestimmen getrennt zwei gespeicherte Pakete pro Seite. Am Horizont 4+n befinden sie sich in den Altern n und n+1, die Beiträge auf A haben Koeffizienten −ca und c³a (auf B entsprechend entgegengesetzte Orientierung und b). Bei G≠0 und a²+b²>0 ergeben sich normierte zeit-/kanalaufgelöste Gewichte mit Produktstruktur

$$w_{i,\mathrm{früh}}=\frac{c^4}{1+c^4}w_i,\qquad w_{i,\mathrm{spät}}=\frac1{1+c^4}w_i.$$

Für c=−3/4 sind die Zeitfaktoren 81/337 und 256/337; ihre Summe ist eins. Diese sind aus den nativen Amplituden und Paketnormen abgeleitet, nicht als Wahrscheinlichkeiten eingesetzt. Bei veränderter Geometrie kann derselbe normierte Endwert bei anderem Zeitprofil entstehen. In der üblichen QM lässt sich das als verfeinerte POVM auf dem Quellspan abbilden; die Besonderheit ist die explizite dynamische Herleitung, nicht die Unmöglichkeit einer solchen Beschreibung. Eine Empirie oder Identifikation dieser diskreten Speicherzeiten mit tatsächlichen Detektorzeiten wird nicht beansprucht.

## 7. Gegenprüfauftrag

1. Prüfe `advance_cut`, `advance_twice_cut`, `writer_cut` und `protected_cut_dark` am ursprünglichen Ω-Operator; beachte die beiden anderen Einflüsse (zweites Register und gemischter Antwortschritt). Prüfe vollständige Bildbeschreibung und unabhängige Koordinaten, nicht nur drei Ausgabebeispiele.
2. Prüfe den nativen Determinantenbeweis: Invarianz des Bildes, Zeilen-/Spaltenkonvention von `lc3` und `det3_mul`, Widerspruch zum geordneten Skalarbereich. Konstruierbarkeit der beiden axiomatischen Voraussetzungen (J²=−I und gemeinsame Kommutation) wird nicht behauptet.
3. Prüfe die aus dem Rangbeweis analytisch abgeleitete Normschranke, insbesondere partielle Isometrie und die Unterscheidung voller Träger/erreichbarer Zustände. Prüfe die effektive gemittelte Ablesung und ihre Geltungsgrenzen.
4. Prüfe den Anschluss an CL-288 über echte `ffDRPRecordE`/`ffDRPSourceOnly`, die Quelle mit 2G Normgewicht und die Indextrennung k,n. Prüfe, dass keine Zählerekursion als native Detektordynamik ausgegeben wird. Prüfe analytische Bilanzschranken einschließlich Randfälle w_i=0 oder 1, G=0 und Startreste.
5. Prüfe, ob die native Taktung und Region physikalisch ausreichend begründet sind oder ob die komplexe Beschreibbarkeit auf einem anderen zugänglichen Zustandsraum wiederkehrt. Prüfe keine physikalischen Geltungsansprüche allein anhand der Lean-Korrektheit.

## 8. Reproduktion und Status

Je nach Arbeitskopie zunächst die produktiven Importmodule mit dem Projekt-Build erzeugen (einschließlich `Phase3_0261.CL288NativeBinaryPhaseCounter`). Dann im Studienverzeichnis die fünf Module in der Reihenfolge Transfer, Writer, Range, NoComplex, BornBridge mit `lake env lean` bzw. Lean und entsprechendem `LEAN_PATH` in ein getrenntes Ausgabeverzeichnis übersetzen, `-DwarningAsError=true` verwenden; danach jedes Modul separat mit `leanchecker --verbose` prüfen. `evidence` enthält die tatsächlichen Autorenprüfungen. Der vorhandene produktive Importcache stammte aus `6e926761`; bis `f8363d53` war außer dem Exportaggregator kein bestehender Lean-Quelltext verändert. Für CL-288 und fehlende Imports wurde aus dem exakten Basisquellstand nachgebaut. Kein neuer kompletter `lake build` des kanonischen Repositories, keine Integration. Die Prüfungen sind nicht die unabhängige Prüfung von Claude. Die CL-300-Studie bleibt unverändert und ihre vorherige Prüfung gilt weiterhin nur für sie.
