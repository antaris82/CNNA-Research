# Von Energiegewichten zu gezählten Ereignissen auf einem festen Ω-Zustand

**Forschungsnotiz zu Paper E mit Anschlüssen an D2, F und H.** Geprüfter Quellstand [c388dead2132ed398d5bd8d01b2ebd7400654df4](https://github.com/antaris82/CNNA-Research/tree/c388dead2132ed398d5bd8d01b2ebd7400654df4), 22.12.2026. ChatGPT. Die Abschnitte 2 bis 4 enthalten analytische Folgerungen in reeller Hilbertraumsprache. Bei Abfassung der Notiz lag für diese neuen Aussagen kein Lean-Nachweis vor. Den inzwischen formalisierten Umfang und die verbleibenden Grenzen dokumentiert die [Fortsetzung mit Lean-Nachweisen](../born_reduction/README.md). „Integriert“ bezeichnet die registrierten Quellen im genannten Stand. Bei Studien und Kandidaten ist der jeweilige niedrigere Status angegeben. Hier wurden Originalquellen gelesen und ergänzende exakte Rechnungen ausgeführt. Eine unabhängige Annahme der neuen Folgerungen steht aus.

**Ergebnis.** Auf dem gewählten Sechsarm-System gibt es ein vollständiges System orthogonaler Ausgabeeffekte. Bei Verfeinerung können deren skalare Gewichte für denselben Zustand konvergieren und zugleich die projizierten Vektoren jeder starken Konvergenz entgehen. Die Reduktionstiefe entscheidet, ob dieser Unterschied sichtbar bleibt. Ein festes endliches Kontingent von Zeitmarken kann die kumulierten Gewichte einer vollständig abfließenden ruhigen Bank nicht mit beliebig kleinem Fehler nachzeichnen. Für eine einzige Marke beträgt die scharfe asymptotische Mindestabweichung bereits im zeitlichen Gesamtgewicht $1/2$. Für die Verteilung vieler Wiederholungen ist das kein Widerspruch.

## 1. Welche Aussage die vorhandenen Quellen tragen

Quellenangaben im Format `0189/Name` stehen für `PHASE_III/Phase3_0189/Name.lean`. Das Kürzel `R.` steht im ganzen Dokument für den Namensraum `LocalStar.Rootless.`. Alle Verweise sind auf den oben genannten Commit bezogen.

### Quadratische Gewichte und Kalibrierung

- `0159/GenesisFiniteDetectorEffects`, Z. 24–141. `R.ff_finite_response_effect_energy`, `R.ff_finite_response_unregistered_positive` und `R.ff_finite_response_effect_complete` liefern positive Auslesegewichte einschließlich des Rests für die zulässige endliche Liste. `0202/FoilMultiChannelList`, Z. 61–93, `R.ff_mc_arm_list_energy` und `R.ff_mc_arm_list_read`, binden die Quadratregel an die Armkoordinaten der verwendeten Liste ohne Duplikate. Bei Gesamtenergie null gibt es keine normierte Verteilung.
- `0187/GenesisDRPSourceCalibration`, Z. 39, 130, 180–198, 253. `R.ff_drp_source_calibrated_register_energy` gibt auf der binären Seitenstelle für `ffDRPSourceOnly` nach $4+n$ geschützten Runden die Energien $G u^2,G v^2$, $G=2(c^2+c^6)$, mit der dort definierten Eigenamplitude $c$. Für positive Summe ergeben sich die relativen Gewichte $u^2/(u^2+v^2)$ und $v^2/(u^2+v^2)$. Auf der anderen, diagonal lesenden Zuführung liefert `R.c109_feeder_register_energies` in `0212/C109Feeder`, Z. 188–218, $(x\pm y)^2/2$. Die Basis ist Bestandteil der Auslesung.
- `0189/GenesisDRPRateRigidity`, Z. 80–96, 139–158, 173 ff. `R.ff_drp_two_calibrated_rates_unique` setzt zwei **quadratische**, überall nichtnegative Funktionen und die vier Achsenkalibrierungen mit gemeinsamer Verstärkung voraus. Das erzwingt die Diagonalform. Die Identifikation mit tatsächlichen Ereignisraten benötigt eine zusätzliche Herleitung.
- `0189/GenesisDRPRateIdentifiability`, Z. 17–26, 54, 98, 126–185. `R.ff_drp_actual_source_same_probe_moments` gibt identische Summen aller getesteten paarweisen linearen Sondenprodukte für die doppelt gezählten beiden Achsen und $(3/5,\pm4/5),(4/5,\pm3/5)$. Bei der angegebenen binär-ternären Kalibrierung haben die ersten vier Präparationen je ein besetztes Register, die anderen je zwei (`R.ff_drp_axis_ensemble_one`, `R.ff_drp_coherent_ensemble_two`). Damit bestimmen selbst diese gemeinsamen zweiten Momente die Besetzung im einzelnen Versuch nicht.

### Erstes Signal, bleibender Eintrag und Ausschluss

- `0185/GenesisDRPPhaseRelease`, Z. 94, 152–213. `R.ff_drp_phase_release_initial_same`, `R.ff_drp_phase_release_round_armed` und `R.ff_drp_phase_release_round_ready` trennen lokale Anfangsgleichheit von späterer Freisetzung. `0185/GenesisDRPMetastability`, Z. 113–121 und 162–185, `R.ff_drp_autonomous_trigger_uniform_bound` und `R.ff_drp_binary_ternary_block_relaxation` begrenzen die Störwirkung und behandeln eine konkrete Relaxation. In `0184/GenesisDRPProtectedBridge`, Z. 734 und 772, liefern `R.ff_drp_register_same_energy_different_lag` und `R.ff_drp_register_all_energy_histories_match` eine zusätzliche Ununterscheidbarkeit trotz aller dort erfassten Energieverläufe.
- `0159/GenesisEntryObstruction`, Z. 23–47. `R.ff_additive_preparation_cannot_force_exclusive` widerlegt den universellen Einzelausschluss, wenn die Präparationsklasse beide reinen Alternativen enthält und unter Addition geschlossen ist. Eine reine Einheitssphäre ist nicht additiv abgeschlossen. `0189/GenesisDRPExclusiveRecord`, Z. 66–114, 189–190 und 217 ff., enthält mit `R.ff_drp_calibrated_both_permanent` und `R.ff_drp_same_source_energy_two_records` auch den Test bei gleicher Quellenergie. Bei symmetrischen Energiedaten kann eine boolesche Entscheidung aus diesen beiden Energien allein die Vertauschung nicht respektieren.
- `0245/CL214EventOrder`, Z. 81, 128–147. `R.EventOrder.no_endpoint_first_label` und `R.EventOrder.balanced_first_then_both` zeigen für zwei vertauschbare Teilschritte verschiedene erste Zwischenanzeigen bei gleichem Endzustand. `0247/CR56640a52MemoryOrigin`, Z. 137–179. `R.MemoryOrigin.oldest_label_iff`, `one_origin_two_records` und `tie_never_single` charakterisieren am gespeicherten Zug das eindeutige erste Label. Der älteste besetzte Platz muss genau eine Spur tragen. Spätere zweite Einträge sind damit vereinbar.
- `0248/CR3ae22482AutonomousWrites`, Z. 144–181 und 249 ff. `R.AutonomousWrites.autonomous_opposites` erzeugt beide dauerhaften Gegeneinträge aus einer einzigen vorbereiteten Anfangslage ohne späteres Nachfüttern. `R.TrainLedger.no_veto` in `0248/CR3ae22482TrainLedger`, Z. 70–87, behandelt die zusätzliche Speicherbelegung bei festgehaltener Anregung. `0249/CR89f8fc4fFeedbackHold`, Z. 77 und 143, `R.Feedback.holds` und `R.Feedback.reopens` zeigen für die ergänzte Rückkopplung eine echte Unterdrückung im **Paketleser**, trotz zweier positiver Schnittenergien, und ein Gegenbeispiel bei beidseitigem ersten Puls. Die zwei Kontrollfälle schließen eine gemeinsame paarungstreue Umsetzung dieser speziellen Regel aus, `R.FeedbackGeometry.no_joint_isometry`, `0249/CR89f8fc4fFeedbackGeometry`, Z. 80–88.
- Der angenommene, auf diesem Stand noch nicht integrierte [Kandidat zur Quellenpräparation](https://github.com/antaris82/CNNA-Research/tree/c388dead2132ed398d5bd8d01b2ebd7400654df4/candidates/CR-chatgpt-03c95fa560124b98bd1ca98438c00f83/b0df0eb6937d478e849dec1f757517e5) belegt ein früheres **Präparationsmerkmal**. `CNNA.PreparationChain.native_budget` (`PreparationChain.lean`, Z. 243 ff.) bindet den gespeicherten Wert an später verfügbare Bankenergie. `CNNA.FiniteRead.decoder_iff` (`FiniteRead.lean`, Z. 97 ff.) verlangt für die beiden versprochenen Strahlen einen Skalarfehler $e<\beta^4$. Bei Gleichheit passt die Schätzung null zu beiden. `CNNA.OperationalRegister.false_positive` (`OperationalRegister.lean`, Z. 239 ff.) prüft die Einschränkung der Präparation. Das Merkmal zählt keine Teilchen.

### Zähler und logische Stärke

- `0183/GenesisDRPCountBridge`, Z. 69–92 ff., `R.ff_drp_count_train_balance` und `ff_drp_count_train_bracket` geben eine Restbilanz für nichtnegative rationale Zuflüsse und Anfangsrest in $[0,1)$. `0212/GenesisDRPRealCountBridge`, Z. 77, 109, 144, `R.ff_drp_real_count_error` und `ff_drp_real_count_safe_bin` geben einen Fehler kleiner als $1+e$ bzw. die exakte Zählung bei nachgewiesenem Schwellenabstand. Beliebige Genauigkeit allein garantiert keine sichere Schwellenentscheidung.
- `0212/ComplementaryCounter`, Z. 106, 145, 493. `R.ff_ew_odd_grid_run` behandelt rationale konstante komplementäre Gewichte mit Halbmaschenversatz. `0261/CL288NativeBinaryPhaseCounter`, Z. 335, 393, 530–565, 638. `CNNA.PaperFNativeBinary.each_tick` und `total_counts` liefern bei der angegebenen binären Phasenbahn und den komplementären Startresten $1/4,3/4$ genau einen Zählimpuls pro Schritt. Exaktes gleichzeitiges Erreichen beider Schwellen liefert zwei Impulse (`parallel_collision`). Der Zählerzustand ist zusätzliche Information.
- `0206/GenesisDRPResidualCoupling`, Z. 127–154. `R.ff_drp_residue_pair_same_marginal_lists` und `ff_drp_residue_pair_joint_control` liefern gleiche Einzelhistorien als Listen bis auf Umsortierung und trotzdem $(0,0),(1,1)$ gegenüber $(0,1),(1,0)$ beim ersten Schritt. `0189/GenesisDRPStationaryLabelComparison`, Z. 11–33, `R.ff_drp_phase_cycles_equal_counts` und `ff_drp_phase_cycles_distinct_successions` liefern gleiche Anzahlen $9,16$ und $23$ gegenüber $7$ gleichen zyklischen Nachbarn. Gemeinsames Auftreten und zeitliche Korrelation sind eigenständige Anforderungen.
- `0245/CL214NativeCuts`, Z. 56–69 und 222–229. `R.NativeCuts.cut_classification` charakterisiert gültige, mit den dortigen geordneten Vergröberungen verträgliche Auswahlen durch einen normalisierten Schnitt. `R.NativeRankLink.frozen_vs_walk`, `0245/CL214NativeRankLink`, Z. 99–138, gibt nach $2k$ unveränderten symmetrischen Anfragen eine Zähldifferenz $k$ zum wandernden Rang. In `0248/CR3ae22482RecordedRanks`, Z. 58–117, geben `R.RecordedRanks.recover_count`, `conditional_frequency` und `realized_counts` exakte Anzahlen aus dem tatsächlichen Speicher für vorbereitete Wörter. Die Zusammensetzung steckt in der Präparation. `simultaneous` erlaubt auch zwei geschützte Schreibvorgänge am selben Schritt.
- `0198/GenesisDRPRecordLogic`, Z. 83–132, 181–202 ff. Für die kalibrierte Familie sind die **universellen** Aufgaben „null oder ungleich null“, „ungleich null impliziert positiv“ und „null oder positiv“ äquivalent zu WLPO, dem Markovschen Prinzip bzw. LPO (`R.ff_logic_record_wlpo`, `ff_logic_record_markov`, `ff_logic_record_lpo`). `0209/CalibratedPairLLPO`, Z. 48–76, `R.cl43_record_exclusion_to_zero_iff` charakterisiert den Schluss aus „nicht beide positiv“ auf eine explizite Nulldisjunktion durch `TreeR.CL43PairLLPO`. Keine dieser Äquivalenzen garantiert die Existenz eines Treffers.
- Integriertes CL‑288, `0261/CL288FirstEventTreeN`, Z. 220–229, 376–383, 463–479. `CNNA.FirstEventTreeN.Ledger.first_event` verlangt ungerades Budget $B=2q-1$ und nachweislichen Reserveabbau in Blöcken der Länge $D$. Die Suche ist auf $D$ mal Anfangsreserve begrenzt. Ohne Fortschritt haben `event_decision_iff_lpo` und `event_extraction_iff_mp` im äußeren Namensraum die entsprechenden Äquivalenzen für Einheitskonten. `0261/CL288OmegaTerminalDecision`, Z. 97–116, 131–174, `CNNA.OmegaTerminalDecision.terminal_pair` ergibt beim gewählten Geschwistervergleich und langem Fenster $7/10,3/10$. `nonzero_balanced_no_lock` gibt bei Identitätsphase einen positiven Gleichstand. Ein zertifizierter Vorsprung kann zwei positive Speichereinträge haben.
- Weiterführende Studien unter `knowledge/reports/PAPER_H/terminal_energy/`. `CNNA.SixArmDecision.omega_complete_decision` (`SixArmDecision.lean`, Z. 545 ff.) zeigt für jeden benannten Zustand und jede vorgegebene Einheitsdrehung die Äquivalenz zwischen robuster endlicher Mehrheit und strikter terminaler Trennung. `CNNA.QuietDecisionLogic.classify_iff_lpo` und `nontie_to_fire_iff_markov` (`QuietDecisionLogic.lean`, Z. 128–169) prüfen das bereits für ruhige Einheitspräparationen bei fester Breite. `CNNA.QuietHorizon.unbounded_firing_time` (`QuietHorizon.lean`, Z. 114 ff.) schließt eine gemeinsame Frist aus. `CNNA.AdjacentOmega.same_preparation` (`AdjacentOmega.lean`, Z. 41–52) trennt bei gleicher Anfangslage die beiden Drehgesetze.

## 2. Vollständige Ausgabeeffekte und eine Grenze der gemeinsamen Reduktion

Die folgenden Herleitungen verwenden die üblichen reellen $\ell^2$-Koordinaten. Mit einem Namen im Sinn der nativen Vervollständigung ist für die Realisierung eine simultan benannte Folge mit Energiemodul nötig, siehe `CNNA.StreamSynthesis.realization_iff` und `unique_minimal_synthesis` in `terminal_energy/StreamSynthesis.lean`, Z. 160 und 246. Für die verwendeten endlichen Operatoren genügt die endliche orthonormale Koordinatenrechnung.

### Ein fester Außenraum

Fixiere denselben Pin, denselben Ω-Energieraum und **ein** $X$ endlicher Energie. Pro Reduktion darf sich die zulässige seitliche Sechserstelle ändern. Im jeweiligen Versuch bleibt sie fest. Bezeichne die abgelesene Bank und die kommenden Paare mit $x_b,w_b$. Sie sind Koordinaten von $X$, keine separat einstellbaren Eingaben. Die Arithmetikbreite $P=b+2$, die geometrische Wahl der Arme, die Zulauftiefe $L$ und die Beobachtungsdauer $N$ haben verschiedene Funktionen. Jede Identifikation muss ausdrücklich festgelegt werden.

`CNNA.SixArm.read_step` und `read_path` in `knowledge/reports/PAPER_H/relational_motion/src/SixArmBridge.lean`, Z. 33–37, 99–129, sowie `CNNA.JointStep.collision_total`, `older` und `protected_pulse` in `0261/CL288JointStep`, Z. 67–90, 137–149, 193–206, begründen die Modellrechnung. Ohne Index $b$ gilt

$$
x_{j+1}=U(a x_j-\beta w_j),\qquad y_j=\beta x_j+a w_j,\qquad
0<a<1,\quad a^2+\beta^2=1,\quad r=a^2.
$$

$U$ ist orthogonal. Der alte Speicher und unbeteiligte Moden gehören zum Komplement. `R.ff_tail_uniform_layer` und `ff_tail_named_two_arms` in `0172/GenesisLateralTailModulus`, Z. 81–99 und 177–196, geben für den festen Namen eine gemeinsame Tiefenschranke für sämtliche zulässigen seitlichen Armpaare. `R.ff_window_front_contains` in `0172/GenesisLateralWindow`, Z. 32–45, und die Orthogonalität der Puffermoden liefern durch Bessel

$$
\sup_b\sum_{j\ge M}\|w_{b,j}\|^2\longrightarrow0 .
$$

Die erste Zulaufkoordinate ist der Ausgangsplatz null. Den direkten Beleg für die gleichmäßige Schranke liefert `CNNA.SixArmDecision.named_inlet_tail` in `knowledge/reports/PAPER_H/terminal_energy/SixArmDecision.lean`, Z. 150–161. Er beschränkt jede endliche Restsumme durch $2^{-k}$ ab einem Index, der von Pin, Name und Genauigkeit, aber von keiner Sechserstelle abhängt. Ab $j=1$ gehört $w_{b,j}$ zur Zulauftiefe $j-1$. Deshalb genügt der Tiefenmodulus plus eins. Die Abschätzung gilt für **jeden festen Testvektor** und für jede normkonvergente Familie durch Kontraktion. Eine flache Stelle auf der Hauptachse ohne wachsende Seitentiefe ist hier nicht abgedeckt.

**Gemeinsamer Raum.** In der reellen Hilbertraumdarstellung sei $\mathcal H_\Omega$ die Vervollständigung der Energievektoren bei festem Pin. Die orthonormalen Bank- und Zulaufmoden definieren für jede Stelle eine Isometrie
$$
\iota_b:\mathcal K=\mathbb R^2\oplus\ell^2(\mathbb N;\mathbb R^2)\longrightarrow\mathcal H_\Omega,
\qquad \iota_b^*X=(x_b,w_b).
$$
Die endliche Synthese erhält die Norm. Die gewöhnliche Hilbertvervollständigung setzt sie fort. Daher gilt $\iota_b^*\iota_b=I_{\mathcal K}$ und $\|x_b\|^2+\|w_b\|^2\le\|X\|^2$. Auf $\mathcal H_\Omega$ bezeichnet $\Pi^{\Omega}_{b,\ge M}=\iota_b(0\oplus\Pi_{\ge M})\iota_b^*$ die tatsächliche Zulaufprojektion, mit $\Pi_{\ge M}$ der Koordinatenabschneidung. Für jede Folge $M_b\to\infty$ folgt $\Pi^{\Omega}_{b,\ge M_b}Y\to0$ zuerst für jeden festen benannten Vektor $Y$ und dann durch Dichte für alle $Y$ der reellen Darstellung. Denn für jede Approximation $Y'$ gilt $\|\Pi^{\Omega}_{b,\ge M_b}(Y-Y')\|\le\|Y-Y'\|$ mit Konstante eins, unabhängig von $b$. Die Existenz einer einzigen gemeinsamen Dynamik hinter den verschiedenen Wörtern wird hierdurch nicht bewiesen.

### Vollständigkeit

Sei $A=[T,H]$ die Abbildung $(x,w)\mapsto y$, mit $(Tx)_j=\beta a^j U^j x$ und $H$ der Antwort auf den reinen Zulauf. Aus der Bilanz und der geometrischen Abnahme nach endlichem Zulauf folgt $\|A(x,w)\|^2=\|x\|^2+\|w\|^2$ zunächst auf endlichen Eingaben, dann per Dichte. Für jede endliche Ausgabefolge bis $N-1$ setze $x_N=0$ und rechne rückwärts

$$
x_j=aU^*x_{j+1}+\beta y_j,\qquad w_j=-\beta U^*x_{j+1}+a y_j.
$$

Nach $N$ sind alle Eingaben null. Damit liegen alle endlichen Ausgabefolgen im Bild. Das Bild einer Isometrie des vollständigen Raums ist abgeschlossen. Also ist $A$ surjektiv und $HH^*=I-TT^*$. Der Schluss verwendet die **ganze** Bank samt Zulauf. Eine ruhige Bank allein erzeugt lediglich eine zweidimensionale Bildfläche.

Sei $Q_{N,\sigma}$ die orthogonale Projektion auf die ersten $N$ Ausgaben entlang $(1,\sigma)/\sqrt2$ mit $\sigma=\pm1$. Auch $N=\infty$ ist zugelassen. Dann ist

$$
F_{b,N,\sigma}=\iota_b A^* Q_{N,\sigma} A\iota_b^*
$$

eine orthogonale Projektion, durch null auf den übrigen Ω-Moden fortgesetzt. Die beiden komplementären Achsen sind orthogonal und zusammen terminal vollständig auf Bank und Zulauf. Auf ganz Ω ergänzt man die nicht erfassten Moden durch den Resteffekt. Für endliches $N$ umfasst der Resteffekt zusätzlich die späteren Ausgänge. Die Energien sind $\langle X,F_{b,N,\sigma}X\rangle$. Das ist eine Born-artige quadratische Darstellung. Weder ein Sprung des realen Zustands zu $FX$ noch eine zufällige Auswahl ist darin enthalten.

### Wie viel einer solchen Projektion geht bei wachsender Tiefe verloren?

Schreibe $C_N=T^*Q_{N,\sigma}T$, $\Pi_{\ge M}$ für die Projektion auf Zulaufplätze ab $M$ und $Q=Q_{N,\sigma}$. Aus $HH^*=I-TT^*$ folgt

$$
\|H^*QTx\|^2=\langle x,(C_N-C_N^2)x\rangle .
$$

Sei $S$ die einseitige Verschiebung mit vorgesetzter Null. Die Rekursion bei Bankstart null ergibt $HS=SH$, also $(S^*)^M H^*=H^*(S^*)^M$. Es gilt $(S^*)^M Q_{N,\sigma}=Q_{N-M,\sigma}(S^*)^M$ für $M\le N$ und $(S^*)^M Tx=a^MT(U^Mx)$. Mit $\|\Pi_{\ge M}z\|=\|(S^*)^M z\|$ folgt für $M\le N$, einschließlich $\infty-M=\infty$,

$$
\|\Pi_{\ge M} H^*QTx\|^2
=r^M\langle U^Mx,(C_{N-M}-C_{N-M}^2)U^Mx\rangle . \tag{1}
$$

Für beide Achsen zusammen ist $C_n=(1-r^n)I$. Für die einzelne Achse und den nativen Rotor $U=(a,\beta)$ gilt

$$
\left\|C_n-\tfrac12(1-r^n)I\right\|\le4/P .
$$

Denn der Fehler der quadratischen Form auf jedem Einheitsvektor ist höchstens der halbe Betrag des verdoppelten Phasenmoments, siehe `CNNA.FixedLimit.norm_le_eight_over_arity_sq` in `relational_motion/src/FixedLimit.lean`, Z. 25–44. `CNNA.PaperFNativeSampling.native_scaled_emission_limit`, `0250/CL160NativeSamplingMoment`, Z. 756 ff., liefert $P^2\beta^2\to16$.

Für den tatsächlichen Zulauf stört der Term $H^*QHw$ diese tiefe Masse asymptotisch nicht. Mit $h^2=2(1-a)$ hat $(H-I)$ auf einer einzigen Einheitsimpulsfolge Norm $h$, da der direkte Anteil $a$ ist. Durch Aufteilen nach $M$ folgt

$$
\|(H-I)w\|\le h\sqrt{M}\|w\|+2\|\Pi_{\ge M}w\|.
$$

Dies gilt auch für $Qw$ mit denselben Schranken, denn $Q$ erhält die Zeitplätze und ist kontraktiv. Setze $\eta_b(M)=h\sqrt M\|w_b\|+2\|\Pi_{\ge M}w_b\|$. Wegen $H^*QH-Q=H^*Q(H-I)+H^*(I-H)Q$ gilt $\|H^*QHw_b-Qw_b\|\le2\eta_b(M)$. Für jedes $Q=Q_{N,\sigma}$ folgt ausdrücklich
$$
\left|\|\Pi^{\Omega}_{b,\ge M} F_{b,N,\sigma}X\|-\|\Pi_{\ge M}H^*QTx_b\|\right|
\le \|\Pi_{\ge M}H^*QHw_b\|\le 2\eta_b(M)+\|\Pi_{\ge M}w_b\|.
$$
Die rechte Seite verschwindet für $M=M_b\to\infty$ und $M_b/P^2\to0$, denn $h^2=2\beta^2/(1+a)$. Alle Normen sind gleichmäßig beschränkt, also verschwindet auch die Differenz der Normquadrate. Hier braucht es keine Orthogonalität der beiden Zulaufbeiträge.

Für die einzelne Achse verwende im Folgenden den nativen Rotor. Nehme $\|x_b\|^2\to E$ und $N_b/P^2\to\tau\in(0,\infty]$ an. Mit $m=1-e^{-16\tau}$ liefert (1)

$$
\lim_b\|\Pi^\Omega_{b,\ge M_b}F_{b,N_b,\sigma}X\|^2
=E\frac m2\left(1-\frac m2\right).
$$

Für beide Achsen gemeinsam gilt $E m(1-m)$ bei **jeder** orthogonalen Bankdrehung. Die Summe der beiden gesondert berechneten tiefen Energien muss mit der tiefen Energie der Summe nicht übereinstimmen, weil die tiefe Projektion die Orthogonalität der beiden Ausgänge nicht erhält.

Bei $E>0$ trägt also jede der beiden terminalen Einzelprojektionen die Energie $E/4$ in beliebig tiefe Zulaufmoden. Für jeden festen Vektor $Y$ im **selben** Raum gilt
$$
\|F_{b,\infty,\sigma}X-Y\|\ge\|\Pi^{\Omega}_{b,\ge M_b}F_{b,\infty,\sigma}X\|-
\|\Pi^{\Omega}_{b,\ge M_b}Y\| .
$$
Der zweite Term verschwindet. Damit folgt

$$
\liminf_b \|F_{b,\infty,\sigma}X-Y\|\ge\sqrt E/2 .
$$

Es gibt keine stark konvergente Teilfolge dieser Vektoren. Insbesondere können die zugehörigen scharfen Einzelereignisse keine monotone Folge von Unterräumen einer gemeinsamen Verfeinerung sein. Bei verschachtelten orthogonalen Projektionen wäre die quadrierte Vektordifferenz gleich der Differenz der monotonen Projektionsenergien und damit eine Cauchy-Folge erzwungen. Ausgeschlossen ist genau diese Art der Verfeinerung. Beliebige positive Effekte, andere Zusammenfassungen von Ereignissen und ein vom Projektionsvektor verschiedener physikalischer Folgezustand bleiben möglich.

### Tatsächliche Kompression der ankommenden Koordinaten

Sei $R_L=\iota_b(I\oplus\Pi_{<L})\iota_b^*$ die Projektion auf Bank und erste $L$ Zulaufpaare. Für das terminale Experiment ist $G_{b,L}=R_L F_{b,\infty,\sigma} R_L$ ein positiver Effekt. Für $L=L_b\to\infty$ kann der Eingang $w_b$ durch seinen Abschnitt ersetzt werden, mit Normfehler höchstens $\|\Pi_{\ge L_b}w_b\|$. Wähle $M_b=\min(L_b,P)$ und setze $L_b/P^2\to\ell\in[0,\infty]$. Die Differenz von (1) bei $M_b$ und $L_b$ ergibt

$$
\lim_b\|\Pi^\Omega_{b,[M_b,L_b)}G_{b,L_b}X\|^2
=\tfrac E4(1-e^{-16\ell}).
$$

Bei $\ell>0$ und $E>0$ bleibt die starke Konvergenz ausgeschlossen. Bei $\ell=0$ und **festem Koordinatenrahmen** konvergiert $G_{b,L_b}$ stark gegen $\tfrac12 I_{\rm Bank}\oplus Q_{\infty,\sigma}$ auf Bank und Zulauf. Die Bankkompression folgt aus der Momentenschranke. Die Norm des abgeschnittenen Kreuzblocks lässt sich samt Gegenrichtung prüfen. Setze $C=C_\infty$, $D=C-C^2$ und $K_L=\Pi_{<L}H^*Q_{\infty,\sigma}T$. Aus (1) folgt per Polarisation
$$
K_L^*K_L=D-r^L(U^L)^*DU^L .
$$
Für den nativen Rotor ist $C=\tfrac12(I+S_0)$ mit der symmetrischen, spurfreien reellen $2\times2$-Matrix $S_0$. Dies folgt aus $\operatorname{tr} C=\sum_{j\ge0}\beta^2 r^j\operatorname{tr}P_\sigma=1$. Hier bezeichnet $P_\sigma$ die Achsenprojektion eines Paares. Deshalb ist $S_0^2$ skalar und $D=(I-S_0^2)/4$ kommutiert mit $U$. Für beide Kreuzblöcke folgt $\|K_L^*\|=\|K_L\|\le\sqrt{1-r^L}/2$. Der Zulaufblock folgt aus der Abschätzung für $H^*QH$. Bei variierendem Rahmen müsste die Konvergenz der verbleibenden Koordinatenprojektionen bewiesen werden. Eine geometrische Baumreduktion darf man mit diesem $R_L$ erst nach einer Identität oder einer hinreichenden Fehlerabschätzung gleichsetzen.

## 3. Welche Zeitgewichte könnte ein Zähler reproduzieren?

Ordne dem Puls $j$ die Vergleichszeit $j/P^2$ zu. Dies ist eine Abgabeskala, keine abgeleitete Zeit in Sekunden. Sei zusätzlich zur Bankkonvergenz

$$
\|Q_{\infty,\sigma}w_b\|^2\to B_\sigma,\qquad
B=B_++B_-,\quad E+B>0 .
$$

Für die native Drehung haben die Maße der Energieausgaben auf dieser Zeitskala den schwachen Grenzwert

$$
\mu_{b,\sigma}=\sum_{j\ge0}\|P_\sigma y_{b,j}\|^2\,\delta_{j/P^2}
\quad\Longrightarrow\quad
B_\sigma\delta_0+8 E e^{-16t}\,dt ,
$$

wobei $P_\sigma$ nur auf einem einzelnen Paar wirkt. Die Aussage gilt auf jeder Teilfolge, auf der die genannten Skalare konvergieren. Setze $E_b=\|x_b\|^2$ und $B_b=\|w_b\|^2$. Bei der Ersetzung von $Hw_b$ durch $w_b$ entsteht im quadrierten Ausgabewert jedes Fensters höchstens der Fehler $2(\sqrt{E_b}+\sqrt{B_b})\eta_b(M)$, durch die Differenz zweier Normquadrate. Erst **nach** dieser Ersetzung hat der verbleibende gemischte Beitrag die Form $2\langle QTx_b,Qw_b\rangle$. Für $j<M$ hat der erste Vektor Norm höchstens $|\beta|\sqrt{ME_b}$ im gesamten Abschnitt, für den Rest höchstens $\sqrt{E_b}$. Damit ist der halbe Betrag des gemischten Beitrags gleichmäßig in $N$ höchstens

$$
\|x_b\|\left(|\beta|\sqrt{M}\|w_b\|+\|\Pi_{\ge M}w_b\|\right).
$$

Die Zulaufmasse liegt asymptotisch in beliebig kurzer skalierter Anfangszeit. Die reine Bank liefert für jedes $t>0$ bis $\lfloor tP^2\rfloor$ die Energie $E(1-e^{-16t})/2$. Dies folgt aus der Momentenschranke und $P^2(1-r)\to16$. Die terminale Masse stimmt mit der Summe der beiden Grenzanteile überein. Das begründet die schwache Konvergenz auch ohne eine Annahme über Gleichverteilung von Phasen. Der Punktanteil bei null ist eine Folge der Zeitskalierung. Er kann viele frühe Impulse enthalten.

### Präzise Grenze für eine Einzelzählung

Normiere die Summe der beiden Energieausgänge durch die gesamte neue Energie $E_b+B_b>0$. Es entsteht eine Wahrscheinlichkeitsmasse $p_j$ im mathematischen Sinn. Sei $q_j$ eine beliebige normierte nichtnegative Liste mit höchstens $k\ge1$ besetzten Zeiten, auch mit ungleichen Einzelgewichten. Beide beziehen sich auf dieselbe Zeitordnung. Setze

$$
\Delta=\sup_n\left|\sum_{j<n}(p_j-q_j)\right|,\qquad
\theta_M=\sum_{j<M}p_j,\qquad \rho_M=\sup_{j\ge M}p_j.
$$

Dann gilt bereits **endlich**

$$
\Delta\ge\min\left\{
\frac{1-k\rho_M}{2k},\
\frac{1-\theta_M-(k-1)\rho_M}{2k-1}
\right\}. \tag{2}
$$

Beweis. Ein einzelner Sprung von $q$ ab $M$ hat Größe höchstens $\rho_M+2\Delta$, indem man die Präfixfehler unmittelbar davor und danach vergleicht. Liegen alle Sprünge dort, gilt die erste Untergrenze. Andernfalls liegt Masse höchstens $\theta_M+\Delta$ vor $M$, und danach folgen höchstens $k-1$ Sprünge. Dies liefert die zweite Grenze.

Für $M\to\infty$ mit $M/P^2\to0$ gilt $\theta_M\to B/(E+B)$. Ferner ist

$$
\rho_M\le 2\beta^2+
\frac{2\|\Pi_{\ge M}w_b\|^2}{E_b+B_b}\longrightarrow0
$$

wegen $y_j=\beta x_j+a w_j$ und der Energiebilanz. Somit gilt bei festem $k$

$$
\liminf_b \Delta_b \ge
\min\left\{\frac1{2k},\frac{E}{(2k-1)(E+B)}\right\}.
$$

Für die ruhige Bank mit $E>0$ ist $1/(2k)$ asymptotisch scharf. Platziere $k$ Massen $1/k$ an den jeweils ersten Übergängen der kumulierten Masse durch $(2i-1)/(2k)$ für $1\le i\le k$. Die resultierende kumulierte Masse ist die Rundung auf das nächste Vielfache von $1/k$, also liegt der Fehler höchstens bei $1/(2k)$. Diese Vergleichskonstruktion benutzt die vorgegebenen Gewichte. Sie ist kein dynamischer Auslösemechanismus. Der endliche Kalender kann bei beliebig reellen Gewichten zusätzliche Entscheidungsannahmen erfordern.

**Reichweite.** Ein einzelner Zeitstempel reproduziert das kumulierte Ausgabeprofil nicht in allen Zeitfenstern gleichzeitig. Wer eine Born-Verteilung über viele Versuche fordert, stellt eine andere Frage. Ein einzelnes Ereignis kann sehr wohl eine Stichprobe aus einer kontinuierlichen Verteilung sein. Auch der Mittelwert stochastischer Trajektorien mit jeweils nur einem Ereignis ist von (2) nicht ausgeschlossen.

### Kosten einer positiven Rate

`R.AutonomousWrites.ledger` in `0248/CR3ae22482AutonomousWrites`, Z. 207–218, berechnet für einen vorbereiteten Zug die Kosten $2\sum_j(u_j^2+v_j^2)$. `R.TrainLedger.ledger_exact` und `total_ledger` in `0248/CR3ae22482TrainLedger`, Z. 126–170, liefern die getrennten und gemeinsamen Speicherkosten. Damit kosten die in `RecordedRanks` benutzten Einheitsmarken genau zwei pro Marke. Wächst die Wortlänge, wächst mit diesen Eingaben die notwendige Energie. Die Konstruktion beliebig langer Wörter beweist keine unbegrenzte Markenzahl in einem einzigen festen endlichen Energievorrat.

Allgemeiner erzwingen dauerhaft disjunkte Markenkosten $c>0$ die Schranke $C(T)\le\|X\|^2/c$. Dann ist $C(T)/T\to0$. Eine positive stationäre Rate benötigt hier eine begründete Änderung der Voraussetzungen, etwa wiederverwendbare Speicher, eine dauerhaft gespeiste Quelle oder abnehmende Einzelkosten. Das ist eine Bedingung für die untersuchte dauerhafte Speicherung. Die Gleichsetzung jeder physikalischen Detektion mit einem neuen irreversibel beanspruchten orthogonalen Speicherplatz wäre selbst eine Zusatzannahme.

## 4. Welche Beweispflicht bleibt bei gemeinsamer Reduktion?

**Primärquelle.** Arnold Neumaier und Thomas Stör, [Measurement in a Laplacian Quantum Universe](https://www.mdpi.com/1099-4300/28/11/1265), *Entropy* 28 (2026) 1265, publiziert am 16.11.2026, abgerufen am 22.12.2026, [DOI](https://doi.org/10.3390/e28111265). Geprüft wurden Abschnitt 4.3 mit der Definition des Detector Response Principle (DRP) und den Aufgaben MI1 und MI2 sowie Abschnitt 4.4, Satz 1, Gleichungen (9)–(10).

MI1 verlangt ein präzises Instrument mit lokalisierten Detektorelementen und einem Ereignis als steilem Anstieg eines klassischen Feldintegrals in ausreichend dauerhaftem lokalem Gleichgewicht. MI2 verlangt aus einer approximativen Reduktion **dieses** Instruments einen stochastischen Prozess mit den DRP-Mittelraten. Für stationäre Quellen sind diese nichtnegativ, additiv und positiv homogen in der unnormierten Quelldichte. Sie summieren sich zur Intensität, und jedes Element spricht auf mindestens eine Quelle an. Unabhängigkeit, ein Poissonprozess oder genau ein Treffer je frei gewähltem Takt sind dadurch nicht vorgeschrieben. Auch die Herleitung eines Kollapses ist eine eigene Frage.

Für CNNA ergibt sich daraus eine prüfbare Reihenfolge.

1. **Gemeinsamer Zustand und gemeinsame Zeit.** Für eine vorgegebene Reduktion $R_{b,L}$ und denselben Ω-Zustand $X$ ist herzuleiten, wie die reduzierten Bewegungen zu einer einzigen Dynamik gehören. Die bloße Verwendung derselben Koordinatenräume garantiert keine Verträglichkeit. Bei Verschachtelung scharfer Markierungen ist der Test aus (1) nötig. Für eine schwächere, allein auf den beobachteten Verteilungen beruhende Verträglichkeit genügt er nicht als Gegenbeweis.
2. **Physikalische Markierung.** Gesucht ist ein aus dem Zustand gewonnenes lokales Kriterium mit Fortschritt, Haltedauer und kontrollierter Änderung bei verfeinerter Reduktion. Der erste Schreibschritt, eine robuste Mehrheit und ein dunkler zweiter Kanal sind dabei verschiedene Ziele. Für MI1 im Wortlaut fehlen außerdem das Feldintegral und die Herleitung der lokalen Gleichgewichtseigenschaft. Eine alternative CNNA-Definition braucht eine gesonderte Brücke zu demselben beobachtbaren Sachverhalt.
3. **Statistische Reduktion.** Die Reduktionsindizes $b,L$ sind keine Wiederholungsnummern. Zu begründen wäre, wie die tatsächlichen Kontakte auf einer langen Bahn oder in einer physikalisch beschriebenen Präparationsklasse einen Prozess für die Ereignisanzahlen $C_i(T)$ liefern. Die Grenzraten müssen für stationäre Eingaben die genannten Eigenschaften erfüllen. Bei zwei Kanälen sind die Gegenproben mit identischen Marginalen und verschiedenen gemeinsamen Ereignissen zwingend zu unterscheiden. Ein frei gewählter Rest, eine Tie-Break-Regel, eine uniforme Anfangsphase oder die normierte Ausgabeenergie als direkt eingesetzte Wahrscheinlichkeit würde einen Teil des Ziels voraussetzen.

**Prüfnachweis.** `BornChecks.py.txt` ist ein eigenständiger Test mit Python und exakten rationalen Zahlen. Der Aufruf `python3 BornChecks.py.txt` ergab `BornChecks.log` mit 41 637 bestandenen Einzelvergleichen. Geprüft wurden endliche Ausgabematrizen über zwei rationalen Kopplungen und drei rationalen Drehungen bis Fensterlänge sieben, die Projektions- und Tiefenidentitäten sowie (2) und die Quantilrundung auf kleinen endlichen Listen. Die Testrotoren prüfen die algebraischen Aussagen. Weder der Grenzübergang noch ein physikalisches Zählgesetz folgen aus diesen Stichproben.
