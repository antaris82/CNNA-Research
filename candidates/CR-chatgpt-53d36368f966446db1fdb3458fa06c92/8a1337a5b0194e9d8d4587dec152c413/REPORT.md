# Mitbewegte Markierung und Helizitätstest am beidseitigen Speicherorbit

## Statement and scope

Paper H, CR-chatgpt-53d36368f966446db1fdb3458fa06c92. Reservierung 8a1337a5b0194e9d8d4587dec152c413 veröffentlicht in c39a18add1b3fc4f07d6824b50040ad512576c31. Beweisbasis 72acb82167e0610a2832a4479990eee112cba0b1. Lean 4.35.0. [README.md](README.md) entwickelt die Formeln und den Bezug zum Überlappungsdefekt.

Für alle Pins $p$, vorhandenen `CNNA.PaperFO6Concurrent.Ports` $c$, endlichen Koeffizientenparameter $b$ und $t$ mit $(1+a^2)t=1$ untersuchen wir die beiden tatsächlichen Produkte `CNNA.MemoryLaw.drive p c b t weak` auf `OmegaHaarNamedEnergyCompletion p`. Dabei ist $a=\mathrm{cl104A}(b)$. Das Bool-Argument bezeichnet die konstante oder wechselnde Regel. Weder der Anker noch die Wahl der Regel oder der ersten Richtung sind Resultate dieser Rechnung. Komplexifizierung als Paar reeller Zustände und Wahl der Orientierung der Karte sind explizite Vergleichsschritte.

`CNNA.HelicityTest.marked_comparison` gibt zu jeder Markierung ein unterscheidbares Paar echter Schleifen, die Verträglichkeit mit dem vorhandenen Nullschirm und beide Übertragungen auf die Impulse. Für jede Einheitsphase und jede positive Fehlerschranke existiert eine gemeinsame Länge für beide Charaktere. Die Zeiteigenrelation ist approximativ, die Rotationseigenrelation auf den Paketen exakt. Keine solche Belegung positiver Energie hat beide reellen Komponenten in tatsächlichen Markierungen. `CNNA.ContactSupport.contact_loop` entscheidet die direkte Realisierbarkeit an jedem markierten Vektor. `CNNA.ScalarMirror.no_selection` entscheidet die einseitige Auslöschung spiegelbildlicher Pakete durch starke Grenzwerte skalarer Zeitfilter. Das löst die Obstruktionsalternative im angegebenen Geltungsbereich.

## Reuse and dependencies

Der [Elternversuch](../../CR-chatgpt-5901637b8ed94da7a1434711531bd455/611702e66c2d4af786901d9906e34d9f/REPORT.md) ist durch den Manifestwert 0536bf6eab1f9643656475972a2915039bbd67146a781d15504fd781e74f6e92 gebunden. Die Einreichung setzt keine unabhängige Freigabe dieses Versuchs voraus. [support.tsv](support.tsv) bindet in Ladereihenfolge 44 unveränderte Vorarbeiten und alle 16 Dateien des Elternversuchs. Der Lake-Aufruf in [build.log](build.log) nennt die Produktionsimporte. Keine Eingriffe in Quellen, Registry oder Interpretation des Elternsatzes.

- CL-104 und CL-160 liefern den Ausgangsmechanismus und die regionalen Energietests. P170 liefert die Vorfahrenperspektive, P176 die markierte Holonomie. CL-213 betrifft das größere Programm zur autonomen Dynamik. Hier wird der konkrete diskrete Schritt untersucht. Der Generator einer schiefadjungierten Summe ist keine Voraussetzung.
- CR-chatgpt-270e0dabaf3343189b965a90434166f6 und CR-chatgpt-bb48f6c0df6341458ceeb12d5ab2407f liefern die Vorarbeiten zu `PairedRadiation.write`, `LoopCharacters.distinguished_characters`, `LoopScreenBridge.implements_match`, `FeedbackLaw.orders`, `OrbitRigidity.defect` und `PairSpectrum`. Der Schirmvergleich verwendet eine Lorentz-Realisierung bei gegebenem Rahmen. CL-204 und CL-205 sowie der globale Schirmtest bleiben für die weitergehende Spin- und Lorentzinterpretation relevant.
- `MemoryLaw.forced_projection` behält seine Hypothesen über Einheitsbahn ab $U$, stationäre Paarungen und alle verzögerten Ausgaben. `MemoryLaw.finite_horizon` liefert zu jeder Zeit bis zur Stufengrenze die exakten Bilder beider Starts durch endliche R181-Ausdrücke. Beide Sätze werden mit identischen Quelldateien erneut gebaut. Keine Modifikation des Schritts. `BankPath.no_loop_power` betraf die feste Ebene, `MemorySpectrum.measured_mixed` und `no_joint_eigen` die einseitige Messreihe. Der neue Test umfasst beide Zeitrichtungen und wechselnde Markierungen.
- `LocalStar.Rootless.p3bb_marking_member_support` aus `Phase3_0052.CarrierTransport` und `r178Sector_finite_fixed_zero` aus `Rootless_Global.G668HaarSectorFiniteSupportObstruction` liefern die entscheidende Schranke. `MovingSupport` prüft die Anwendbarkeit am wirklichen Sektor der beiden Arme. Das bloße Vorliegen von Haar-Moden hätte diese Schranke nicht bewiesen.

## Derivation and countercheck

**Beweisautoren sind ChatGPT und Dot.** Die 13 neuen Module und die zugehörigen Prüfprogramme stammen von ChatGPT. Dot ist wegen der substantiell wiederverwendeten Entwürfe ArmVacuumDraft.lean und TransportVacuumDraft.lean mitgeführt. Siehe die ersten beiden SHA-256-Bindungen in support.tsv, Commit 99870cdfeba4de01b21923904fa01d4a37988678 sowie knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/DURATION.md Zeile 17 und O6.md Abschnitt 5. Für die weiteren unveränderten Quellen gelten die Nachweise des Elternversuchs, einschließlich CL-160, Versuch 4e7093fd688142d78a3ae445c3448210. Claudes integriertes `Phase3_0212.CR19b74OutletNonfinite` wird als öffentliche Schnittstelle verwendet. Kein isolierter Claude-Entwurf wurde übernommen. Die hier beschriebene Gegenrechnung ist eine zweite Implementierung innerhalb derselben Autorenschaft. Die unabhängige Prüfung steht aus.

Alle folgenden Namen liegen unter `CNNA`. Die erste Spalte nennt Modul und Namensraum.

| Modul | Entscheidende Deklarationen und Gegenproben |
|---|---|
| MovingSupport | `joint_marked_zero`, `cyclic_marked_zero`, `iter_marked_rigid`, `moves_power_iff`, `joint_projection_loss`, `compressed_iter`. Der abgeschlossene Sektor ist invariant. Auch Änderungen beliebiger Zustände liegen darin. Endlicher Träger erzwingt dann Null. |
| ContactSupport | `Walk`, `walk_run`, `walk_reverse`, `walk_difference`, `stationary`, `contact_loop`, `limit_loop`. Beide Kontaktfolgen, beide Korrekturen und Rückwege am selben Anker. Die Starrheit betrifft markierte Endpunkte, auch bei unmarkierten Zwischenzuständen. |
| MovingFrame | `oldest`, `intersection`, `flat`, `adjacent`, `alternating_rigid`, `marked_obstruction`, `link_iff`. Der älteste Puls trennt bewegte Ebenen. Eine feste Rotation der Wechselbank, die Paarungen erhält und schon auf $U$ mit dem Schritt vertauscht, muss reell sein. |
| MovingLinks | `recurrence`, `coherent_iff`. Die Bedingung an benachbarte Rotationen ist notwendig und hinreichend für die Erhaltung sämtlicher Paarungen bei allen Abständen. Das ist eine Aussage über Gram-Matrizen. |
| OrbitShift | `wandering`, `tail_energy`, `reconstruction`, `basis`, `span_iff`. Der Index $i-j$ wird durch zwei `TreeN` und Kreuzaddition behandelt. Der Restfehler im Quadrat ist exakt $r^{2n}$. |
| SingleOrbit | `joint_pulses`, `outside`, `proper`. Die beiden individuellen Hüllen werden von der gemeinsamen Hülle durch einen expliziten Zweipuls-Test unterschieden. Kein Schluss über beliebige andere Präparationen. |
| BankEigen | `positive`, `forward`, `backward`, `orthogonal_forward`, `orthogonal_backward`. $U\pm V$ liefern orthogonale Korrelationsachsen mit echt positiven Normen. Eigenwerte der Kompression sind keine Eigenwerte der reversiblen Gesamtbewegung. |
| OrbitPoisson | `denom_positive`, `tail`, `series_limit`. Der positive Nenner und die verschwindende Restreihe rechtfertigen den Quotienten konstruktiv. |
| TimeDensity | `finite_corr`, `mixed`, `exists_positive`, `identify`, `same_time_sign`, `equal_iff`. Paarung der wirklichen positiven und negativen Verzögerungen. Die Nullverzögerung wird genau einmal gezählt. |
| PortHolonomy | `Acts`, `all_loops`, `distinct_charts`, `ray_necessity`, `ray_unique`, `ray_determines_rotation`. Isometrischer Graph auf endlichen Summen und eindeutige Speicherbilder bei geeigneter Fortsetzung. Der einzelne nichtreelle Zeuge in `distinct_charts` ist doppelt negiert. Das unterscheidende Paar in `marked_comparison` ist konstruktiv gegeben. |
| PhasePackets | `mass_packet`, `residual_mass`, `approximate`, `both_characters`. Positive Kopfmasse und zwei Randfehler. Auch bei Länge eins gilt die genaue Restformel. |
| HelicityTest | `flip_commutes`, `straight_commutes`, `joint_packet`, `packet_character`, `simultaneous`, `marked_comparison`. Verbindung der Zeitkorrelation, des wirklichen erzeugten Raums und der Übertragung aus dem Schirmvergleich. Das Kommutatorkriterium verlangt einen von null verschiedenen Sinus. |
| ScalarMirror | `twins`, `commute`, `equal_mass`, `zero_limit`, `no_selection`. Räumliche Spiegelung bei gleicher komplexer Zeitphase. Die punktweise starke Konvergenz beider Komponenten auf dem ganzen komplexifizierten Träger ist Hypothese. |

[controls.py](controls.py) rechnet mit rationalen Zahlen und getrennten Vorwärts- und Rückwärtssimulationen. Es nutzt endliche zyklische Arme nur vor dem ersten Umlauf. Die Fortsetzung der Momente ist die des offenen Modells. Die endliche zyklische Matrix selbst hätte ein anderes Spektrum. Neun Koeffizientenwerte, zwei Regeln, neun Verzögerungen je Richtung, 3600 Gram-Blöcke, 216 Phasenfälle, 2160 Summen mit exaktem Rest und je 1080 Tests des Kommutators für Übertragungs- und Dichtematrix. Bei allen 90 Fällen im offenen oberen Halbkreis hatten beide zirkularen Projektionen positives Gewicht. In neun Wechselfällen dort war die Dichte skalar, obwohl der Übertragungsoperator mit einer nichtreellen Drehung nicht vertauscht. Kleine Koeffizientenbreiten sind keine Behauptung über die Existenz einer passenden Geometrie.

## Primary sources

Geprüft am 20.12.2026. Diese Quellen dienen dem externen Vergleich. Keines der Programme setzt ihre Sätze als Axiome voraus.

- Eric Palmerduca und Hong Qin, [Photon topology](https://arxiv.org/pdf/2308.11147), Fassung von 2024, Satz 34 auf S. 42 und Satz 39 auf S. 48, Gleichungen 168–170. Die Bündeldarstellung über dem positiven Lichtkegel und die triviale Wirkung der Translationen in der kleinen Gruppe sind entscheidend. Nur die beiden Drehcharaktere lassen sich hier über die gewählte Karte vergleichen.
- Iwo Bialynicki-Birula und Zofia Bialynicka-Birula, [Beams of electromagnetic radiation carrying angular momentum](https://arxiv.org/pdf/quant-ph/0511011), Version 3 von 2006, S. 10, Gleichungen 59–60 und der erläuternde Text. Die Darstellung der komplexen Maxwell-Lösung und die Energie des Photons haben unterschiedliche Vorzeichenkonventionen. Ein Vorzeichen der diskreten Phase ist kein Helizitätsbeweis.
- C. McMullen, [Ergodic theory, geometry and dynamics](https://people.math.harvard.edu/~ctm/home/text/class/harvard/275/24/html/base/ergodic/course.pdf), Skript vom 24.12.2020, S. 17, Satz 2.5. Die klassische bilaterale Verschiebung mit einem Kanal wird durch Fouriertransformation zur Multiplikation auf dem Einheitskreis. Die Anwendung auf zwei orthogonale Kopien im README ist ein klassischer Vergleich. Eine native spektrale Projektionsrechnung folgt daraus nicht automatisch.

## Implementation and build evidence

Der abschließende Lauf nutzte Lean 4.35.0, Linux x86_64, Commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Der erste isolierte Lauf über zwölf neue Module wurde nach Ergänzung der Filtergegenprobe mit allen 13 Modulen wiederholt. Frühere Elaborationsfehler wurden vor dem Abschluss korrigiert. Der endgültige Lauf und die rationale Kontrolle endeten jeweils mit Exit 0.

Aus dem Kandidatenverzeichnis mit sauberem Checkout der oben genannten Beweisbasis, passender Toolchain im PATH und neuem Ausgabepfad reproduzierbar.

```bash
python3 -E -s -B replay.py /path/to/clean-base /path/to/new-output
python3 -E -s -B controls.py > /tmp/53d36368-controls.log
diff -u controls.log /tmp/53d36368-controls.log
```

Der vollständige gezielte Lake-Aufruf für die importierten Produktionsmodule steht in [build.log](build.log). Ein vorhandener Produktionscache wurde genutzt. Alle 60 zusätzlichen Vorarbeiten und 13 neuen Quellen wurden in einem frischen Verzeichnis mit `lean -j1 -DwarningAsError=true -o M.olean M.lean` kompiliert und je mit `leanchecker -v M` nachgeprüft. Alle 73 Aufrufe je Kategorie bestanden. Die Axiomprüfung über 5647 Konstanten dieser Module einschließlich interner Deklarationen erlaubt nur propext und Quot.sound. [axioms.log](axioms.log) enthält 285 Antworten auf `#print axioms` für die neuen Module, darunter alle 268 ausdrücklich formulierten Sätze, elf Strukturprojektionen und sechs automatisch erzeugte brecOn-Deklarationen. Der zusätzliche Namensabgleich wurde separat am Quelltext ausgeführt. Kein vollständiger Produktionsbuild und keine Integration. Die Veröffentlichungsvorbereitung auf 041b2b91b5592f0ec2f6ca3a065031e3e9a29e7b behält die publizierte Reservierung und ihre Beweisbasis bei.

## Result and remaining obligations

Die direkte nichtflache Ausführung am festen Anker ist widerlegt. Die bedingte Darstellung der beiden Charaktere und das Hindernis für eine einseitige Auswahl durch skalare Filter sind bewiesen. Eine ausgezeichnete positive Frequenzzerlegung und die physikalische Identifikation beider Moden bleiben offen. Die folgenden Aufgaben erweitern den Geltungsbereich der Gegenproben und blockieren den lokalen Obstruktionssatz nicht.

- CR-chatgpt-20b40093dcff4705ad7fac080905bf1d prüft normierte Projektionen in wachsenden Markierungen, die Gram-Kontrolle über Verfeinerungen und unterschiedliche Anker innerhalb eines unbeobachteten Blocks. Die Spiegelmehrdeutigkeit ist ein konkreter Test.
- CR-chatgpt-50c1749054de40d8bb9c4ed97f60a4ae verlangt die native Konstruktion von Bogenprojektoren im beidseitigen Impulsraum mit Endpunktkontrolle, die Fortsetzung der Schleifenwirkung auf dem Abschluss und den Vergleich mit einer einzelnen Präparation. Zeitrichtung und Aufhebung der Phasenmehrdeutigkeit benötigen einen eigenen Nachweis.

Die Wahl der Regel und der Präparation verbleibt bei CR-chatgpt-a5c104e423a74698a99626ad60b5581f. Globale Schirmübergänge, Boosts und Doppler-Abtastung verbleiben bei CR-chatgpt-d885a546ed604ed0be1469024fc4caec. Das transversale Wavelet-System, physikalische Norm, masselose Dispersion und Quantisierung verbleiben bei CR-chatgpt-0b25114c288743cb8e069f09fec94356. Es wurde keine dieser Aufgaben neu angelegt oder geschlossen.

## Integration and paper placement

Isolierter Kandidat für Paper H. Paper E erhält nach Überprüfung einen Verweis auf die Unterscheidung zwischen ausgelesener und erhaltener Energie. Paper G erhält den bedingten Vergleich zur Photondarstellung. Vor einer Integration die unveränderten Vorarbeiten unabhängig prüfen, die isolierten Imports in der Reihenfolge von replay.py auf registrierte Module in PHASE_III umstellen und die Endpunkte erneut prüfen. In der Forschungsdatenbank die direkten Obstruktionen, die bedingte Kartenübertragung und den externen Spektralvergleich getrennt führen. Quellenrevision, Registerabgleich und Host-Beleg gehören zum späteren Integrationsnachweis.
