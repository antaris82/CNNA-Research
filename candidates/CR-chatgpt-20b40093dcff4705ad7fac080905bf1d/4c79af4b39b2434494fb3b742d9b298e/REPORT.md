# Markierte Moden, Zeitverzögerung und Grenzen eines Präparationsnachweises

## Statement and scope

Paper H, CR-chatgpt-20b40093dcff4705ad7fac080905bf1d, Reservierung 4c79af4b39b2434494fb3b742d9b298e auf Beweisbasis 22817b086c2e407aec9c25e16a9fdf995bed3cfc. Veröffentlicht mit 766fb7307b5460dcbb47b646d69ed4b28021de5d. Die Katalogprüfung auf 1078cd3561fa8d5d196db7c9e7feab494ce00dfb bestätigt die Bindung der Reservierung. Lean 4.35.0. Der [Ergebnistext](README.md) nennt Formeln, Randfälle und die physikalischen Grenzen.

Über dem reellen Energieraum `OmegaHaarNamedEnergyCompletion p` verwenden wir den gegebenen Portdatensatz `CNNA.PaperFO6Concurrent.Ports` und beide Varianten von `CNNA.MemoryLaw.drive p c b t weak`. Für die reversiblen Aussagen gilt $(1+a^2)t=1$ mit $a=\mathrm{cl104A}(b)$. $t$ ist ein Normierungsfaktor. Zeit bezeichnet eine Anzahl von Schritten. Die Breite des **Sektors** ist $q=2+(\mathrm{anchor}\ c).b$. Die Breite eines rechten Markierungssterns, der Parameter $b$ der Kontakte und die Zahl der Schritte werden getrennt variiert. Komplexifizierung bedeutet ein geordnetes Paar reeller Zustände mit expliziter Skalarmultiplikation.

Untersucht werden erstens Einbettung und Paarungserhaltung bei Verfeinerung, zweitens die räumliche Interpretation der beiden zeitgleichen Drehcharaktere und drittens die Identifizierbarkeit aus einer Präparationsgeschichte. Die letzte Frage liefert eine Gegenprobe zur Deutung des Drehsinns als Eigenschaft einer schon vorab bestätigten Einzelanregung.

## Reuse and dependencies

[Elternversuch 53d36368](../../CR-chatgpt-53d36368f966446db1fdb3458fa06c92/8a1337a5b0194e9d8d4587dec152c413/REPORT.md), Manifestwert 88749614a5d6d5efd4c0df0bf44a3b6cf1f66dc58781c30e2845f59a0b1bc8fc, angenommen durch Ereignis 36e627518de84aaa89cb326fbb0c1cab. Der isolierte Lauf bindet dessen 60 Hilfsquellen und 13 neue Module unverändert in [support.tsv](support.tsv). Annahme und Integration bleiben getrennte Stufen. Die 13 Ereignisabhängigkeiten der Reservierung bleiben bestehen.

- CL-104, CL-160, CL-213, P170 und P176 geben den Kontext. Der frühere Test `MovingSupport.moves_rigid` erfasst bereits endliche Umgebungsänderungen, `ContactSupport.limit_loop` den konstanten Anker. Die neue Schranke ist gleichmäßig über Zustände und Einzelmarkierungen. Sie umfasst divergierende Renormierungsfaktoren. Die neue Kontaktklasse erlaubt unterschiedliche Anker innerhalb eines Blocks.
- `LocalStar.Rootless.r173MarkingB` in G635 ist die Projektion der Eingangs-Einheitskante am Kind. Die Rechnung verwendet die konkrete Schale, die Energieausschöpfung, G668 für endlichen Träger und G707 für gerichtete Approximation. `r173Holonomy` in G636 spezifiziert die Wirkung nur auf Mitgliedern der lokalen Ebene. Eine globale lineare Isometrie wird im Test für Fortsetzungen ausdrücklich verlangt.
- `OrbitShift.translate`, `SingleOrbit.joint_pulses`, `PairedRadiation.gram`, `MemoryLaw.pair`, `PhasePackets.step_packet`, `PortHolonomy.Acts`, `HelicityTest.marked_comparison`, `NullScreen.reaches` und `LoopScreenBridge.realization_transfer` liefern die genaue Schnittstelle. Kandidaten CR-chatgpt-270e0dabaf3343189b965a90434166f6 und CR-chatgpt-bb48f6c0df6341458ceeb12d5ab2407f sowie die CL-160-Kette sind über die Quellbindungen erhalten.
- Abgleich der Aufgaben in `_review_changes` und der Lean-Quellen. Der Quellenkontrast CL-126, der Präparationstakt CL-176, die Zerlegung CL-212 und die bewegten Prüfrichtungen CL-244 ersetzen weder die scharfe Radiusrechnung noch einen Test auf eine nach der Präparation weiter nutzbare Anregung. Bereits vorhandene Aufgaben zu Spektrum und Lorentztransport bleiben zugeordnet.

## Derivation and countercheck

Beweisautoren sind ChatGPT und Dot. Die zwölf neuen Module, Dokumentation und Prüfprogramme stammen von ChatGPT. Erste Untersuchungen erfolgten im getrennten Arbeitsbereich. Der abschließende Quelllauf erfolgte nach der veröffentlichten Reservierung. Dot ist wegen der substantiell wiederverwendeten Entwürfe `ArmVacuumDraft.lean` und `TransportVacuumDraft.lean` mitgeführt. Die ersten beiden SHA-256-Einträge von support.tsv binden die Originale aus knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN. Siehe 99870cdfeba4de01b21923904fa01d4a37988678, DURATION.md Zeile 17 und O6.md Abschnitt 5. Für alle weiteren übernommenen Quellen gilt die Herkunftskette des Elternversuchs. Der integrierte Satzbestand aus `Phase3_0212.CR19b74OutletNonfinite` wird als öffentliche Schnittstelle verwendet. Es wurde kein isolierter Beweisentwurf von Claude verwendet. Die neuen Gegenrechnungen sind keine rollenunabhängige Prüfung.

Die Bezeichner in der Tabelle stehen unter `CNNA.<Modul>`. Vollständige Typen und die jeweils direkten Imports stehen in den verlinkten Quellen.

| Modul | Beweis und Grenze |
|---|---|
| [MarkGap](MarkGap.lean) | `pointwise`, `gap`, `proj_gap`, `no_alignment`, `packet_limit`. Der Träger reicht über höchstens drei aufeinanderfolgende Ursprünge. Startkante und Nachfahrkante der dritten Stufe erscheinen nie gemeinsam. Die Flussgleichung über drei Stufen erzwingt im punktweisen Grenzfall Null. |
| [UniformGap](UniformGap.lean) | `uniform`, `uniform_plane`, `circular_gap`. Cauchy-Schwarz über die dritte Generation. Verschiedene Startkanten haben disjunkte Nachfolgelisten dieser Tiefe. Summation über endliche Kantenlisten und Supremum ergeben die relative Lücke auch für wechselnde Ziele. |
| [MarkSpan](MarkSpan.lean) | `mode_error`, `edge_limit`, `exhaustion`, `total`, `dense`. Die orthogonale Sternprojektion liefert den exakten Einzelfehler. Erst das Ziel auf eine endliche Kantenliste projizieren, dann die zugehörigen Einheitskanten gemeinsam approximieren. Die Dreiecksabschätzung verwendet zweimal die Genauigkeit $2^{-(k+2)}$. |
| [MarkDynamics](MarkDynamics.lean) | `separate`, `test`, `intertwines`, `tracking`. Markierungspaarungen trennen Punkte. Die Gleichheit der Tabellen zweier linearer Isometrien ist äquivalent zur Operatorgleichheit. Die einmalige Synthese liegt vor den Quantoren über Portdaten, beide Gesetze und alle Zeitverschiebungen. Der quadrierte Fehler jeder reellen Prüfpaarung ist höchstens $2^{-k}\|w\|^2$. |
| [MixedAnchors](MixedAnchors.lean) | `common`, `contact_loop`, `approx_loop`, `limit_loop`, `widening_gap`. Endlich viele Anker haben einen gemeinsamen oberen Anker. Unter einheitlicher Breitenbeschränkung bleibt die entsprechende Flussbedingung auf der Differenz im starken Grenzwert erhalten. Bei wachsender Breite sind beliebig genaue harmonische Projektionen möglich. Erreichbarkeit durch Kontaktwörter folgt daraus nicht. |
| [GramThree](GramThree.lean) | `three_only`, `no_marked_joint`, `memory_volume_pos`, `no_single`. Die ersten drei Gram-Zeilen haben Einträge aus $1,r\mu,r^2$ mit $r=a^2$ und $\mu=1$ oder $2a/(1+r)$. Ihre Determinante $(1-r^2)[1-r^2+2r^2(1-\mu)(1+\mu)]$ ist positiv. Für drei Bilder in einer gemeinsamen Ebene ist die Paarungsmatrix sogar mit unabhängigen dualen Testvektoren singulär. |
| [LoopDelay](LoopDelay.lean) | `delayed`, `split`, `interferometer`, `same_iff`, `mirrored`, `marked_readout`. Der innere Überlappungsbereich enthält exakt $N-1$ Pulse. Die beiden Randpulse sind berücksichtigt. Der Vergleich benutzt den tatsächlich verschobenen Zustand und den Graphen der abgebildeten Drehung. Spiegelung bleibt eine Mehrdeutigkeit der Zuordnung. |
| [ConeDelay](ConeDelay.lean) | `oriented`, `independent`, `all_rays`, `no_energy_decoder`. Die gerichtete Schirmabbildung wird vor der Paketerzeugung dekodiert. Bei mitbewegtem Rahmen verschwinden Scherung und Rahmenparameter aus der Kontrastfamilie. Die Skalen eins und zwei derselben Nullrichtung widerlegen einen universellen Energiedekoder aus diesen Daten. Die Wahl der Transporte hängt von den Rahmen ab. |
| [BlindPrefix](BlindPrefix.lean) | `ray_counterpart`, `no_prefix_recognizer`, `first_injective`, `from_boundary`. Ein gezielter Austausch eines späteren Pulses erhält die gesamte Intensität je Auslese. Auf der Anfangsbank ist die erste Amplitudenausgabe injektiv. In der gemeinsamen Hülle genügen alle anfänglichen Verzögerungen und sämtliche späteren vollen Frontamplituden. |
| [PrefixRadius](PrefixRadius.lean) | `radius`, `diameter_bound`, `sharp`, `shrinking`. Die zurücktransportierte bisherige Pulsfolge ist das Zentrum. Spiegelung des Standardstarts daran erreicht den Durchmesser und lässt sogar alle Einzelkanalquadrate gleich. Der Grenzwert gilt bei festem endlichem Parameter. |
| [BlindCircular](BlindCircular.lean) | `distinguishes`, `twin_sources`. Vorpuls und späterer zirkularer Puls haben je halbe Masse. Die komplexe Zeile $(1,i)$ trennt mit den Werten eins und null. Diese unnormierten Intensitäten sind keine Wahrscheinlichkeiten. |
| [RealAnalyzer](RealAnalyzer.lean) | `aged`, `resolved`, `self_resolved`, `real_handed`. Am Index $j+1$ liegt der ältere Puls. Die reelle Schätzung eliminiert die vorgegebene Kosinusreferenz über das Skalarprodukt zweier reeller Ausgangsvektoren. Der Test benötigt kohärente zeitversetzte Daten. |

[controls.py](controls.py) rechnet mit exakten Brüchen, Komponentenrotationen und expliziter Verzögerung einschließlich beider Ränder. Getestet wurden unter anderem reelle Zeitphasen, parallele und verschwindende Analysatorzeilen, Länge eins sowie vertauschte Drehsinne. Die Folgenrechnung verwendet 16 Pulse mit analytischem geometrischem Rest. Sie prüft den erreichenden Zeugen. Die obere Schranke stammt aus Lean. Die Schalenprobe verwendet eine Eingangs- und $m$ Ausgangskomponenten. Diese Tests bilden weder den gesamten unendlichen Baum noch das Experiment nach.

## Primary sources

Geprüft am 21.12.2026. Die Quellen dienen der Einordnung und sind keine Beweisprämissen.

- Eric Palmerduca und Hong Qin, [Photon topology](https://arxiv.org/pdf/2308.11147), Fassung von 2024, Satz 39, Gleichungen 168–170. Die kleine Gruppe wirkt auf den beiden Anteilen des Photonenbündels mit entgegengesetzten Drehcharakteren und trivialen Translationen. CNNA realisiert die Vergleichsrechnung auf gewählten Nullschirmen. Die physikalische Massenschale und die Verknüpfung der Zeitphase mit dem Impuls sind zusätzliche Anforderungen.
- A. Neumaier, [Einsteins Kisten, Beitrag 416332](https://www.physikerboard.de/ptopic,416332.html#416332), 20.12.2026, 20:11 Uhr, Antwort im Kontext von Jakitos Koinzidenzbeispiel. Gefragt ist die frühere Bestätigung bei weiterer Verwendbarkeit des Elektrons. Der Forenbeitrag stellt eine Frage. Er liefert kein experimentelles Argument für die Entstehung bei der ersten Messung. Beim erneuten Abruf war der Permalink zeitweise nicht erreichbar.
- Ihar Lobach, [Statistical Properties of Undulator Radiation, Classical and Quantum Effects](https://knowledge.uchicago.edu/record/3591/files/Lobach_uchicago_0330D_16080.pdf?ln=en#page=97), Dissertation Chicago 2021, §4.3, S. 84–87, insbesondere Abb. 4.4 und 4.5. Die optische Beobachtung im Speicherring erlaubt erneute Injektionen bis zum Nachweis einer Einzelbesetzung.
- Aleksandr Romanov et al., [Experimental 3-dimensional tracking of the dynamics of a single electron in the Fermilab Integrable Optics Test Accelerator (IOTA)](https://lss.fnal.gov/archive/2020/pub/fermilab-pub-20-652-ad.pdf), 2021, §§5.1–5.3, S. 9–11. Die 32 Prozent betreffen die Injektionshäufigkeit. Die kalibrierte Messung und die folgende Analyse der Einzelbewegung zeigen die Bedeutung eines verfügbaren Systems nach früherer Diagnostik. Weder eine störungsfreie Messung noch die Lösung des Einzeleintragsproblems folgt daraus.

## Implementation and build evidence

Der isolierte Lauf auf dem unveränderten Checkout der Beweisbasis nutzte Lean 4.35.0, x86_64 Linux, eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Wiederholung aus dem Repository mit einer separaten sauberen Arbeitskopie und einem frischen Ausgabepfad

```bash
d=candidates/CR-chatgpt-20b40093dcff4705ad7fac080905bf1d/4c79af4b39b2434494fb3b742d9b298e
git worktree add --detach ../base20b4 22817b086c2e407aec9c25e16a9fdf995bed3cfc
python3 -E -s -B "$d/replay.py" ../base20b4 ../result20b4
python3 -E -s -B "$d/controls.py" >../controls20b4.log
diff -u "$d/controls.log" ../controls20b4.log
```

[build.log](build.log) nennt den genauen gezielten Lake-Aufruf mit 1186 Jobs. Der Produktionscache wurde genutzt. 73 gebundene Hilfsquellen und zwölf neue Module wurden in einem frischen temporären Verzeichnis jeweils mit `lean -j1 -DwarningAsError=true -o M.olean M.lean` und `leanchecker -v M` geprüft. Alle 85 Prüfungen je Werkzeug und die beiden Abschlussproben mit Exit 0. Die Axiomprüfung erfasste 6679 Konstanten einschließlich Hilfsquellen mit höchstens propext und Quot.sound. [axioms.log](axioms.log) enthält alle 227 ausdrücklich formulierten Sätze sowie drei Strukturprojektionen und Block.brecOn. Keine offenen Beweislöcher. Frühe Entwicklungsversuche hatten unter anderem Rewrite- und Typfehler und bei reduziertem Heartbeat-Limit einen Abbruch. Der abschließende isolierte Lauf bestand. Die [15617 rationalen Prüfungen](controls.log) bestanden mit Exit 0. Kein vollständiger Produktivbuild, kein lake check und keine unabhängige Freigabe.

## Result and remaining obligations

Die direkte Konstruktion mit einer einzelnen Ebene ist unter den geforderten Erhaltungsbedingungen widerlegt. Die aufgeführten Synthese-, Test- und Nichterkennbarkeitssätze sind bewiesen. Zwei nicht blockierende Erweiterungen sind zusammen mit diesem Kandidaten eingereicht.

- CR-chatgpt-91d2748ca89c4cd79d6655c6abd244db prüft wachsende Kontaktbreiten und koordinierten Transport vieler Marken. Der Ansatz für eine globale lineare Isometrie muss insbesondere `MarkDynamics.intertwines` sowie die unterscheidbare Wirkung auf beiden Ausgangsrichtungen erfüllen. Die Identität allein erfüllt nur die Kommutationsprüfung. Der Spiegeltest bleibt erforderlich.
- CR-chatgpt-03c95fa560124b98bd1ca98438c00f83 verlangt eine native Beschränkung der zulässigen Quellenhistorien, einen vorher auslesbaren Präparations- oder Zählbeleg und die Kontrolle des danach nutzbaren Ausgangs. Die blinden Präparate müssen ausgeschlossen oder unterschieden werden.

CR-chatgpt-50c1749054de40d8bb9c4ed97f60a4ae behält positive Frequenzräume und spektrale Fortsetzung. CR-chatgpt-a5c104e423a74698a99626ad60b5581f behält die Wahl des Gesetzes und der Präparation. CR-chatgpt-d885a546ed604ed0be1469024fc4caec behält globale Schirmübergänge und Doppler-Abtastung. CR-chatgpt-0b25114c288743cb8e069f09fec94356 behält physikalische Transversalmoden und Quantisierung. MI1 und MI2 sind durch Erkennbarkeit oder einen positiven Vorpuls nicht erledigt.

## Integration and paper placement

Isolierte mathematische Kandidaten für Paper H. Paper E erhält nach Freigabe einen Vergleich von Präparationsinformation und exklusiver Registrierung. Paper G erhält den bedingten Test der Photonendarstellung. Vor einer Integration die Elternkette unabhängig überprüfen, die isolierten Imports in der Reihenfolge von replay.py auf registrierte Module umstellen und die zwölf Kandidaten mit Quellankern sowie Beweispflichten katalogisieren. Anschließend den Produktivlauf, die Umgebungsdifferenz, die exakte Revision und die Host-Belege gemäß Integrationsprotokoll erfassen. Diese Einreichung ändert den produktiven Importgraphen und die Paperfreigaben nicht.
