# Vorfahrenmoden, Speicher und Identifikation der Gram-Matrix

## Statement and scope

Paper H, CR-chatgpt-5901637b8ed94da7a1434711531bd455, Claim 611702e66c2d4af786901d9906e34d9f. Die geprüfte Quellenbasis ist 70fb02bdcacc50dafc002a1fa6f668b102020911. Die Reservierung wurde in 7e55aef8c50e1f03c1ec8402e601c316f8d06c13 veröffentlicht. Lean 4.35.0, native `TreeN`, `TreeR QStar`, `OmegaHaarNamedEnergyCompletion p` mit `omegaHaarCompletion_pair p`. Formeln und Unterscheidung der Messgrößen stehen in [README.md](README.md).

Für jeden Pin p, jedes zulässige `CNNA.PaperFO6Concurrent.Ports` c und jeden festen endlichen Koeffizientenparameter b klassifiziert `CNNA.MemoryLaw.sharp` die möglichen Werte x der Projektion des ersten Bildes auf den Einheitsstart U. `compatible p c b weak x` verlangt einen einzigen paarungserhaltenden Schritt auf dem gesamten Träger mit beidseitiger Inverser, starker Approximation durch paarungserhaltende R181-Ausdrücke und exakter Übereinstimmung beider Ausgangsamplituden zu allen Zeiten und Verzögerungen. Die Referenz beginnt mit A und ist konstant oder alternierend. Jeweils genau ein Wert ist möglich. Der alternierende Wert ist strikt kleiner. `sharp_alternative` beseitigt die Hilfsvariable des Kehrwerts konstruktiv. Der Existenzbeweis ist linear, die Notwendigkeit erfordert keine Linearität. Die Auslese ist schwächer als Gleichheit aller Zustände.

Es gilt weder eine Auswahl der Schrittregel durch die Genesis noch eine Ableitung von physikalischer Zeit, positiver Frequenz, exklusiver Registrierung oder Photonhelizität. Der Zeitindex zählt Iterationen. Der Ausgangsvergleich ohne äußeren Zufluss ist an die beiden angegebenen Speicherstarts gebunden. Die Invertierbarkeit und Paarungserhaltung gelten für beliebige Eingaben.

## Reuse and dependencies

Die Elternaufgabe CR-chatgpt-bb48f6c0df6341458ceeb12d5ab2407f führte das Problem in ihrem Folgeereignis 5901637b8ed94da7a1434711531bd455 ein. Ihr Versuch c4ea080e2dee49f49aa2028ee540bace wurde in 00cc218e8127f5a39a38f12b8247c4c129a60f50 eingereicht. MANIFEST SHA-256 08909e8421be4c3a67ba9dba23beea53722d5ce80d0a154cf2c39c5edd5a4b5d. Die Annahme f851fca43a594dfb9a2b221f956547f7 auf a9de799f725192de75db1a7d9086fc0dfe357398 betrifft ausschließlich diesen Vorläufer.

[support.tsv](support.tsv) bindet alle 44 nicht integrierten Quelldateien in Ladereihenfolge. Das sind die 29 Quellen des Elternversuchs einschließlich CL-160 und der 13 Module von CR-chatgpt-270e0dabaf3343189b965a90434166f6 sowie die 15 Module des Elternversuchs selbst. Alle werden unverändert geprüft. Grundlegend sind `CNNA.PaperFO6Concurrent.run` für zwei volle Vorwärtskontakte, `CNNA.EmissionBalance.snapshot` für die Fensterbilanz, `CNNA.FeedbackLaw.orders`, `CNNA.OrbitRigidity.defect` und `common_iff` für die unveränderte Bahn, `CNNA.DirectionWalk.increment`, `CNNA.LoopCharacters.distinguished_characters` und `CNNA.PairSpectrum.no_pure_spectrum`. Letzterer wird erst nach Nachweis der Pulsgleichheit verwendet. Die Importliste der 24 Produktionswurzeln steht im Lake-Aufruf in build.log.

Die Bestandsprüfung berücksichtigt die regionalen Projektionen und Speicherbefunde P56, Geschwister-Gram P148, Wortdämpfung P164, Vorfahrenüberlappung P170 und markierte Holonomie P176. CL-100 behandelt Auswahl, CL-104 den Einzelkontakt, CL-160 den Rücklauf, CL-178 einen anderen Aufnahme-Rückgabe-Übergang, CL-213 die gemeinsame Dynamik, CL-218 Sternkontraste. CR-chatgpt-6dd24a86f5254392a427ef7aa10f17b7 verfolgt die starke schiefe Summe auf dem Profilträger. Das hier geprüfte diskrete Produkt setzt diese Summe nicht voraus. Keine dieser Verwendungen ersetzt die neue Existenzrichtung oder die Identifikation aus den verzögerten Ausgaben. Die beiden schon registrierten Aufgaben zur globalen Rahmentransformation und zum Haar-Photonentest bleiben zuständig.

## Derivation and countercheck

**Beweisautoren sind ChatGPT und Dot.** Alle 16 neuen Module und die zugehörigen Prüfprogramme wurden von ChatGPT erstellt. Dot ist wegen der substantiell wiederverwendeten Entwürfe ArmVacuumDraft.lean und TransportVacuumDraft.lean aufgenommen. Siehe die ersten zwei Pfade samt SHA-256 in support.tsv, Commit 99870cdfeba4de01b21923904fa01d4a37988678 sowie knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/DURATION.md Zeile 17 und O6.md Abschnitt 5. Für die übrigen unveränderten Vorarbeiten gelten die Provenienzangaben des Elternberichts einschließlich CL-160 Versuch 4e7093fd688142d78a3ae445c3448210. Claudes bereits integriertes `Phase3_0212.CR19b74OutletNonfinite` wird als öffentliche Schnittstelle verwendet. Es wurde kein isolierter Claude-Entwurf übernommen. Die unabhängige Prüfung einschließlich der Provenienz steht für diese Einreichung aus.

| Modul | Entscheidende Deklarationen und Gegenprobe |
|---|---|
| AncestorSynthesis | `overlap_value`, `subtract`, `orthogonal`, `buffer_link`, `rank_expr`. Die bekannte Nachbarüberlappung liefert nach Subtraktion den orthogonalen Puffermodus. Blockdyaden und adjungierte Ausdrücke liefern die Rangoperation. |
| ProbeRigidity | `price_bound`, `strict_shift`, `exact_compression`. Ein späterer Wechsel widerspricht schon einer unveränderten ersten Bankprojektion unter den schwächeren Zeilenannahmen. Ungerade, nicht expandierende Abbildungen erhalten auf den normierten Urbildern mit normiertem Bild die Paarungen durch Vergleich mit beiden Vorzeichen. |
| ResidualGram | `compensation`, `Realizes.discounted`, `Realizes.future_iff`, `Realizes.stationary_iff`. Der normierte Rest ist am frischen Platz leer und der nächste Puls additiv abgespalten. Iteration der Rekursion ergibt einen geometrisch gewichteten Zukunftsvergleich. Die Stationarität des Restes ist eine eigene Einschränkung. |
| ObservableGram | `finite_error`, `precision`, `reconstruct`, `unique`. Orthogonales Entfernen eines Ausgangsfensters kontrolliert den Fehler. Gleichzeitige Verschiebung und abklingendes Restbudget bestimmen alle Paarungen innerhalb jeder Realisierung mit denselben Ausgaben. |
| MemoryGeometry, AncestorLink | `run_spare`, `flip_ray`, `combined_expr`, `arm_invariant`, `bank_changed`. Der unmodifizierte Schritt lässt die zweite Achse fest. Zwei explizite Spiegelungen werden in der endlichen Algebra gebaut. |
| StrongProduct, WindowExact | `paired_stages`, `corrected_not_finite`, `corrected_not_word`, `power_converges`, `horizon`. Isometrische Produkte konvergieren stark. Extraktion des Einzeltransports liefert die globale Unmöglichkeit. Keine Aussage über Operatornormkonvergenz. |
| MemoryLaw, MemoryHistory | `pair`, `reversible`, `on_ray`, `fly`, `unrolled`, `observed`. Beide festen Produkte transportieren ältere Pulse und realisieren die vollständigen verzögerten Ausgaben. Die Referenz mit externem Wort wird nur zum Vergleich genutzt. |
| MemoryEvidence, MemoryIdentification | `reach`, `regional_balance`, `budget`, `ancestors`, `choice_symmetry`, `finite_horizon`, `forced_projection`, `corrected_gram`. Der Defekt wird in einer Richtungsänderung sichtbar. Die ursprüngliche Armvertauschung kommutiert am Start mit keinem der zwei Schritte. |
| BankPath, MemorySpectrum | `no_loop_power`, `loop_contrast`, `even_cycle`, `pulse_from_bank`, `measured_mixed`, `no_joint_eigen`. Für jede Markierung existieren zwei wirkliche Schleifen, die keinen gemeinsamen Eigenzustand unter den rekonstruierten Messgrenzwerten zulassen. Die Markierungen sind Vergleichsdaten. |
| PortWitness, MemoryWitness | `exists_iff`, `matched_site`, `same_star_excluded`, `sharp_alternative`, `same_first_output`, `predicts_next`. Die Geometrie benötigt vier Anschlüsse plus Bank. Bei gekoppelter Wahl der Parameter gilt $b\ge3$ wegen $\mathrm{r248Arity}(b)=b+2$. Der Gegensatz zum ternären vollständigen Kontrastraum trifft diesen Aufbau. |

[controls.py](controls.py) rechnet zusätzlich mit rationalen Koordinaten und einer Portmetrik mit Gewicht $\beta^2$. Zwei endliche Ringe mit insgesamt 40 Koordinaten prüfen die volle Gram-Matrix inklusive besetzter Zuläufe. Nur für die beiden Starts und die Schritte bis neun wird mit auslaufenden Verläufen verglichen. Ein zyklischer Abschluss ist kein Beweis des unendlichen Transports. Neun Koeffizientenbreiten einschließlich zwei und drei testen die Algebra unabhängig von der Mindestbreite der Portgeometrie. [controls.log](controls.log) dokumentiert 28 800 Matrixeinträge, 324 Schritte, 5 832 Paarungsvergleiche und 2 916 von null verschiedene Referenzdefekte. Die Gegenrechnung ist ein separater Rechenweg desselben Autors.

## Primary sources

Die Behauptungen beziehen sich auf die folgenden internen Originaldefinitionen in [CNNA-Research, Quellenstand 70fb02bd](https://github.com/antaris82/CNNA-Research/tree/70fb02bdcacc50dafc002a1fa6f668b102020911) und die durch support.tsv gebundenen Entwürfe. Der Vergleich benutzt weder ein externes Photonenmodell noch ein klassisches Darstellungstheorem. Keine Prioritätsbehauptung und keine empirische Identifikation.

- PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_AncestorInvariance.lean, `r249_eta_cons` ab Zeile 30. PHASE_III/Phase3_0100/GlobalCommutant.lean, `p3cxEtaAt` ab Zeile 18. Dies sind die tatsächlichen unnormierten Vorfahren.
- PHASE_III/Phase3_0150/JointResponseMatrixBank.lean, `p3jb_block_dyad` ab Zeile 58. Phase3_0172/GenesisBilateralBuffer.lean, `ffBufferMode` ab Zeile 22. Phase3_0175/GenesisExteriorOutlet.lean, `ffOutletRankReflection` ab Zeile 101.
- PHASE_III/Phase3_0212/CL104TwoTick.lean, `cl104A` und `cl104Beta` ab Zeile 46. Im selben Verzeichnis CR19b74OutletNonfinite.lean, `cl104_outlet_not_cut_expr` ab Zeile 29. Der Satz über den Einzeltransport wird erst nach der Extraktion angewandt.
- Interfaces/LocalGlobalBridge/Rootless_Global/G656HaarMarkedHolonomyFrame.lean, `r176Marked_holonomy_rotation` ab Zeile 92. Die Aussage gilt auf dem markierten Raum, keine Identifikation aller Ω-Operationen mit Drehungen.

## Implementation and build evidence

Mit Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) und sauberem Checkout an der Quellenbasis. Zum Wiederholen aus diesem Kandidatenverzeichnis stehen REPO für den Checkout und OUT für einen noch nicht vorhandenen Ausgabepfad.

```bash
python3 -E -s -B replay.py "$REPO" "$OUT"
python3 -E -s -B controls.py
```

Beide Aufrufe bestanden mit Exit 0. [build.log](build.log) belegt den gezielten Lake-Build mit 1186 Jobs unter Nutzung des Build-Caches, die individuellen Kompilationen mit `lean -j1 -DwarningAsError=true -o` und je einen `leanchecker -v`-Lauf für sämtliche 60 Module. Der isolierte Importtest sammelte mit `Lean.collectAxioms` die Abhängigkeiten von 4389 Konstanten dieser Module einschließlich generierter Deklarationen. Erlaubt waren nur propext und Quot.sound. [axioms.log](axioms.log) enthält 260 Einzelabfragen für die neuen Module, davon 253 explizite öffentliche Theoreme und sieben Projektionen der Strukturen Complete und Realizes. Neun Einträge ohne Axiome, einer nur mit Quot.sound und 250 mit beiden. Sechs polynomiale Zertifikate nutzen `decide +kernel`. Der Checker prüft keine Wahl des physikalischen Modells.

Die Entwicklung erfolgte schrittweise mit korrigierten Elaborationsfehlern vor dem abgeschlossenen isolierten Lauf. Der frühe Reservierungsversuch mit veralteter Abhängigkeit ist durch die veröffentlichte Reservierung ersetzt. Es gab keinen vollständigen Produktionsbuild und keine Änderung des Produktivgraphen. Die Reihenfolge und sämtliche Einzelkommandos des abschließenden Beweislaufs sind im Programm und Protokoll festgehalten.

## Result and remaining obligations

Die Kompensation auf Ausgangsebene, ihre erzwungene erste Projektion und die Unmöglichkeit der vollständigen Zustandsgleichheit beim Wechsel sind bewiesen. Die Richtung der ersten Präparation und der Schalter zwischen den zwei Produkten sind zusätzliche Entscheidungen. Die Gegenproben auf fester Markierung und für jede Einheitsphase der einseitigen Messreihe begrenzen die Übertragung auf Helizität. Das weitere Programm bleibt teilweise offen.

- CR-chatgpt-53d36368f966446db1fdb3458fa06c92 blockiert den vollständigen Abschluss der Elternfrage. Prüfe am zyklischen Raum genau dieses Schritts eine mitbewegte Markierung und die begründete Frequenzzerlegung der Evolution. Erhalte die erzwungene Projektion und die endliche Realisierbarkeit. Das Spektrum des Schritts und ein nachträglicher Filter der Zeitreihe müssen unterschieden werden.
- CR-chatgpt-a5c104e423a74698a99626ad60b5581f ist eine weiterführende, nicht blockierende Aufgabe zur Auswahl durch die Ausführungsgeschichte. Identifiziere die Symmetriebrechung und die Regel anhand früherer lokaler Daten oder zeige ihre Unmöglichkeit in einer begründeten Klasse. Die identische erste Auslese ist eine Gegenprobe für jede vorgeschlagene Regel.

CR-chatgpt-d885a546ed604ed0be1469024fc4caec bleibt für globale Charts, Boosts und Abtastung zuständig. CR-chatgpt-0b25114c288743cb8e069f09fec94356 behandelt den vollständigen transversalen Wavelet-Raum und die Voraussetzungen der Quantisierung. Sie werden hier nicht nochmals angelegt.

## Integration and paper placement

Isolierter Kandidat. Nach unabhängiger Prüfung und Integration der Vorarbeiten die Module in der Reihenfolge von replay.py unter einem eigenen gemeinsamen Namensraum in PHASE_III einordnen, die isolierten Imports auf die registrierten Quellen umstellen und die Endpunkte erneut prüfen. In der Forschungsdatenbank die mathematischen Aussagen zur Response-Algebra und Rekonstruktion separat von den Auswahl- und Frequenzpflichten führen. Hauptzuordnung Paper H, Querverweis zu Paper E für Speicherbilanz und zu Paper G für den eingeschränkten Spektralvergleich. Eine Freigabe erfordert einen separaten Integrationsbeleg mit Quellenrevision, Registerabgleich und Host-Prüfung.
