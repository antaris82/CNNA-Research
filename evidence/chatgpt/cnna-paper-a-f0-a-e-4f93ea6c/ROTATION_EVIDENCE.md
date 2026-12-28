# Paper A · Brücken und Drehordnung

Manuskriptbasis [4f93ea6cf157eae459100e2489c6cd4b7f483655](https://github.com/antaris82/CNNA-Research/commit/4f93ea6cf157eae459100e2489c6cd4b7f483655). Lean-Quellstand [a289477c3bd955d13f2642bae9fb41fff3df646c](https://github.com/antaris82/CNNA-Research/commit/a289477c3bd955d13f2642bae9fb41fff3df646c), Lean 4.35.0.

Die 268 nativen Ankerbereiche aus der Prüffassung sind dieselben Bereiche in dieser Revision. Der Ankerlauf erfasste 582 Deklarationen. 118 sind axiomfrei, 23 verwenden nur propext, 58 nur Quot.sound und 383 beide. Der Kernel-Replay erfasste alle 165 zugehörigen nativen Module. Die unabhängige Prüfung von Claude ergab dieselben Deklarationen, Quellzeilen und Axiomprofile. Die neuen Brücken- und Drehordnungsbelege wurden ergänzend geprüft und sind separat aufgeführt.

- [Ankerlauf mit 582 Deklarationen](anchor-probe.log)
- [Kernel-Replay der 165 Module](kernel-all-modules.log)
- [Vergleich der Axiomprofile](anchor-comparison.log)

## F0 und Paper A

[F0 §10.2 und Satz 10.2](https://github.com/antaris82/b-ary_tree/blob/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper/main.tex#L738-L745) geben die Erhaltung der Nullsummenbedingung unter Nullauffüllen und die Inkompatibilität der uniformen Linien an. Für den vollständig auf eins gesetzten Vektor der Breite q ist die orthogonale Projektion seines aufgefüllten Bildes auf die uniforme Linie der Breite r gleich q/r mal der Einsvektor der Breite r. Der Rest hat Summe null und ist bei q kleiner als r von null verschieden. Das ist eine endlichdimensionale Rechnung.

Satz 5 verwendet zusätzlich die Ω-spezifische harmonische Projektion, die Weggewichte und die Energiepaarung. Die Verbindung von F0 zu A beschreibt den lokalen Kontrast. Die Aussage über Rang und Winkel folgt aus den Ω-Sätzen. [Profilenergie](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R248_GENERAL_ARITY/R248C_FormTailLift.lean#L1203-L1206) · [Rang eins und Winkel](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249C_PathProjectors.lean#L354-L375)

Der [Dateivergleich](F0-arithmetic-blob-comparison.tsv) erfasst 57 Foundation-Dateien des Ω-Quellstands und 44 gleiche Blobs im F0-Quellstand. Die F0-Verbindung ist keine Behauptung identischer Toolchains.

## Drehordnung

Der Response-Schritt ist das geordnete Produkt der beiden Sektorspiegelungen. Auf dem nichttrivialen Winkelanteil ist sein Kosinus 2λ−1 und sein Sinus 2ρλ(1−λ). Die Normierungsidentität ergibt daraus den im Manuskript angegebenen Wurzelausdruck. [Geordneter Response-Schritt](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/Interfaces/LocalGlobalBridge/Rootless_Global/G564HaarReversibleResponseStep.lean#L10-L14) · [Drehkoordinaten](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R240_ROTATION_ORDERS/R240_ModeTransfer.lean#L26-L35) · [Schritt auf der Ebene](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R240_ROTATION_ORDERS/R240_ModeTransfer.lean#L77-L95)

Die Charakterisierung des Ausnahmefalls ist r250_finite_period_iff_exception. Die exakte Ordnung sechs auf H_p steht in r251_ordered_cross_cases und r250_quarter_exact_six. Beim Ausnahmefall λ=1/4 begründet r250_quarter_three_steps die Identität nach drei Schritten auf der Winkel-Ebene. Der Drehkosinus −1/2 schließt Ordnung eins aus. Der Zeuge aus einem disjunkten Geschwisterzweig trägt einen Vorzeichenwechsel und schließt Ordnung drei auf dem ganzen Energieträger aus. [Endliche Periode genau im Ausnahmefall](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R250_PERIOD_CLASSIFICATION/R250_Classification.lean#L16-L43) · [Ebene nach drei Schritten](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R250_PERIOD_CLASSIFICATION/R250_QuarterResponse.lean#L47-L51) · [Vorzeichenzeuge](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R250_PERIOD_CLASSIFICATION/R250_QuarterResponse.lean#L72-L101) · [Klassifikation für beliebigen Eichknoten](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R251_GEOMETRIC_CLASSIFICATION/R251_SectorPeriods.lean#L136-L151)

[RotationChecks.lean](RotationChecks.lean) bindet den allgemeinen Schritt an die Koordinaten von Satz 5 und fragt die verwendeten Periodensätze ab. [Lean-Ausgabe](rotation-checks.log) · [Ergänzender Kernel-Replay](kernel-rotation.log)

## Paper E

[BridgeAE.lean](BridgeAE.lean) ist das Brückenlemma von Claude. ChatGPT hat es am gepinnten Quellstand erneut geprüft. Es identifiziert die Wirkung aller Iterationen auf der binär-ternären Bildebene mit der nativen Zählerphase. [Lean-Ausgabe](bridge-replay.log) · [Nativer Sektorfluss](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0200/FoilNativeFlow.lean#L14-L22) · [Native Zählerphase und Auslesung](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L250-L303)

Die dargestellte Drehung hat die Koeffizienten von [Paper E R2, Gleichung (2.2)](https://github.com/antaris82/CNNA-Research/blob/0ce7e2660cc039ca4e8e85c3fb34525fda776fbe/knowledge/reports/PAPER_E/two_channel_prototype/Manuscript.md#L156-L169). Für die Realisierung von Präparation, Kontakten und Registern auf der Ω-Ebene gelten die eigenen Voraussetzungen des Messmodells.
