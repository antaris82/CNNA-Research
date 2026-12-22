# Umfang der Prüfung und Übergabe

## Bindung

- Autor der zehn isolierten Lean-Module, mathematischen Ausarbeitung und Tests ist ChatGPT. Die sieben Module bis einschließlich `PairReadout` stammen aus der vorangehenden isolierten Studie `CNNA_Registerstudie_6e926761.zip`, SHA-256 `6db6fd2284e30c73505d0cefec4079ac2126019c0019c7b205ddea99496b656c`. Hinzu kommen `FullLedger`, `ConcreteRun` und `RunStages`.
- Die Herleitung von `stages` verwendet die Beweisstruktur von `drp_burst_zero_write` und `ff_drp_burst_capture` aus [GenesisDRPProtectedBurst](../../../../PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean#L58). `site_gain` verwendet das Positivitätsargument aus [GenesisDRPExclusiveRecord](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L172). Die Ortswahl entspricht [ffRegionalSeparationSite](../../../../PHASE_III/Phase3_0179/GenesisRegionalSeparation.lean). Die algorithmischen Identitäten verwenden `LocalStar.PolyId.polyCheck_sound` und Kernelberechnung. Keine Auswertung durch `native_decide`.
- Die drei genannten Projektdateien gehen in der verfügbaren Historie auf den Sammelimport `9cb5de02` zurück. Der Importautor belegt keine individuelle Beweisautorschaft. Vor der Versiegelung ist diese Zuordnung zu prüfen. ChatGPT zählt bei Übernahme der Entwürfe zu den Beweisautoren. Die Mitwirkung an einer fachlichen Diskussion oder einem Forumsentwurf begründet für sich keine Lean-Autorschaft. Die Unabhängigkeit des formalen Prüfers ist gesondert festzustellen.
- Git-Basis der Ausarbeitung ist `bcdf41410c5eea7f8d4b61aad6eccaffbfe44335`. Autorenbuild auf dem lokalen Checkout `6e9267614d8673556c64823b155b793314ef9fb5`. Die [Quellliste](evidence/sources.sha256.txt) fixiert 29 ausgewählte Projektquellen. Die Liste ist kein vollständiger Hash des transitiven Imports. Die zwei gezielten Lake-Ziele wurden mit Lean 4.35.0 erfolgreich gebaut. Das Archiv der ersten Studie ist zur Prüfung nicht erforderlich.

## Fachliche Zuordnung

Der genaue neue Prüfgegenstand ist die Verbindung des kalibrierten Quellenzustands mit jedem Registerplatz und der lokalen Auswertungsgrenze. Zu prüfen sind die Zwischenzustände, die zeitlich orientierten Schreibpaare, die Stützstellen und endliche Energiebilanz, die drei Äquivalenzen sowie der vollständig eingesetzte Standort. Die Annahmen stehen in [REVIEW.md](REVIEW.md). Die Arbeit benötigt keinen neuen allgemeinen Satz über alle denkbaren Detektoren.

| Bezug beim Abgleich | Abgrenzung |
| --- | --- |
| CL-92, geschlossen | Gleiche Gesamtenergiegeschichten und unterschiedliche Lag-Ablesung. Hier werden Alterskoordinaten einer kalibrierten Familie verglichen. |
| CL-109, geschlossen | Andere Einspeisung auf der Foil-Karte. Keine Identifikation der beiden Dynamiken aus übereinstimmenden Gewichten. |
| CL-139, offen | Primärer Bezug für symmetrische deterministische Ablesung mit Gedächtnis. Der weitere Vierport- und Uhrenanteil wird hier nicht erledigt. |
| CL-275, offen | Quantitative Tauschfehler. Hier wird exakte Gleichheit verwendet. |
| CL-277, offen | Reserve, Fortschritt und Überleben eines Eintrags. Die vorliegende Projektion erzeugt keine solche Ressourcenauswahl. |
| CL-284, offen | Andere Präparationen mit gleichen momentanen Energien und entgegengesetzten exklusiven Ausgängen. Eine andere Fragestellung als zwei gleiche lokale Eingaben. |

## Publikations- und Registrierungsstand

Der Entwurf ist als eigener Prüfzweig zum Lesen und Nachrechnen vorgesehen. Es wurden kein kanonisches Ereignis, keine neue CL-Nummer und kein Review des eigenen Beweises erzeugt. Die Studie beansprucht keine bereits reservierte Arbeit. Der Paketstand soll unverändert prüfbar bleiben.

Die lokale Rekonstruktion hat die Änderungen der Aufgaben- und Katalogereignisse bis zur genannten Git-Basis eingelesen. Der ausgewertete Katalogkopf war `9a1f622a6801400580ad17ad3df027d2`. Der Ereignisabgleich ergab null Konflikte. Die aktive Quellenbindung war unvollständig. Der rekonstruierte Arbeitsstand mit nachgeladenen Dateien besitzt nicht die vollständige aktuelle Git-Historie samt neueren Konfigurationsmigrationen. Der Wiederaufbau meldete `source_mismatch`. Daraus folgt keine Freigabe für eine kanonische Registrierung oder einen Integrationslauf. Die isolierte fachliche Prüfung kann auf diesem Zweig erfolgen.

Für die anschließende Kuration auf einem vollständig synchronisierten Hauptzweig die Aufgabenlage neu aufbauen, CL-139 als bestehenden Bezug prüfen und nur für den eigenständigen Bahnsatz bei fehlendem exaktem Ziel eine neue Zeile über den Autorendelta-Prozess anlegen. Vorgeschlagener Titel ist **Paper E / Calibrated source to full signed and squared register histories**. Als `reuse` die Dateien dieses Verzeichnisses und die Projektanker aus [QUELLEN.md](QUELLEN.md) nennen. Als Ziel die Identitäten aus [§1](AUFBAU.md) mit `stages`, `paired_writes`, `ledger_support`, `finite_ledger`, `trace_iff`, `square_trace_iff` und `one_run` binden. Die mathematische Aussage ist auf dem nativen Träger isoliert bewiesen. Unabhängige Prüfung, Versiegelung, Hostintegration und Freigabe bleiben getrennte Schritte nach dem geltenden Protokoll. Kein physikalisches Ereignis als erledigte Aufgabe markieren.
