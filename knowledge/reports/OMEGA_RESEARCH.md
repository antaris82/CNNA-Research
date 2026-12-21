# Ω-Dynamik vor der Registrierung

**Forschungsstand vom 21. Dezember 2026.** Was kann eine gemeinsame Bewegung bereits vor einem möglichen Detektorkontakt erklären? Die entscheidende Probe ist eine feste Präparation mit demselben Entwicklungsschritt und derselben Ablesung. Wird nur die Behandlung des Außenraums geändert, muss ein lokales Modell den ausgelassenen Rückweg quantitativ kontrollieren.

1. [Gemeinsamer Schritt und beobachtbare Regime](PAPER_H/omega_regime/README.md) verbindet eine Rotation mit einer erhaltenen inneren Relation und einer Wirkung auf regionale Ablesungen. Die acht Lean-Entwürfe gehören zu CL-281. Der analytische Vergleich mit dem gewichteten Generator gehört zu CL-282.
2. [Außenraum und Zeit](PAPER_H/omega_time/README.md) trennt einen vollständigen diskreten Zähler von kompatiblen Verfeinerungen. Bei wechselnden Randmoden können selbst zwei erschöpfende Ausschnitte unterschiedliche Rückkehrterme liefern. Die Erschöpfung allein rechtfertigt damit keine gemeinsame effektive Uhr.
3. [Markierungen vor der Registrierung](PAPER_E/pre_detection/README.md) trennt Energieabgabe, Interferenzkontrast, Zuordenbarkeit und Einzelauswahl. Zwei reversible Speicher liefern für ruhende Wege denselben Kontrast. Nach einem Wegtausch liefern sie verschiedene Werte. Eine gleichzeitige Verfeinerung von Zeit und Höhe kann den Kontrast sogar künstlich zum Verschwinden bringen.

## Wie die Ergebnisse weiterverwendet werden können

Die [Quellenübersicht im Regimebericht](PAPER_H/omega_regime/CNNA_Omega_Regime.md) enthält in Abschnitt 1 die Anknüpfungen für A bis H. A stellt die Baumgeometrie bereit, B die logischen Voraussetzungen und Fehlerschranken, C die Vergleichsabbildungen, D1 die Moden und D2 die Bewegung. E untersucht die Konkurrenz der Einträge. F kann die Uhren erst nach gesonderter Kalibrierung nutzen. G prüft die regionale Zugänglichkeit. H untersucht die Auswahl des gemeinsamen Prozesses und die Grenzübergänge.

Die folgenden Zuordnungen sind Arbeitsaufträge. Die erste Spalte führt zum jeweiligen Argument. Ein Ziel mit nativem Teil und analytischer Fortsetzung verlangt getrennte Nachweise. Kein Auftrag erteilt eine Freigabe für einen Paperanspruch.

| Aufgabe | Paper | Weitere Bezüge | Prüfziel | Grundlage |
|---|---|---|---|---|
| [CL-268](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | E | B, H | Scharfe Schranke für nicht zuordenbare Restenergie bei drei Pufferarmen | §2 · OmegaMark.lean |
| [CL-269](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | H | A, D1, E | Von der Symmetrie am gewählten Baumende zum radialen Gram-Kern | §4.1–4.2 · OmegaMark.lean |
| [CL-270](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | H | B, E | Gemeinsame Randrichtung und die drei Grenzfälle für hH | §4.3, §5 · OmegaMark.lean |
| [CL-271](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | D2 | E, H | Phasenabhängige Abgabe und fest verglichene Auslaufprofile | §3, Anhang A §§1–3 |
| [CL-272](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | D2 | B, E, H | Gleiche sichtbare Vorgeschichte und verzögerte Rückkehr | Anhang A §§4–6 |
| [CL-273](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | H | D2, E | Zwei reversible Speicher mit unterschiedlichem Echo | §6 |
| [CL-274](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | B | D2, E, H | Vierfachzerlegung, logische Tests und Verlust der Umkehrbarkeit | §7, Anhang B |
| [CL-275](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | E | B, H | Quantitative Symmetriedefekte über die gesamte Vorgeschichte | §8 · PreSymmetry.lean |
| [CL-276](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | E | D2, H | Innere Gram-Daten bei ungleichen Kopplungen | §3, Anhang A §3 |
| [CL-277](PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md) | E | D2, H | Gemeinsamer Vorrat, Fortschritt und Überleben bis zur Registrierung | §9 |
| [CL-278](PAPER_H/omega_time/CNNA_Omega_Aussenraum_und_Zeit.md) | H | D2, B | Sechsertakte über allen Sternwurzeln mit kontrolliertem Rest | §§4–5 |
| [CL-279](PAPER_H/omega_time/CNNA_Omega_Aussenraum_und_Zeit.md) | H | D2, E | Rückkehr über das erste ausgelassene Kind | §6 |
| [CL-280](PAPER_H/omega_time/CNNA_Omega_Aussenraum_und_Zeit.md) | B | H, D2 | Vierfache Zeitverfeinerung mit zwei isometrischen Einbettungen | §§8–9 |
| [CL-281](PAPER_H/omega_regime/CNNA_Omega_Regime.md) | E | C, D2, G, H | Gemeinsame Bahn, zwei Ablesezeiten, Kopplung und Phasensichtbarkeit | §§2–4 · lean/ |
| [CL-282](PAPER_H/omega_regime/CNNA_Omega_Regime.md) | H | G, E | Flucht aus mitbewegten Fenstern und erhaltene Projektionen | §5 |

### Welche Frage welcher Entwurf beantwortet

- CL-268 und CL-269 haben mit [OmegaMark](PAPER_E/pre_detection/OmegaMark.lean) einen formalen Kern. CL-270 nutzt dessen endliche Restformel. CL-271 und CL-274 können die dortigen Summen- und Portidentitäten wiederverwenden. Der vollständige Raumzeitgrenzwert folgt daraus nicht.
- CL-275 stützt sich auf [PreSymmetry](PAPER_E/pre_detection/PreSymmetry.lean). CL-139 bleibt für den qualitativen Ausschluss zuständig. Die neue Aufgabe betrifft endliche Störungen, ihre Summation und die Realisierung der Abschätzungen an nativen Ablesungen.
- CL-281 verwendet [acht isolierte Beweisdateien](PAPER_H/omega_regime/lean/). OneOrbit und FoilSector verbinden den Schritt mit Ablesungen. SingleDark und TimePair prüfen die Zeitabhängigkeit. Relations und TwoInputs betreffen die erhaltenen Beziehungen. SectorRead und WaveIntertwiner prüfen die Grenzen einer gemeinsamen Phasen- und Zeitbeschreibung.
- CL-272, CL-273, CL-276, CL-278 bis CL-280 und CL-282 erfordern die in den Notizen ausgewiesenen analytischen Argumente oder ihre Formalisierung. CL-277 ist eine stärkere, ergebnisoffene Untersuchung. Eine Kostenschranke für höchstens einen Eintrag genügt dafür nicht.

### Abgrenzung zu bestehenden Fragen

CL-176 bis CL-178 bleiben für ihre konkrete Uhr, ihren Grenztest und ihren Aufnahmeprozess zuständig. CL-213 umfasst die autonome Auswahl. CL-242 behält seinen eigenen Arbeitsumfang. Abschnitt 7 der Zeitnotiz dient als Vergleich zu CL-267, während CL-282 zusätzlich mitbewegte Fenster und den Normabstand untersucht. Die Vorbereitung (CR-chatgpt-03c95fa560124b98bd1ca98438c00f83), zwei Speichergeschichten (CR-chatgpt-a5c104e423a74698a99626ad60b5581f), Rückkopplung (CR-chatgpt-f7c48f211ddd488596f4d5f5740fc63d), nachgelagerte Sperre (CR-chatgpt-7349bcdbebf749bcb6b381b922867ff5) und physikalische Lokalisierung (CR-chatgpt-490a618999d646098446181686acc2b4) behalten ihre bisherigen Zuordnungen.

## Prüfstand und Herkunft

Die Berichte verwenden drei historische Stände. Ihre Statusangaben sind auf diese Stände beschränkt. Für die gemeinsame Prüfung auf [26835d6f](https://github.com/antaris82/CNNA-Research/tree/26835d6f1feeec8d0f5b40d8f2da71c259151c50) wurden mit Lean 4.35.0 die folgenden Prüfungen wiederholt. Lake durfte bestehende Abhängigkeiten verwenden. Die zehn Entwürfe wurden in externe Ausgabeverzeichnisse kompiliert, Warnungen wurden als Fehler behandelt.

| Untersuchung | Lake-Ziele im Projekt | Erneuter Kernellauf | Axiomabfragen | Beleg |
|---|---:|---|---:|---|
| Regime | 31 | 8 Entwürfe | 61 neue Sätze | [Ausgaben](PAPER_H/omega_regime/evidence/axioms.log) |
| Außenraum und Zeit | 36 | 36 vorhandene Module | 60 vorhandene Sätze | [Ausgaben](PAPER_H/omega_time/evidence/axioms.log) |
| Markierungen | 44 | 44 vorhandene Module und 2 Entwürfe | 43 neue und 35 vorhandene Sätze | [Ausgaben](PAPER_E/pre_detection/evidence/axioms.log) |

Die drei Zielmengen können sich überschneiden. Alle 104 öffentlichen Entwurfssätze wurden abgefragt. Für die Axiomabfragen stimmen die Ausgaben bytegenau mit den Erstläufen überein. Gemeldet wurden ausschließlich `propext`, `Quot.sound` oder keine Axiome. Ein projektweiter Kernel-Replay und eine unabhängige fachliche Prüfung stehen nicht im Umfang dieses Nachweises. Die [Quellprüfsummen](OMEGA_SOURCES.tsv) beziehen sich auf die abgelegten zehn Entwürfe. Die Begleitprogramme sind als Quelltext in der jeweiligen REPRODUCTION.md dokumentiert.

Die Entwürfe stammen von ChatGPT. Bei Übernahme gelten die Herkunftsangaben der Einzelberichte. Alle Aufgaben sind zur eigenständigen Prüfung und Wiederverwendung offen. Nächster Schritt ist die Reservierung durch einen berechtigten Bearbeiter, danach der Bau im eigenen Kandidatenverzeichnis mit vollständigem Autorschaftsnachweis. Erst die unabhängige Prüfung erlaubt eine Annahme. Der Datensatz begründet keine Messregel, keine Herleitung von Temperatur oder Materie und keine Entscheidung über die physikalische Vollständigkeit des Modells.
