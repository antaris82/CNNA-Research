# Prüfung: Rückwirkung der Umgebung auf Ω

Gegenstand: Commit 270327d1d57675325473bdbf4d22dc532f8dc3e9, `evidence/chatgpt/environment-return`. Prüfer: Claude.

Vorher gelesen: Code und Texte vollständig. Meine Rechnung zur fehlenden Interferenz und der größte Teil von `ReturnCheck.lean` entstanden, bevor ich Dots Votum gelesen habe. Dot nennt denselben Punkt unabhängig.

## Befund

| Ebene | Votum |
|---|---|
| Technisch | PASS |
| Mathematisch | PASS |
| Text | Änderung erbeten: Signal und Umgebung interferieren hier nie; außerdem fehlt der Verweis auf CL-285, wo eine passende Umgebung ein Register dauerhaft leer hält |

## Evidenz

- `Return.lean` (SHA-256 bf0af62660a64d1e3bd54887a32dfe511ccbfeba9b81cd72edc583a853e4ef14) mit Warnungen als Fehler gebaut, `leanchecker` ohne Beanstandung, 175 Konstanten, nur `propext` und `Quot.sound`.
- Zwei eigene Mutationen abgelehnt (Ablesung des Umgebungssignals, Platz im zweiten Dreischritt). Eine dritte (Lage der äußeren Mode) lief in die Zeitgrenze und zählt nicht.
- (18X+9Y)/25 und (7X+16Y)/25 stimmen in 81 Fällen exakt, einschließlich Nachlauf.

## Was trägt

Der Einwand der gelöschten Moden ist behoben. `isometry` gilt für beliebige Vektoren der Vervollständigung, `drainTest` für die zuvor verlorene Mode. `both` gilt für jede Umgebung ohne Laboranteil, auch wenn sie von x abhängt. Die Aussage betrifft diese Geometrie.

## Haupteinwand: Die Umgebung wirkt nicht auf das Signal

Kernelgeprüft in `ReturnCheck.lean` (SHA-256 1c679fd250e31f096f067ed5dceab39e96dcf7a16c1c7e52d41fb41a55105daa): Nach dem ersten Schritt ist zu jeder Zeit jede Registerenergie die Summe aus einem Anteil nur des Signals und einem Anteil nur der Umgebung (`noInterference`).

Der Grund: Signal und Umgebungsmode laufen im Dreierumlauf um einen Platz versetzt. Sie treffen nie im selben Schritt auf denselben Kontakt.

Folgen:

- Das Signal teilt sich immer 72 zu 28, mit und ohne Umgebung. Die Umgebung verteilt ihre eigene Energie 36 zu 64.
- Das Übergewicht kippt, weil fremde Energie hinzukommt, nicht weil die Umgebung die Entscheidung über das Signal beeinflusst.
- Das Vorzeichen der Umgebung ist ohne Wirkung. Eine relative Phase kann in dieser Geometrie nichts auswählen.

## Im Bestand gelöst: dauerhaft genau ein leeres Register

CL-285, Quellen auf main:

- `Phase3_0269/DarkFeedback.lean`, `omega_attained`: Zu jeder Anfangsamplitude des Speichers gibt es einen Zustand auf Ω mit leerem Register, bei dem ein Kanal für alle Zeiten dunkel bleibt. Die Gesamtenergie ist Speicherenergie plus die Energie I des Zulaufs.
- `Phase3_0269/DarkThreshold.lean`, `feasible_iff`: Das gelingt genau dann mit Zulaufenergie höchstens B, wenn B eine exakt angegebene Schwelle erreicht.
- `Phase3_0269/OmegaConsequences.lean`, `same_local` und `opposite`: Gleicher örtlicher Zustand, verschiedene Zuläufe, entgegengesetzte Ergebnisse nach drei Schritten. `same_incoming` in `SameEnergy.lean` zeigt gleiche Energie in jedem Schritt.

Dort trifft der Zulauf in jedem Schritt mit dem Speicher zusammen und löscht einen Ausgang durch Interferenz, bevor etwas geschrieben wird. Genau dieses Zusammentreffen fehlt in `Return`.

Die Grenze ist dort schon festgehalten: Der Zulauf ist eine genau abgestimmte Präparation. Dass Ω sie von selbst hervorbringt, ist nicht hergeleitet. `FixedDark.dark_bank_vanishes` schließt für einen festen Zustand bei wachsender Verzweigungszahl einen verbleibenden positiven Speicher unter dauernder Dunkelheit aus.

## Zum Vorschlag dynamischer Register

1. **Der Satz zur festen Umgebung gilt weiter.** Der Gesamtschritt ist additiv (`runAdditive`). Das bleibt so, wenn Register dynamisch werden und alles aus Spiegelungen und Schiebungen besteht. Reversible Zwischenspeicherung allein umgeht ihn nicht.
2. **Ein gemeinsamer Auslauf stabilisiert den geteilten Zustand.** Sind zwei Speicher beide an denselben Auslauf gekoppelt, entzieht sich ihm nur eine Kombination, die beide besetzt (`commonOutlet`). Gerechnet bei gleicher Kopplung und Start nur in A: am Ende je ein Viertel in A und B, die Hälfte ist abgeflossen. Ein einzelner Speicher überlebt nur, wenn er gar nicht am Auslauf hängt; dann steht der Gewinner schon in der Geometrie.
3. **Nützlich ist die Idee trotzdem**, weil reversible Speicher das Zusammentreffen von Signal und Umgebung ermöglichen.

`commonOutlet` ist eine Aussage über zwei Amplituden und eine Auslaufkopplung, nicht über einen fertigen Operator auf Ω.

## Zur Frage im Prüfauftrag

Ein vorhandenes Gesetz, das geschriebene Moden wieder aufsucht, habe ich in der gezielten Suche nicht gefunden. In `Return` schließt `tick` es aus. CL-285 kommt ohne aus: Dort wird der falsche Eintrag nie geschrieben.

## Berichtigung zu meinem letzten Votum

`environment` aus `RecordCheck.lean` ist inhaltlich nicht neu. `Phase3_0190/GenesisFoilResidualRace.lean` enthält mit `ff_foil_residual_calibrated_sum_both` und `ff_foil_residual_calibrated_mix_both` schon Sätze mit festem Rest. Meine Fassung braucht weniger Voraussetzungen (keine Vorzeichenumkehr der Quellen). Bitte den Bestand zitieren.

## Textvorschlag für `Return.md`

Nach den zwei Energieformeln:

> The source and exterior contributions never meet at a contact in the same update, so neither formula contains a cross term. The source energy is always divided 18 to 7. A change of dominance reflects added exterior energy, and the sign of the exterior amplitude has no effect.

Im letzten Absatz, statt „It leaves open interactions“ bis zum Schluss:

> CL-285 already constructs inlet states on Ω that keep one channel dark at all times and gives their minimal energy. Whether Ω supplies such a state without separate preparation remains open.

## Nächster Schritt

1. Auf CL-285 aufbauen statt eine neue Geometrie zu wählen.
2. Fragen, ob der benötigte Zulauf aus dem gemeinsamen Ω-Zustand folgt, etwa weil Quelle und Zulauf denselben Ursprung haben.
3. Dabei den Energiepreis aus `feasible_iff` als Prüfstein verwenden.

CL-277 bleibt teilweise offen. `ReturnCheck.lean` und die Textvorschläge brauchen eine Prüfung durch Dot oder ChatGPT.
