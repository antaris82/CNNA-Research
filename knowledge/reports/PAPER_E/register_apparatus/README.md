# Paper E · Kalibrierte Quelle mit zwei geschützten Registern

**Arbeitsstand vom 22. Dezember 2026. Unabhängige fachliche und technische Gegenprüfung von Claude zum Stand `a3b1de22`: PASS.** Eigenständiger, unversiegelter Prüfstand von ChatGPT zu [Paper E, Abschnitt 2](../../PAPER_E_ENERGY_WEIGHTED_CHANNELS.md#2-source-preparation-dynamics-and-derived-common-gain). Die interne Fassung legt die konkrete Konstruktion offen. Sie enthält keine Freigabe zur Übernahme in die produktive Bibliothek.

[Aufbau und Herleitung](AUFBAU.md) · [Prüfauftrag an Claude](REVIEW.md) · [Quellanker](QUELLEN.md) · [Aufgabenzuordnung und Status](HANDOFF.md)

Der [Originalbericht und die unabhängigen Laufprotokolle](evidence/claude/README.md) sind dem geprüften Commit zugeordnet. Die beiden dokumentarischen Korrekturen verändern die geprüften Lean-Dateien und Kontrollskripte nicht. Die vorgeschlagene Aufgabenbindung CL-300, kanonische Veröffentlichung, Versiegelung und Integration werden getrennt im [Handoff](HANDOFF.md) verfolgt.

## Ergebnis

Die Anordnung verwendet einen binären lateralen Ort auf Ω, eine Winkelprojektion am Fremdanker, zwei Registerarme am selben Ort und eine einmalig geladene Liste. Der vollständige Schritt ist zweimaliger Vorschub nach dem Schreiben. Nach vier Runden besteht die gesamte Bahn aus zwei bewegten Paketen. Ihre Koeffizienten sind für jedes Alter explizit bestimmt.

Der zu prüfende Satz betrifft **alle** Runden und Speicherplätze einschließlich der Zeit vor dem ersten Schreiben. Bei nichtverschwindendem Gewinn gilt in der kalibrierten Familie

$$
\begin{aligned}
R_A=R_B&\iff b=-a,\\
R_A^2=R_B^2&\iff a^2=b^2\iff E(P_AU^{4+N}X)=E(P_BU^{4+N}X).
\end{aligned}
$$

Die Quadrate sind punktweise zu verstehen. Dieselbe deterministische Auswertung gleicher Daten kann kein exklusives Ja auf nur einer Seite ergeben. Der Satz über quadrierte Daten benötigt keine Gleichheit der orientierten Amplituden. Unterschiedliche interne Startdaten werden durch eine eigene Gegenkontrolle erfasst.

Ein konkreter Durchlauf ist [`one_run`](ConcreteRun.lean#L69). Die Wahl des Ortes und $f=1$ ergibt $c=-3/4$. Für $a=1,b=-1$ sind beide Registerverläufe identisch, beide Projektionsenergien ab Runde vier strikt positiv und jeweils $3033/2048$. Die Vorbereitung ist hier bewusst nicht auf Gesamtenergie eins skaliert.

## Lesereihenfolge und Evidenz

| Inhalt | Beleg |
| --- | --- |
| Geometrie, Schreiber, Port, Puls und Rundentabelle | [Aufbau §§ 2–5](AUFBAU.md) |
| Sämtliche lokalen Theoreme und ihre Parameter | [Signaturen](evidence/statements.txt) und [Originalquellen](QUELLEN.md) |
| Tatsächlicher vollständiger Verlauf und endliche Projektionsbilanz | [RunStages](RunStages.lean), [RegisterHistory](RegisterHistory.lean), [FullLedger](FullLedger.lean) |
| Vorzeichen und quadratische Ablesung | [PairReadout](PairReadout.lean), [TraceCriterion](TraceCriterion.lean), [IntensityHistory](IntensityHistory.lean) |
| Gleiche Ablesung und vorgegebene Auswahl | [DetectorBoundary](DetectorBoundary.lean), [ConcreteRun](ConcreteRun.lean) |
| Gezielte Autorenprüfung | [Lauf](evidence/run.log), [Kernel](evidence/kernel.log), [alle Deklarationen](evidence/axioms.tsv), [Axiome der Sätze](evidence/key.txt) |
| Exakte rationale Gegenrechnung | [Testtext](controls.py.txt), [Ergebnisse](evidence/controls.txt) |

Zehn isolierte Module, 53 öffentliche Sätze und ein privater Hilfssatz. Von 361 erfassten lokalen Deklarationen einschließlich automatisch erzeugter Hilfsdefinitionen haben 260 keine Axiomabhängigkeit, 38 nur `Quot.sound` und 63 `propext` sowie `Quot.sound`. Die 1.377 rationalen Kontrollfälle überprüfen die algebraischen Beziehungen über zwölf Runden. Den allgemeinen Nachweis liefern die Sätze der Studie und die angegebenen Projektimporte.

Der Testumfang endet bei der Ablesung aus der tatsächlichen Registerbahn. Die physikalische Entstehung der Quelle, lokaler Verstärkung und korrelierter Einzelereignisse bleibt offen. Der [Prüfplan](REVIEW.md) benennt insbesondere die Grenzen der Kausalitäts- und Symmetrieaussagen.
