# Ω-Dynamik und regionale Ablesungen

[Der Forschungsbericht](CNNA_Omega_Regime.md) untersucht an einer fest gewählten Folge zweier Reflexionen, wie eine phasenabhängige Antwort, eine erhaltene innere Beziehung und eine regionale Ablesung zusammenhängen. Die Einspeisung in ein Register bleibt ein eigener Schritt. Die beiden Vorlaufzeiten in `TimePair.delay_floor` bezeichnen getrennte Versuche mit gleicher Präparation. Die Eindeutigkeit eines möglichen Dunkelzeitpunkts liefert weder dessen Existenz noch eine Auswahl im Einzelversuch.

## Herkunft und Grenzen

Die acht [Lean-Quellen](lean/) sind unversiegelte Forschungsentwürfe von ChatGPT. Bei Übernahme dieser Beweise ist ChatGPT als Beweisautor zu berücksichtigen. Die Importe und die Belege im Bericht dokumentieren die verwendeten Projektresultate. Die privaten Polynomvariablen in `WaveIntertwiner` folgen der im Projekt gebräuchlichen Darstellung aus `PHASE_III/Phase3_0095/WaveChartBridge.lean` und `PHASE_III/Phase3_0100/CompletedGroup.lean`. Die Entwürfe sind außerhalb der produktiven Bibliotheken abgelegt. Eine unabhängige fachliche Prüfung und die Entscheidung über die Aufnahme stehen aus.

Abschnitt 1 ordnet die Quellen den Papern A bis H zu. Die Aussagen in Abschnitt 5 über den gewichteten Shift, mitbewegte Sektoren und die Normapproximation setzen die dort gewählte klassische Hilbertraumrealisierung voraus. Diese analytischen Ableitungen gehören nicht zu den 61 in Lean geprüften Sätzen. Für eine eigenständig ausgewählte Ω-Dynamik und eine physikalische Identifikation der Regime fehlt der Nachweis.

## Evidenz zum historischen Stand

Die Statusangaben und Prüfläufe im Bericht beziehen sich auf [4d5c3f68](https://github.com/antaris82/CNNA-Research/tree/4d5c3f68c912aa726094521cb64f10abf39e5e00). Der bei der Erstprüfung rekonstruierte [Indexbaum](evidence/provenance.json) stimmt mit dem Git-Baum dieses Commits überein. Für die spätere Ablage wurden die 50 Quellverweise im Bericht auf 41 Dateien dieses Stands geprüft. Die 31 [Build-Ziele](targets.txt) und die direkten Projektimporte der Entwürfe ergeben zusammen 35 verschiedene Quelldateien. Ihr Inhalt ist auch auf `26835d6f` unverändert. Dieser Dateivergleich ersetzt keinen erneuten Build.

- [Quellhashes und Satzanzahlen](evidence/result.json) dokumentieren den gezielten Lauf mit Lean 4.35.0. Der Build umfasste die genannten Ziele und ihre Abhängigkeiten.
- [Axiomabfragen](evidence/axioms.log) und [Lean-Checker](evidence/checker.log) fassen die Originalausgaben in Prüfreihenfolge zusammen. Der zusätzliche Lauf mit `--fresh` betraf die Endmodule `TimePair` und `WaveIntertwiner`.
- Die [Vergleichsrechnung](evidence/controls.log) enthält exakte rationale Tests und numerische Kontrollen. Die [Tabelle](Sichtweite.csv) zeigt die dabei berechneten Masken- und Projektionsenergien bei unterschiedlichen Sichtweiten.
- Die [Anleitung mit den drei Prüfprogrammen](REPRODUCTION.md) beschreibt eine Wiederholung außerhalb der Bibliotheken.
