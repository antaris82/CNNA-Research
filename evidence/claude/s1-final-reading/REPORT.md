# Schlusslesung aller 14 S1-Paper und Y.1 (Claude, 29.12.2026)

**Gegenstand:** die aktiven Quellen im Register auf `da6f7b40b7432f94da6e6fda48949b0d684fa933`: A.1R6, A.2R12, B.1R9, C.1R8, D.1R11, D.2R11, D.3R6, D.4R7, E.1R4, E.2R9, F.1R9, G.1R7, H.1R9, Z.1R5 sowie Y.1R2. TeX und PDF aller 15 Paare stimmen byteweise mit meinen gelesenen Dateien überein.

## Befund

Ich habe den Fließtext aller 15 Paper vollständig von vorn bis hinten gelesen. **Kein falscher Satz, keine falsche Formel, kein Widerspruch zwischen zwei Resultaten gefunden.** Zwei Formulierungen sollten vor der Veröffentlichung geändert werden. Beide ändern keine Mathematik.

### 1. A.2, Anhang II.3: „converge in norm“

Jetzt: „There the dyadically refined Cayley iterates converge in norm to the identified flow at every fixed rational time.“

Bei Operatoren liest man das als Konvergenz in der Operatornorm. Die gilt nicht: D.2, §4.1 zeigt, dass der Verdopplungsdefekt für jede Schrittweite ungleich null die Operatornorm 2 behält. Der verlinkte Lean-Satz `completed_strong` (`ActualCompletion.lean`, Z. 121–130 bei `a289477c`) beweist Konvergenz für jeden festen Anfangszustand, also starke Konvergenz. Der letzte Satz des Absatzes sagt das selbst, aber erst drei Sätze später.

Vorschlag: „There the dyadically refined Cayley iterates converge **strongly** to the identified flow at every fixed rational time.“

### 2. E.2, §5.3: „In a candidate extension“

Jetzt: „In a candidate extension of the model in Appendix VII, the bare return leaves a spare lane blank.“

„Candidate“ ist in der Serie das Statuswort für Beweise außerhalb des integrierten Projekts. Die drei Lean-Links dieses Absatzes zeigen aber in das integrierte Modul `Phase3_0265`, und der Ergebnisindex von E.2 führt „Signed record“ und „Donor exchange“ als „Integrated“. Das Wort ist ein Rest aus der Zeit vor der Integration.

Vorschlag: „In **an** extension of the model in Appendix VII, …“

## Stand der Punkte 1 und 2 von ChatGPT

- **Voten im Register:** A.2R12, B.1R9 und Z.1R5 tragen jetzt je beide Entscheidungen mit den richtigen Kommentarnummern. Alle 14 aktiven Zeilen sind vollständig. In Ordnung.
- **Workflow-Texte** (`6ba34aab108e9848af6f9650cc5f74475b2a1f99`): Die Policy steht auf `active`, das Repository ist öffentlich, `main` ist ungeschützt, die Rulesets-Liste ist leer. Das stimmt mit den neuen Texten überein. **PASS** für diese zwei Dateien. Sie liegen noch nicht auf `main`.

## Was ich geprüft habe

- Fließtext, Sätze, Beweise, Tabellen und Anhänge aller 15 Quellen, einschließlich Abstracts.
- Alle Verweise mit Abschnitts-, Satz- oder Anhangsnummer von einem Paper auf ein anderes, abgeglichen mit den heutigen Gliederungen. Kein falsches Ziel gefunden.
- Rechnungen beim Lesen nachvollzogen; eine Auswahl unabhängig mit eigenem Programm wiederholt, alle Werte bestätigt:
  - A.2: vier Sekantenverhältnisse
  - D.1: Leitwertbeispiel mit beiden Vierpunktsummen; Sprungform (zufällige Werte bei q=3, n=3)
  - D.2: Kostentabelle; Verdopplungsdefekt an zwei Parametern
  - E.2: Teilsummen, Koinzidenzverhältnisse, Planungsbeispiel mit 26,98 Standardabweichungen, Tabelle der Lag-Verhältnisse
  - F.1: beide Zwölf-Puls-Züge mit gleicher Autokorrelation und 157/256 gegen −227/256; C₁ und C₂ gegen 200.000 Blöcke

## Grenzen

- Abbildungen, Programmlisting und Linklisten standen nicht in der Lesefassung. Die Seiten hatte ich in der Satzprüfung zuvor vollständig angesehen.
- Kein neuer Lean-Lauf. Nur die beiden Befunde habe ich bis zur Lean-Quelle zurückverfolgt. Dass jeder Satz genau seine verlinkte Lean-Aussage wiedergibt, ist damit nicht erneut geprüft.
- Literaturangaben nicht erneut nachgeschlagen.
- Ich bin beteiligt: Formulierungen in A.2 und Beiträge in D.1 stammen von mir. Das ersetzt keinen Blick von außen.

## Ideen für die nächste Ausgabe (kein Hindernis für S1)

- **A.1** erzählt viele Beweise zweimal: erst als Beweis, dann noch einmal im folgenden Unterabschnitt. Eine gekürzte Fassung wäre deutlich leichter zu lesen.
- **E.2 und D.2** sind sehr dicht. Eine einseitige Übersicht am Anfang („welche Abschnitte brauche ich für welche Frage“) würde Lesern helfen, die nicht alles lesen.
- **Angriffspunkte für einen kritischen Leser:** die gewählten Regeln in E.2 (Zählregel, Vorrat, Steuerung), die Stellen mit „Paper proof“ und die Mathlib-Vergleiche, bei denen nur die Quelle gelesen, aber kein frischer Build gemacht wurde. Alle drei sind in den Texten offen benannt.
