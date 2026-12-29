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
  *Berichtigung:* In der ersten Fassung dieses Berichts (`6308f64e`) galt das nicht ganz. Die je eine Seite langen Prüfanhänge von B.1 und C.1 und das Literaturverzeichnis von D.1 hatte ich in diesem Durchgang ausgelassen. Sie sind jetzt nachgelesen, ohne Befund.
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

# Nachtrag: Abgleich mit dem Bericht von Inkognito-Claude

Er hat nur die PDFs gesehen. Ich habe seine Punkte an Quellen und Protokollen geprüft.

| Punkt | Ergebnis |
|---|---|
| Zweimal „95 declarations“ in D.1 | **Zufall, kein Kopierfehler.** Beide Axiomprotokolle neu ausgezählt: 8/67/20 bei `de86908b`, 4/53/38 bei `e4b806a0`. Kein Name kommt in beiden vor. |
| D.3 und D.4 auf Commit `529867eb` | **Kein Mangel.** Alle je 53 verlinkten Lean-Dateien sind auf `main` (`1f91a212`) bytegleich. Dasselbe gilt für die 203 Dateien, die A.2 bei `a289477c` verlinkt. |
| `q` als Index statt als Kinderzahl | **Trifft zu.** A.2 II.3 und D.2 §19 haben `q+2` Kinder. Die Breitenzeile in Z.1 nennt diese Ausnahmen nicht. |
| `a_q` und `A_b` in A.2 | **Trifft zu.** Dieselbe Größe: in Lean ist `A_b` = `cl104A b` = 1−8λ(1−λ) mit λ für das Paar `b+2`, `b+3`. Ein Halbsatz genügt. |
| Zusage der Namensnennung in A.2 | **Kein Widerspruch.** A.2 schreibt „We want each contribution credited“. Y.1 erlaubt die Nennung im Bericht schon heute, `CONTRIBUTING.md` regelt sie. Das Protokollfeld für einen vierten Autor fehlt weiterhin und steht offen in Y.1. |
| Unäre Tripel lassen genau 0 und −1 aus | **Richtig**, von Hand bestätigt. A.1 lässt die Frage offen. Gute Einstiegsaufgabe: kurzer Beweis, in Lean noch zu formalisieren. |
| `Nat` und `Classical.choice` in Vergleichen | Offen benannt, außerhalb der nativen Bibliothek. Kein Handlungsbedarf. |
| `QStar` nirgends erklärt | Trifft nur halb zu. A.1 §17.3 nennt `QStar` den rationalen Körper des abzählbar verzweigten Baums. |
| „Rotor“ in F.1 §5.1 | Trifft zu, das Wort steht dort einmal und ohne Erklärung. „Rotation“ genügt, nächste Ausgabe. |
| Zusätzliche Kernfragen, Commit-Tabelle, einheitliche Buchstaben, „Photonics“, Einstieg | Geschmack oder neuer Inhalt. Nächste Ausgabe oder Website. |
| Offene Literaturstellen | Lu–Tjoa–Cirac: Titel, Autoren und Nummer stimmen. Ai u. a.: Titel, Autoren und Aussage zur Monotonie stimmen. Ouaknine–Worrell, Korollar 6 steht auf S. 11 und trägt die Schranke in E.2. Die Abschnittsnummern bei Neumaier–Stör habe ich nicht geprüft. |

## Liste für S1

1. **A.2 II.3:** „converge in norm“ → „converge strongly“.
2. **A.2 §8.4:** „Here \(A_b\) is the real transfer amplitude“ → „Here \(A_b\) is the real transfer amplitude, the \(a_q\) of §6.4 at \(q=b+2\)“.
3. **E.2 §5.3:** „In a candidate extension“ → „In an extension“.
4. **Z.1 §1.1, Zeile „Width“:** ergänzen: „In A.2, Appendix II.3, and D.2, §19, the letters \(q,w\) are indices and the actual widths are \(q+2,w+2\).“

Keine der vier Stellen ändert eine Aussage.
