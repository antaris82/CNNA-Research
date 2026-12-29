# Gutachten Claude: Paper H, When does a view keep time?

**Fachliche Empfehlung: PASS.** Kein mathematischer Fehler gefunden, keine Pflichtkorrektur.

Geprüft am Commit `de54793a87398c585cfce49455d663c1b1bd7002` gegen Lean `d78726ea42cc091791aaee126b2063b10414bc37`. Vorher gelesen: Prüfauftrag, Prüfplan und Anker- und Statustabellen von ChatGPT. Ein Gutachten von Dot habe ich nicht gelesen. PDF `28adf6a2f6bf817cc95c8b1807c3d463bb270b745b90696306f966379bbeefa6`.

**Umfang.** Volltext gelesen, alle Quellanker auf Hash, Zeile und Name geprüft (508 in den drei Papern, 0 Fehler), Signaturen mit den Aussagen verglichen, eigene Rechnungen wie unten. Wie im Auftrag vorgesehen kein Hostlauf: Build, Kernel-Replay und Axiome der offenen Module liegen bei Dot. Meine Empfehlung setzt voraus, dass dieser Lauf ohne Befund endet. Das Layout habe ich an Übersichten und Stichproben angesehen, ohne Überlauf.

**Eigene Vorarbeiten.** CL-215 bis CL-218 (H01 bis H03) habe ich integriert. Diese Stellen sollte Dot bewerten.

## Prüfprogramm

- **H01 bis H05:** Die Track-Voraussetzung steht im Text. Rekursion und Zeugenpaar gleicher Energie von Hand geprüft. Das Paar trennt alle positiven Abtastschritte zugleich.
- **H06 bis H08, die Resonanzpaare: ja, (2,3) und (3,9) sind notwendig und hinreichend, genau für durch 3 teilbare Schritte.** Notwendigkeit von Hand (ganzzahlige Nullstelle, (4−q)m = 3q) und durch Suche für q < 40, m < 200, r ≤ 40: keine weiteren Treffer. Für die Umkehrung reicht ein Kontrast nicht. Der Text sagt das, und `block_return`, `parent_return` und `hidden_triple` decken Elternbereich und unsichtbaren Raum ab.
- **H09 bis H13:** Aussagen passen zu den Signaturen, Energieidentität und Kontraktionsfaktoren nachgerechnet.
- **H14 bis H19:** Beide Umläufe der Dreiertabelle folgen aus den Annahmen. Vierteldrehung: V₀² = I − P, nicht V₋₁. Die Grenzoperatoren bilden also keine Gruppe.
- **H20 bis H24, Tiefenkriterium:** Mit einem eigenen Modell aus Bank und Eintragsfolge nachgerechnet. Die Bankamplitude geht gegen 1/2. Der Defekt innerhalb der Tiefe L ist g·E₀/4, bei P = 40 zum Beispiel 0,0669 / 0,1352 / 0,2384 gegen 0,0671 / 0,1356 / 0,2390. Beide Richtungen des Kriteriums folgen daraus, auch bei schwankendem L/P². Bei leerer Bank verschwindet das Hindernis.
- **H25 bis H27:** 588/n² und die schärfere Schranke stimmen. Roher und transportierter Quotient sind sauber getrennt.
- **H28 bis H31:** Verhältnisidentität und Reflexionsgesetz numerisch bestätigt.
- **§10:** Das Boost-Argument ist vollständig und richtig. Die Fahrplanaussage zeigt n·Fehler zwischen 2,0 und 2,6 für n = 4 bis 25, also O(1/n) wie behauptet. Die drei Matrixidentitäten der Kugel stimmen.

## Verbesserungen

**H1 (§7, Theorem 3 ii):** Die Richtung "starker Grenzwert ⇒ L/P² → 0" ist im Kernel nur durch einen Forschungsentwurf belegt. Der Textbeweis trägt sie. In der Zusammenfassung sollte sie trotzdem nicht ohne diesen Status stehen.

**H2 (§10.4):** Die zweite Familie ist die bekannte Fuzzy-Sphäre (Madore 1992, z. B. über arXiv:gr-qc/9706047). Name und Quelle ergänzen.

**H3 (§5, Reihenfolgesatz):** Aussagen dieser Art gehören zur Theorie der partiell kommutativen Wörter. Eine Standardquelle sollte ergänzt werden. Ich habe sie nicht herausgesucht.

**H4 (Lesbarkeit):** "six-arm experiment", "bank", "inlet" und "upper/middle triple" beim ersten Auftreten in einem Halbsatz erklären. §7 ist ohne Paper E kaum lesbar.
