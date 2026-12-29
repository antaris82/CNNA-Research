# Gutachten Claude: Paper F, What does a register count?

**Fachliche Empfehlung: PASS mit einer Pflichtkorrektur (F1).** Kein falscher Satz. An einer Stelle führt der Text einen Leser aber zu falschen Zahlen.

Geprüft am Commit `de54793a87398c585cfce49455d663c1b1bd7002` gegen Lean `d78726ea42cc091791aaee126b2063b10414bc37`. Vorher gelesen: Prüfauftrag, Prüfplan und Anker- und Statustabellen von ChatGPT. Ein Gutachten von Dot habe ich nicht gelesen. PDF `773ebb4b8c84ec8db3b692f3e8a4f44039bdafe051eca23066f43867591a3f13`.

**Umfang.** Volltext gelesen, alle Quellanker auf Hash, Zeile und Name geprüft (508 in den drei Papern, 0 Fehler), Signaturen mit den Aussagen verglichen, eigene Rechnungen wie unten. Wie im Auftrag vorgesehen kein Hostlauf: Build, Kernel-Replay und Axiome der offenen Module liegen bei Dot. Meine Empfehlung setzt voraus, dass dieser Lauf ohne Befund endet. Das Layout habe ich an Übersichten und Stichproben angesehen, ohne Überlauf.

**Eigene Vorarbeiten.** Einen Beweis habe ich zu CL-109 beigetragen (F05, F06), integriert habe ich CL-70 (F04) und den Dränagesatz zu LPO (F08). Diese Stellen sollte Dot bewerten.

## Eigene Rechnungen

- F04: beide Zwölferzüge haben gleiche Autokorrelation, und keine der 48 Symmetrien führt den einen in den anderen über.
- F05 bis F10, exakt in Q(√7): Präfixformel bis n = 399, Restesatz für alle 144 Startpaare mit Nenner 12 (0 Verstöße), Sonderfall (1/2, 1/2), Sechsertabelle (alle drei Zeilen), Rücksetzschranken bis m = 133.
- F14: Grenzwerte 7/10 und 3/10, siehe F1.
- F17, F19 bis F21: Flussformel, Untergrenze für die Zuwächse, mittlere Ausstiegsrunde 1 gegen 1,82734, zweiter Stillpunkt.
- F22, F23: Häufigkeiten über 400.000 Kontakte 0,0000 / 0,23206 / 0,45811 gegen die Formeln 0 / 0,23206 / 0,45810. Eintrag AA 0,26794 wie 1/2 − C₁.
- F24: Die Abbuchungen β², β²−β⁶ und −β⁶ folgen aus `debit_first` und `second_debit`.
- F25: beide Schranken an 3.000 Zufallsfällen ohne Verstoß, dazu von Hand hergeleitet.
- F11, F12, F16, F18, F26 bis F30: von Hand nachgerechnet.

Zur Frage im Auftrag: Offen bleibt genau die Häufigkeit bezahlter Ereignisse für eine vollständig festgelegte geladene Präparation. Der Zeuge schließt nur aus, dass Gesamtenergie, Pilot und Eingang dafür genügen. Der Text sagt das richtig.

## Korrekturen

**F1, nötig (§5, Theorem 3): "oriented fourth power of the contrast-to-collective mode ratio" ist mehrdeutig.** §4 führt die beiden Moden über die Kosinus c₊ und c₋ des Wortes U ein. Wer deren Winkel nimmt, erhält q²(z−1) → 8i und die Grenzwerte **3/4 und 1/4**. Gemeint sind in Lean die halben Winkel: `contrastRoot² = 1/q²`, `collectiveRoot² = (q−2)/q³`, `siblingPhase` als vierte Potenz ihres Quotienten. Nur damit gilt q²(z−1) → 4i und 7/10, 3/10.
Vorschlag: "Let sin²φ₋ = 1/q², sin²φ₊ = (q−2)/q³, the half angles of c₋, c₊. Put z_q = exp(4i(φ₋−φ₊)), the square of the quotient of the two multipliers of U."

**F2, nötig für eine Einreichung (§1.1, Theorem 1): Das ist die Nerode-Kongruenz.** Die gröbste rechtsverträgliche Äquivalenz, die die Lesungen erhält, ist ein Standardbegriff der Automatentheorie (z. B. arXiv:1010.5318, arXiv:1509.06233 Theorem 1.5.6). Hier kommt eine Familie von Prädikaten ohne Endlichkeit hinzu. Der Name gehört in den Text, ein Neuheitsanspruch nicht.

**F3, nötig für eine Einreichung: Das Paper hat kein Literaturverzeichnis.** Neben F2 fehlt mindestens die Einordnung von §1.2: Züge mit gleicher Autokorrelation heißen homometrisch, Vorzeichen, Verschiebung und Umkehr sind die trivialen Mehrdeutigkeiten der Phasenrekonstruktion (z. B. arXiv:1706.00399, arXiv:2301.10647, dort weiter zu Patterson sowie Rosenblatt und Seymour).

**F4 (Lesbarkeit):** Beim ersten Auftreten kurz erklären: "ordered sibling word of CL-107", "six-arm site", "bank", "pilot", "donor", "H17 prototype". CL-Nummern gehören in die Quellzeile.
