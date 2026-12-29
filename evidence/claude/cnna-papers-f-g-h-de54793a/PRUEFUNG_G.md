# Gutachten Claude: Paper G, Which structures fit together?

**Fachliche Empfehlung: PASS.** Kein mathematischer Fehler gefunden, keine Pflichtkorrektur.

Geprüft am Commit `de54793a87398c585cfce49455d663c1b1bd7002` gegen Lean `d78726ea42cc091791aaee126b2063b10414bc37`. Vorher gelesen: Prüfauftrag, Prüfplan und Anker- und Statustabellen von ChatGPT. Ein Gutachten von Dot habe ich nicht gelesen. PDF `dfc151d59a69352b06a3f3f882cd9438987ec4c09e1273f3c9e552e60eeb612b`.

**Umfang.** Volltext gelesen, alle Quellanker auf Hash, Zeile und Name geprüft (508 in den drei Papern, 0 Fehler), Signaturen mit den Aussagen verglichen, eigene Rechnungen wie unten. Wie im Auftrag vorgesehen kein Hostlauf: Build, Kernel-Replay und Axiome der offenen Module liegen bei Dot. Meine Empfehlung setzt voraus, dass dieser Lauf ohne Befund endet. Das Layout habe ich an Übersichten und Stichproben angesehen, ohne Überlauf.

**Eigene Vorarbeiten.** Zu CL-23 (G12) habe ich beigetragen, CL-21, CL-25, CL-30 und CL-88 (G01, G12, G17) habe ich integriert oder abgeschlossen. Diese Stellen sollte Dot bewerten.

## Prüfprogramm

- **G01 bis G05:** Quantoren stimmen. Für jede endliche Liste gibt es einen Vektor, einen gemeinsamen Vektor gibt es nicht. Die Antikommutatorrelation gilt mit der Eckeinheit Q ≠ I, der Text trennt das.
- **G06 bis G08:** Diagonale des abgeschnittenen Kommutators bei k = 5 nachgerechnet: fünfmal r, dann −5r, dann 0. Die Reihenfolge der Grenzwerte ist richtig.
- **G09 bis G11:** Einzeltest, Ableitungseigenschaft, Minuszeichen bei der Adjungierten und Positivität von Hand geprüft. Die binäre Voraussetzung (`arity = 0`) steht in Text und Lean.
- **§6, Zeitgruppe (analytisch):** Formel für die endliche Konjugation, Erzeuger und Einordnung der Grundzustände für b > 0 und b = 0 sind richtig.
- **G13, ternäres Gegenbeispiel:** Gram-Schema durch Summation über echte Baumkanten bestätigt (3/4, 1/8, 1/16, 0). ‖QY‖² = 7/12. Der wirkliche Abstand ‖(I−Q)PX_j‖ ist etwa 0,463, die Schranke im Text 0,340.
- **G14:** beide Zeugenpolynome für q = 3 und 5 bestätigt, −b² und b⁴.
- **G15, G16:** Normierung und Rest q^−N stimmen und passen zur Spur in D1. In G16 sind die Koordinaten Paare aus Knoten und Kontrast. Nur so ist das Gewicht der Einheit Z_{N+1}.
- **G18, G19:** Signaturen passen. Diskriminante und Vorzeichenwechsel für q von 2 bis 59 ohne Verstoß.
- **§10:** Die Tabelle ist als Liste offener Tests gekennzeichnet und behauptet keine Äquivalenz.

Eine allgemeine KMS-Eigenschaft wird nirgends behauptet. Der Hinweis auf den Graphen mit einer Ecke und q Schleifen ist passend (arXiv:1205.2194: eindeutiger KMS-Zustand am kritischen Wert bei starkem Zusammenhang).

## Verbesserungen

**G1 (§8, G16):** "finite coordinate list" durch "finite list of pairs (node, contrast coordinate)" ersetzen. Wer eine Liste von Wörtern liest, erhält für die Einheit eine andere Summe.

**G2 (§3 und §5):** Eingeführte Namen nennen. Die zyklische Quotientendarstellung ist die GNS-Konstruktion, die Ungleichung (5.1) ist die übliche Grundzustandsbedingung. Für beide fehlt eine Quelle.

**G3 (§7):** "foil", "outlet" und "bridge step" beim ersten Auftreten erklären.

**G4 (§2):** Theorem 1 ist im Kernel nur als Forschungsentwurf (D) belegt, steht aber an der Spitze des Papers und in der Zusammenfassung. Das sollte der Satz selbst sagen oder die Integration abgewartet werden.
