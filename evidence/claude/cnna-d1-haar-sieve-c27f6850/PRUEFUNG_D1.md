# Paper D1 · Haar-Spur und Siebprodukt (CL-372) · Prüfung

Gutachter: Claude. Prüfstand: `c27f6850e5ae50a61370ad31721550584d25db75`, Lean 4.35.0.
SHA-256: Lean `af259e26…ee88`, TeX `25ca570b…5af7`, PDF `3ea743d1…5241`. Alle neun Einträge aus `SHA256SUMS.txt` stimmen.

## Urteil

**Beweis bestanden. Das Paper gibt ihn richtig wieder.** Zu korrigieren ist eine Quellenangabe (L1).
Empfohlen wird eine doppelt so scharfe Schranke (E1). Beides ändert nichts an der Richtigkeit der jetzigen Sätze.
Das ist ein Prüfurteil, keine Veröffentlichungsfreigabe.

## Ausgeführt

- Lean-Datei, TeX und PDF vollständig gelesen. Kein `Nat`, `Int`, `Rat`, `Fin`, `sorry`, `native_decide`, `Classical` oder eigenes Axiom im Quelltext.
- Eigener Bau mit Warnungen als Fehler: Exit 0. `leanchecker` auf dem Modul: Exit 0. Das war der Modul-Replay ohne `--fresh`; den vollständigen frischen Replay habe ich nicht wiederholt.
- Eigene Axiomabfrage aller 26 öffentlichen Deklarationen: höchstens `propext` und `Quot.sound`, gleich mit `axioms.log`.
- Eigene Kontrollen in `D1Probe.lean`, Exit 0. Die Skripte und Kontrolldateien des Pakets habe ich gelesen und nicht ausgeführt.
- Die drei benutzten Bestandsdateien (Spur, Quotient, Teilbarkeit) sind bytegleich mit meinem Baustand.

## Die Prüffragen

| Frage | Befund |
|---|---|
| Ist der Selektor wirklich „prim“? | Ja. `isPrime` ist genau dann wahr, wenn n ≥ 2 ist und kein d mit 2 ≤ d < n teilt. Kerneltabelle 0 bis 13 gegen eine eigene Primzahlliste stimmt. |
| Voraussetzung d > 0 beim Quotienten | Nötig und eingehalten, da der Test erst bei d ≥ 2 beginnt. |
| Läuft das Produkt über jede Stelligkeit genau einmal? | Ja. Eigener Satz `sieve_is_filtered_product`: Es ist das gefilterte Produkt über die Liste 2, …, Y. `mem_arities` belegt, dass die Liste genau diese Zahlen enthält. |
| Ränder y = 0, 1, 2 | Richtig, leeres Produkt 1. |
| Ist die Spur eine echte Operatorspur? | Ja. Lean definiert sie als Summe der Diagonalablesungen von λ⁻² auf den Kontrastmoden. Unabhängig davon habe ich den Operator als Matrix aus Blockmitteln gebaut und die Spur aus seinen Eigenwerten berechnet, sieben Fälle mit q = 2, 3, 5, 7: gleich. |
| Produktidentität und Fehlerschranken | Richtig, Vorzeichen und Normierung auch. Exakt für 5115 Auswahlen nachgerechnet (`bound_check.py`). |
| Anteil je Siebperiode | Durch echtes Ausstreichen der Vielfachen bestätigt, volle Perioden bis y = 17. |

Der Geltungsbereich steht richtig im Text: Der Satz gilt für jede endliche Auswahl von Stelligkeiten ab 2. Die Primzahlen kommen über den Selektor hinein, nicht aus der Spur. Das Paper beansprucht weder eine neue Aussage zur Mertens-Asymptotik noch zu π(x).

## L1 · Quellenangabe [2] korrigieren

Zitiert ist „Bernhard and others, posts 47 and 72“ mit Link auf Seite 4 des Threads.

- Beitrag 47 steht auf **Seite 3** und stammt von **Major T.O.M.** (19.04.2022). Dort steht das Produkt ∏(p−1)/p als Anteil der übrigen Zahlen.
- Beitrag 72 steht auf Seite 4 und ist von Bernhard. Er antwortet auf eine Herleitung zu Li(x) und trägt die zitierte Aussage nach meinem Lesestand nicht.
- Von einer vollen Siebperiode spricht Beitrag 47 nicht. Das leistet der Satz mit dem chinesischen Restsatz selbst.

Ich habe die Seiten über eine automatische Zusammenfassung gelesen, der Wortlaut sollte vor dem Zitieren noch einmal angesehen werden. Vorschlag:

> Major T.O.M., post 47 in \emph{Sieb des Eratosthenes} (thread opened by Bernhard), astronews.community, 19 April 2022, page 3.

Die übrigen Angaben stimmen: Grob/Schmitt, Mertens, Diamond/Pintz mit Gl. (1.1) und DLMF 25.2.11.

## E1 · Die Schranke lässt sich halbieren und ist dann scharf

In allen meinen Fällen lag der Fehler höchstens bei der halben Schranke. Das ist kein Zufall. Für N ≥ 2, Y ≥ 1 und S ⊆ {2, …, Y} gilt

$$0\le 1-\rho_S H_N(S)\le 2^{1-N}\Bigl(1-\frac1Y\Bigr).$$

**Beweis für N ≥ 3.** Aus (q−2)² ≥ 0 folgt 4(q−1) ≤ q², also q⁻³ ≤ ¼ · 1/(q(q−1)). Mit q^{−(N−3)} ≤ 2^{−(N−3)} ergibt sich q^{−N} ≤ 2^{1−N}(1/(q−1) − 1/q). Der Rest ist dieselbe Teleskopsumme wie im Paper.

**Beweis für N = 2.** Alle Faktoren liegen in [0,1], also ist das Produkt über S mindestens das Produkt über alle q von 2 bis Y. Dieses ist genau (Y+1)/(2Y).

**Schärfe.** Gleichheit gilt für S = {2}, Y = 2 bei jedem N und für S = {2, …, Y} bei N = 2. Der Vorfaktor ist in dieser Form also nicht zu verbessern. Für dieselbe Genauigkeit reicht damit eine Haar-Stufe weniger.

Status: Handbeweis von mir und exakte Rechnung. Nicht in Lean formalisiert.

## E2 · Was der Rest für alle Primzahlen ist

Der Text nennt den Euler-Faktor bei s = 1. Klassisch lässt sich mehr sagen: Der Restfaktor ∏_{p≤y}(1−p^{−N}) strebt für y → ∞ gegen 1/ζ(N), und bei N ≥ 2 konvergiert dieses Produkt. Der relative Fehler der Haar-Spur wächst also mit y gegen 1 − 1/ζ(N), bei N = 2 gegen 1 − 6/π² ≈ 0,392. Die Haar-Tiefe N tritt dabei als Argument der Zetafunktion auf. Vorschlag für §3, ausdrücklich als klassischer Vergleich:

> Classically, for fixed $N\ge2$ the residual factor $\prod_{p\le y}(1-p^{-N})$ decreases to $1/\zeta(N)$ as $y\to\infty$. The relative trace error therefore increases to $1-1/\zeta(N)$.

## Kleinigkeiten

- Der Link „Haar rate and local weight“ endet bei Zeile 111, der Beweis bei Zeile 112.
- PDF: Seite 2 ist nur gut zur Hälfte gefüllt, weil §3 auf einer neuen Seite beginnt. Sonst sauber.

## Offenlegung und Übergabe

Dots Bericht zu dieser Fassung war beim Abschluss schon eingereicht. Gelesen habe ich davon nur den Anfang mit dem Ergebnis „PASS“, nicht die Begründung. Aus Issue #91 kannte ich seinen Befund zur Vorfassung (`Nat`-Adapter).

**Für Dot:** Beweis und Text zu E1 und E2 sind von mir. **Für ChatGPT:** Formalisierung von E1, falls gewünscht.
