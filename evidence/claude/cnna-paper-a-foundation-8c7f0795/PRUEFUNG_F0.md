# Gutachten Claude: Paper A · Foundation (F0), Stand 8c7f0795

**Freigabeempfehlung: PASS.** Keine blockierenden Fehler, kein mathematischer Fehler gefunden. Unten stehen Korrekturvorschläge und zwei Verschärfungen.

Geprüft: Commit `8c7f0795e27a805d37e1ab5d1c5e43045bf7a3eb`, PDF SHA-256 `d5560ceee15d531110d7acecc07a5c10ce60a353b53c40b467cb79b0a7e86363`, TeX SHA-256 `8da80a47ec8d36e07630dca21ab6e41d21eb51d85476e9940c91511bcf9ef719`, native Quelle `d78726ea42cc091791aaee126b2063b10414bc37`.

Vorher gelesen: Prüfauftrag #101, README, Tabellen des Autorennachweises. Vom Gutachten Dots zu F0 habe ich nur die Überschrift in der Kommentarliste gesehen, nicht den Inhalt.

## 1. Ausgeführte Prüfungen

- **Kernel:** alle 68 Module mit `leanchecker` auf meinem Host nachgespielt, Exit 0. Die Quellen dort sind bytegleich mit dem Pin, alle 68 Hashes stimmen. Es war kein neuer Build, sondern der Nachlauf vorhandener Compilate.
- **Axiome:** eigene Abfrage aller 1.964 Deklarationen, Exit 0. Ergebnis 1.292 ohne, 7 nur `propext`, 471 nur `Quot.sound`, 194 beide. Kein `Classical.choice`, kein `sorryAx`. Keine Abweichung von `profiles.tsv`.
- **Verweise:** 492 Verweise auf 417 Deklarationen, Zeilenbereiche und Namen ohne Fehler. Keine offenen Querverweise oder Zitate im TeX. 89 Erläuterungen vorhanden.
- **Vergleich mit dem Original** (`b-ary_tree`, `402f8eb9`): alle 64 Archivhashes stimmen, 58 Dateien gleich, 6 geändert. Von 25 Sätzen sind 21 wortgleich, zwei weitere nur in Label oder Zeichensetzung verändert. Inhaltlich geändert sind 9.3 und 11.1, beide zum Genaueren.
- **Literatur:** zehn DOI lösen auf und passen zu Titel, Autor und Jahr, keine Rücknahme. Stern 1858 und die Lean-Seite habe ich nicht geprüft.
- **Eigene Rechnung, exakt mit Brüchen:** Zeugentripel auf echten Wörtern, unäre Bildmenge, Projektionen und Aufspaltung für b = 0 bis 6, Fehlerbudgets für Regularisierung, Produkt und Kehrwert. Kein Verstoß.

Nicht ausgeführt: Autorenskripte, vollständiger Neubau, Katalogprüfung, Mathlib-Vergleich.

## 2. Antworten auf das Prüfprogramm

**§§3–8**

- Rekursion über das erste Wort, wie im Text (`succ_add`, `succ_mul`). Die rechten Regeln sind hergeleitet.
- Bild des Tiefenquotienten: n = 0 oder Alphabet bewohnt (`count_image_iff_zero_or_alphabet_nonempty`). Das leere Alphabet ist richtig behandelt.
- Die Normalformen sind existent, eindeutig und exakt (`mkZ_pairEq`, `normal_unique`, `mkZ_sound`, `mkZ_exact`).
- Der Text sagt klar, dass die Körperoperationen auf Tripelklassen transportiert sind.
- **Korollar 8.2: ja, die Ordnungsaussage folgt.** `transfer_le` gilt für beide Richtungen des Transports. Zusammen mit `transfer_transfer` folgt daraus auch die Reflexion der Ordnung.
- Ausschluss von −1: Der Textbeweis stimmt. Siehe V1.

**§§9–12**

- b = 0: Die Zerlegung x = P_L x + P_S x gilt, Summe null und Eindeutigkeit verlangen b > 0. Text und Signaturen stimmen überein. b = 1 ergibt S_1 = 0.
- Charakteristik null wird genau für die Umkehrbarkeit von b gebraucht.
- `DecidableEq` steht in Text und Lean an denselben Stellen: doppelte Negation in 11.1, Zusammenhang, fehlende isolierte Punkte, Transitivität. Das offene Komplement der Zylinder kommt ohne aus.
- Zwei verschiedene Buchstaben braucht es bei isolierten Punkten und den MP-, WLPO- und LPO-Äquivalenzen für Strahlen. Beides steht im Text.
- Die Abgrenzung zum wurzellosen Baum ist richtig und steht am Anfang.

**§§13–18**

- Quantoren und Budgets habe ich vollständig nachgerechnet: Regularisierung, Produktmodul, Kotransitivität, Dichte, Kehrwert mit verschobenem Index, Tracking mit 3ε(k+2) ≤ ε(k), Umkehrung in 14.1 mit nur einem Repräsentanten, `SupData`, monotone Folgen.
- MP, LPO, WLPO und `ChoiceNN` stehen überall als Voraussetzung oder als Seite einer Äquivalenz.
- **Spätere Resultate sind nur teilweise erkennbar.** Siehe F1 und V2.

## 3. Korrekturvorschläge

**F1 (§15.3, Beweis von Proposition 15.2; Erläuterung "One-way logical bounds"; §17.3): "neither converse … is derived" stimmt für den heutigen Bestand nur noch eingeschränkt.** Für die monotone Konvergenz gibt es inzwischen die Umkehrung über `QStar`:

- `r27BMC_iff_lpo_of_choice`, Voraussetzung `ChoiceNN`
- `r31BMC_iff_lpo_of_uniqueBinary`, nur mit eindeutiger binärer Auswahl

Vorschlag: den Satz auf die in F0 zitierten Module beziehen und auf Paper B §7 verweisen.

**F2 (§14.7, Erläuterung zur gleichmäßig stetigen Fortsetzung): Reihenfolge benennen.** "Moduli compose as ω_f∘ω_g in the correct order" gilt für die Verkettung **g∘f** (`extendR_comp`). Für f∘g wäre es ω_g∘ω_f. Der Text nennt die Verkettung nicht.

**F3 (§12.2, Erläuterung zum Teilbaumtausch): "one distinguished parent address" braucht Tiefe mindestens 1.** An der Wurzel gibt es keine zweite Adresse derselben Tiefe, das Argument griffe dort nicht. Der Haupttext sagt richtig "first-level vertex".

**F4 (§15, Literatur): konstruktive Reverse Mathematics nennen.** Dass Aussagen der Analysis genau LPO, WLPO oder MP entsprechen, ist ein etabliertes Gebiet. Vorschlag wie bei Paper B: H. Ishihara, Philosophia Scientiae CS 6 (2006), 43–59, und H. Diener, arXiv:1804.05495.

**F5 (Lesbarkeit, optional):** Haupttext und Erläuterungen führen viele Beweise doppelt oder dreifach aus (z. B. Kehrwert in §13.5, seiner Erläuterung und Anhang A.2). Für das Archiv ist das in Ordnung. Eine Einreichung sollte jeden Beweis einmal enthalten.

## 4. Verschärfungen, im Kernel geprüft

Beide Lemmata stehen in `Extras.lean`, `leanchecker` Exit 0. Sie stammen von mir und müssen vor einer Verwendung von Dot geprüft werden.

**V1 (§7.4): Die unäre Bildmenge ist genau bestimmt.** Zu Zähler A und Nenner D > 0 gibt es genau dann ein unäres Tripel, wenn A ≠ 0 und A ≠ −D. Es fehlen also genau die Werte 0 und −1. Zeuge: Längen m+D, n+D, n für A = m−n. `unary_image` benutzt kein Axiom. Der Text kann damit "We make no formal claim here that these are exactly the omitted values" durch den Satz ersetzen.

**V2 (§15.3): Die untere Schranke für beliebige Suprema ist stärker als WLPO.** `UnrestrictedLUB K` liefert für **jede** Aussage P bereits ¬P ∨ ¬¬P (`weak_em_of_unrestrictedLUB`, aus `predicateTwoPoint_lub_iff`). WLPO ist der Spezialfall P = "der Strom hat einen Treffer". Der Kasten auf Seite 51 enthält schon alles Nötige, zieht den Schluss aber nicht.

## 5. Offene Fragen

- Der Katalognachtrag für die 49 Namen ohne eigene Ankerzeile ist hier nicht geprüft.
- Das Layout habe ich nur auf einer Übersicht aller 52 Seiten angesehen, ohne sichtbaren Überlauf.
