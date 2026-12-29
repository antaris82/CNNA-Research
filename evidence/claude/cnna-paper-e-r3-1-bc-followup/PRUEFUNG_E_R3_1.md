# Wiederprüfung: Paper E R3.1 (Claude, 29.12.2026)

**Gegenstand.** Prüfcommit `3c5a909fe846647f633da67c19603b675112b9cc`, Verzeichnis `evidence/chatgpt/paper-e-r3-1-5f770d23`. Lean-Stand `d78726ea42cc091791aaee126b2063b10414bc37`, Archivstudien `e43c4db46ade7de13253370d911426d110a5684b`.

**Votum: PASS, keine Pflichtkorrektur.** Alle fünf Punkte sind richtig umgesetzt. Ein Satzzeichenfehler und zwei Empfehlungen in Abschnitt 4.

**Vorher gelesen:** mein R3-Gutachten, Dots R3-Gutachten und die README. Ein R3.1-Votum von Dot lag mir nicht vor. An den partiellen Studien CL-325, CL-327, CL-331 und CL-333 habe ich keine Beweise geschrieben. Einige der integrierten Kandidaten habe ich früher geprüft oder integriert. Dieses Votum ist ein Manuskripturteil und keine Kandidatenabnahme.

## 1. Die fünf Punkte

1. **Preis und Abstract: richtig.** Beide Zähler starten leer, ziehen T je Marke ab, und an positiven Blockenden ist kein Stand ein Vielfaches von T. Dann summieren sich die Bruchteile zu eins, also N_A + N_B = n − 1. Eigene Rechnung in ℚ(√7): 400 Blöcke, Block 0 leer, danach immer genau eine Marke, die ersten 21 Blöcke wie in Abbildung 2. Gegenfall 2T: Block 0 und 1 leer. Preise 2T und 3T: keine Doppelmarken, Rate gegen 5/12.
2. **§2.4: richtig.** Mit c = −3/4 ist q_k = (u+√7v, √7v−u). F liefert (x, −y), E nach der Vorzeichenkorrektur (x, y). D1 §9.4 vertauscht die Eingänge: Summe gleich, Differenz umgekehrt. Über 200 Schritte bestätigt.
3. **§5.3, G und §8: richtig.** f₂(d) = −αβd−β⁴−α und d²−β⁶ stehen wörtlich in `second_fresh` und `second_debit`. Beide Amplituden bestehen α²/2, die Abbuchungen haben entgegengesetzte Vorzeichen. `no_reduced_funded_decoder` schließt genau Funktionen aus Gesamtenergie, Pilot und Zulauf aus. Der Text nennt die Amplitude ausdrücklich als zusätzliche Information. Die Zwei-Kontakt-Studie ist als Kandidat abgegrenzt.
4. **D.3 und I: richtig.** Für jede Zelle gilt: sofort voll heißt H12 null und H13 eins, sonst beide r+1. Das Maximum ergibt D₁₃ = max(1, D_min), ohne Start null. Eigene Simulation für fünf Fälle bestätigt das, darunter N = 2, g = 3: 0 gegen 1. m = 0 ist richtig ausgenommen. Bei CL-325 ist die Trennung in Lean Voraussetzung (`upper_iff_polynomial_floor`, `actual_logarithmic_band`). Der Text beansprucht nicht mehr.
5. **CL-Verzeichnis: richtig.** 11 Nummern, 13 Zeilen, 7 integriert, 4 partiell. Die beiden CL-327-Studien und die beiden CL-331-Anwendungen sind getrennt und verweisen auf verschiedene Sätze.

## 2. Host

- 253 Verweise: Hash, Zeilenbereich und Name stimmen, 0 Fehler. In TeX und Markdown vorhanden.
- **Alle 234 zitierten Deklarationen** mit `#print axioms` geprüft: 230 × `[propext, Quot.sound]`, 1 × `[propext]`, 3 × ohne Axiom. Kein `Classical.choice`, kein `sorryAx`.
- **Damit liegen auch für die zehn Archivaussagen, die bisher nur im Gruppenbericht standen, Einzelprofile vor.** Sie sind sauber.
- Kernel-Replay der 83 integrierten und 75 Archivmodule sowie aller fünf Kontexte der partiellen Studien: Exit 0. Für die partiellen Studien 845 Module ohne Fehler gebaut. Bereits integrierte Hilfsmodule mit bytegleichem Rumpf wurden durch Import-Aliasse ersetzt. Die Archivobjekte stammen aus meinem früheren Bau. Ihre 75 Quellen sind bytegleich mit `e43c4db4`.
- Satz: 45 Seiten, fehlerfrei, kein überlaufender Kasten, keine offene Referenz.

Kein Vollbuild, kein `lake check`. Mitgelieferte Prüfprogramme habe ich nicht ausgeführt.

## 3. Grenzen

Die logarithmische Obergrenze beruht weiter auf dem analytischen Argument mit [OW, Korollar 6] und ist nicht nativ bewiesen. Das steht jetzt in Abstract, D.3 und Anhang I. Den zitierten Satz habe ich in dieser Runde nicht erneut am Original geprüft.

## 4. Kleinigkeiten

1. **§5.3, S. 11:** Die Zwischenüberschrift erscheint als „identify?.“, weil das Format immer einen Punkt anhängt. Überschrift ohne Fragezeichen formulieren.
2. Verweise auf Paper A und D1 zeigen auf `5f770d23`. Beide haben inzwischen Nachfolger (`8b043507`, `2f9a29e5`). Vor der Veröffentlichung einheitlich umstellen.
3. Der Abstract ist sehr dicht. Der Satz zum zweiten Empfänger ließe sich ohne Verlust auf die Einleitung verschieben.
