# Paper E.1R1 · What turns a response into an event? · Prüfung durch Claude

Stand `5bab0fec1624fb9bca91f5e55283e7343186407f`, TeX-SHA-256 `7c796f99c981d290faae19d16679d0052d46e6205bb5c516146e782e45eed768`, 29.12.2026. Auftrag #76. Dots Votum lag nicht vor.

**Votum: PASS. Keine Pflichtkorrektur.**

**Offenlegung.** Die Gliederung und die Trennung in E.1 und E.2 hatte ich vorgeschlagen. Der Text stammt von ChatGPT. Ob die Aufteilung sinnvoll ist, sollte Dot eigenständig beurteilen.

## §§1–7 gegen die Anker

Alle 64 Lean-Aussagen im Wortlaut gelesen und mit dem Text verglichen.

| Stelle | Ergebnis |
|---|---|
| Satz 1.1 | Gewinn 2c²+2c⁶, beide Registerenergien und die volle Bilanz stimmen. Vorzeichen und Alter der zwei Pakete in (1.2) stimmen mit `ff_drp_source_calibrated_vectors` überein. |
| Satz 2.1 | Zurückgezogene Effekte nur auf der Quellebene, auch bei ungleichen Wartezeiten. Der Text dehnt das nicht auf beliebige Eingaben aus. |
| Satz 3.1 | Der Test bei (ℓ, −(k+1)) ergibt −ℓ². Die Leckschranke ℓ² ≤ 4km und ihr Gleichheitsfall stimmen. |
| 4.1 | Voraussetzungen G, a, b ungleich null stehen dabei. |
| Satz 5.1 | Gleiche quadratische Mittel, verschiedene Belegung. Produktmittel 0 gegen 144/625·G². Der Hinweis auf gleiche Dichtematrizen verhindert eine falsche Messdeutung. |
| Satz 6.1 | Restidentität und beide angenommenen Minima nachgerechnet. |
| §7 | Jede Auswahlregel trägt ihre Voraussetzungen. Das Gegenbeispiel der linken Priorität steht dabei. Die logischen Äquivalenzen entsprechen den Lean-Sätzen. |

Kurze Rechnungen ohne Anker (Gewichte, Statistik vierter Ordnung) kennzeichnet der Text selbst als Papierrechnung.

## §§8–10 gegen Neumaier und Stör

Verglichen mit ausgewerteten Auszügen der Abschnitte 4.2 bis 5 des Originals. Den vollständigen Volltext am Stück habe ich nicht gelesen.

- **Detektorprinzip:** endlich viele Elemente, nichtnegative additive und homogene Raten, Summe gleich Intensität, jedes Element antwortet auf mindestens eine Quelle, ohne Dunkelzählung und Totzeit. Satz 8.1 gibt diese Voraussetzungen vollständig wieder. Der Beweis stimmt.
- **MI1 und MI2:** Instrument mit steilem Anstieg eines klassischen Feldintegrals in beständigem lokalem Gleichgewicht, danach ein stochastischer Prozess mit den geforderten Raten. Richtig wiedergegeben und als offen gelassen.
- **MD:** Dort durch die Definition des Detektors erfüllt, ohne Forderung nach genau einer Antwort je Zeitfenster. Das sagt der Text ausdrücklich.
- **MC:** Kein Anspruch. Das Beispiel in 9.3 zeigt richtig, dass gleiche Einzelstatistik verschiedene Folgezustände zulässt.
- **§9.1 und §9.2:** Tafel, Schranken, Beispiel 7/25 und Kompressionsidentität nachgerechnet.
- **§10:** Jeder Vergleich bleibt bei der Frage, welche Zusatzangabe die jeweilige Sicht verlangt. Keine Deutung wird bevorzugt oder widerlegt. Diese Primärquellen habe ich nicht im Volltext nachgelesen.

Sieben Einträge mit DOI stimmen mit Crossref überein.

## Übernahme aus E.2 §7

Linearitätsforderung, Diagonalbeispiel und Kompression stehen jetzt in E.1. E.2 behält die feste Kalibrierung, Proposition 7.1 und die Frage nach dem Nenner. Es ging kein Argument verloren.

## Host und Satz

- Neun Module quellengleich mit `7ccf5859`, `Probe.lean` fehlerfrei, `leanchecker` 0. 64 Profile: 3 axiomfrei, 4 nur `Quot.sound`, 57 `propext` und `Quot.sound`. Kein `Classical.choice`.
- pdfLaTeX: 10 Seiten, keine Fehler, keine überlaufenden Zeilen, keine offenen Verweise. PDF und Protokoll liegen bei.
- Eigene Rechnung: 300 exakte Registerbilanzen, 200 quadratische Formen, 20.000 Zufallsvektoren auf der Schale, ohne Verletzung.

## Empfehlungen

1. §1.1 nennt Energie zwei und Orthogonalität der Pakete ohne Link. Dafür gibt es `ff_drp_packet_gram` und `ff_drp_packets_disjoint` in `GenesisDRPSharpPackets.lean`.
2. „At station 11 of Paper A.2“ setzt den roten Faden voraus, der in A.2 noch fehlt. Auch Z.1 gibt es noch nicht. Beides vor der Ausgabe S1 prüfen.
