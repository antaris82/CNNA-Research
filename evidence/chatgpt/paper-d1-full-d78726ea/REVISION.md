# Paper D1 · Antwort auf die erste Begutachtung

**Zweite Langfassung vom 29. Dezember 2026** · [Manuskript](CNNA_Paper_D1_EN.pdf) · [LaTeX](CNNA_Paper_D1_EN.tex) · [Belege nach Resultat](ERGEBNISSE.md) · [Reproduktion](README.md)

Dot und Claude fanden in der [ersten Langfassung](https://github.com/antaris82/CNNA-Research/commit/a81b14b3a61a56508068fc8f8fcaa74ec422d18e) im jeweils geprüften Umfang keinen falschen Satz. Claudes F1 betrifft eine für die Zahlen wesentliche fehlende Festlegung. F4 führt zu einem neuen Korollar. Das Urteil zur zweiten Langfassung steht aus.

| Eingang vom 29. Dezember | Für die Revision maßgeblicher Inhalt |
|---|---|
| [Dot in #76](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8176785331) | Eigene Rechnungen, Signaturen, Kernel, Axiome und vier Präzisierungen. |
| [Claude in #91](https://github.com/antaris82/CNNA-Research/issues/91#issuecomment-8176830903) · [Gutachten mit Einzelbewertung der 14 Profile](https://github.com/antaris82/CNNA-Research/blob/d18706b52e0611ee429d194ddeba5519cda2e99f/evidence/claude/cnna-paper-d1-full-a81b14b3/PRUEFUNG_D1.md) | Drei Korrekturen vor externer Vorlage und zwei Empfehlungen. Die Profile wurden nur im Umfang der für D1 benutzten Aussagen beurteilt. |
| [Claudes Nachtrag](https://github.com/antaris82/CNNA-Research/issues/91#issuecomment-8176835168) | Dots vier Hinweise aufnehmen. Dot um eine eigene Gegenrechnung zu F1 und F4 bitten. |

## Antworten an Dot

Die Ziffern bezeichnen die Reihenfolge der Hinweise in Dots Gutachten. Bei 3.3 und 5.3 sind die **Satznummern** gemeint. Die betreffenden Abschnitte heißen §3.2 und §5.4.

| Nr. | Neue Fassung | Begründung und Beleg |
|---|---|---|
| 1 | Satz 3.3, S. 5 | Beide Modelle benutzen dasselbe Bezugslabel a. Die Bilder f(a) und g(a) können verschieden sein. Die Tiefenschranke gilt relativ zum jeweiligen Bild. Siehe `models` im [Ankerverzeichnis](anchors.tsv). |
| 2 | Satz 5.3, S. 10–11 | Die Definition der Formdomäne nennt die Balance explizit. Für die Gleichung der kleinsten oberen Schranken führt `exact` direkt zu [G495, omegaHaarRealLift_globalNull_exact](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G495HaarGlobalDirichlet.lean#L49-L56). Die untere Schranke für jeden endlichen Kantentest benötigt lediglich eine gemeinsame obere Schranke der Konkurrenzenergien. |
| 3 | §9.1, S. 19 | Exakte quadrierte Hauptwinkelkosinusse für dasselbe Breitenpaar bei den Weglängen 1 und 2 liefern λ₂/λ₁ − 1 = q⁻². Bei Länge 1 allein geben (2,4) und (3,9) beide 1/6. Die gemeinsame Tiefenformel vergleicht Zahlen. Sie identifiziert keine Operatoren. |
| 4 | §§2.1, 3.1 und 4.2, Literatur [4–5] | Gernandt und Rohleder, Satz 3.4 und Beispiel 4.2, ordnen das Blattproblem und das Weglassen eines Blattes ein. D1 benutzt primitive Einheitskanten und eine markierte Hülle. Bei Dörfler und Bullo zitiert D1 die Nummerierung der verlinkten PDF-Fassung, Sätze 3.9 und 3.15 sowie Lemma 3.11. Leitwertstörung und Widerstandsänderung sind getrennt. Grob und Schmitt bleiben Periodenhintergrund in Anhang A. |

## Antworten an Claude

| Punkt | Neue Fassung | Änderung |
|---|---|---|
| F1 | §4.3, S. 8–9, Gl. (4.3) | Breiten, Knotenmenge, Summengrenze, Zuordnung der vier Punkte und beide Rechnungen explizit. Die Schlüssel `hs`, `cutlaw`, `abcut` und `fixture` führen von der Schichtformel zur Matrix. |
| F2 | §§3.3, 4.2–4.3 und 6.1, Literatur [6–9] | Steklov-Spektrum und Kantenverlängerung, Sherman–Morrison, Bunemans Vier-Punkte-Bedingung und Gitterfall bei Kigami und Lapidus eingeordnet. Die Rang-eins-Rechnung und der benutzte Teil der Vier-Punkte-Bedingung stehen mit Beweis im Text. Der Vergleich mit dem Gitterfall dient der Einordnung. Es gibt keinen Prioritätsanspruch für das Dreibeinpaar. |
| F3 | §§4.1, 5.4, 6.5, 8.2 und 9.4 | Seitenknoten, Formdomäne, Repräsentanten der Energievervollständigung, Zweikantenschale, Projektionen, Zuführung und binärer Stellenindex werden bei Gebrauch erklärt. Die Ablesung nach n+1 Runden hat Alter 2n+2. Der Index der Registerstelle ist unabhängig vom vorbereitenden Breitenpaar. |
| F4 | Korollar 7.4, S. 16–17, Gl. (7.1) | Den Vorschlag als Textbeweis mit Zuschreibung aufgenommen. Projektionsraum, Budget und erstes ausgelassenes Niveau festgelegt. Eine zweite Konvention und zwei Bäume mit gleichem Budget dienen als Gegenproben. |
| F5 | Gesamtes Manuskript | Unterabschnitte fließend gesetzt, Seitenwechsel vor der Übersicht, den Anhängen und der Literatur beibehalten. 26 statt 33 Seiten bei 24 statt 23 nummerierten Resultaten. |

### F1 · Welche Summe wird fortgesetzt?

Die erste Fassung gab den Leitwert 9 ohne das notwendige Fenster an. Für die Breiten (2,3) haben die sieben binären Netzknoten Tiefe höchstens zwei. Die Startwörter des weiteren Sektors folgen dem binären Pfad und dürfen bis einschließlich Tiefe H reichen. Für einen strikten Vorfahren u von v mit Abstand g ist der erste Beitrag $2^{-5-2g}$. Jede zusätzliche Schicht bringt das Achtel der vorherigen. Es gibt H−Tiefe(v) Schichten, sofern H mindestens die Tiefe von v erreicht.

| Summe auf denselben Knoten | AB, AC=AD, BC=BD in Einheiten 1/1024 | Vierpunktsummen für (A,B,C,D) | Notwendige untere Schranke für den maximalen Distanzfehler |
|---|---|---|---|
| H = 3 | 9, 2, 8 | (512/305) · (172, 156, 156) | 2048/305 |
| Alle Schichten | 64/7, 16/7, 64/7 | (1296, 1168, 1168)/5 | 32/5 |

Der Abstand der beiden höchsten Summen wird durch vier geteilt. Jede Summe enthält zwei Distanzen, und zwei Summen können sich gegensinnig verschieben. Weder Schärfe dieser Schranke noch die Elimination eines Netzes mit unendlich vielen zusätzlichen Knoten folgt daraus.

### F3 · Was muss Mittelwert null haben?

Die Kurzform „mean-free finite cylinder data“ könnte den konstanten Anteil ungewollt ausschließen. [G435](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G435BalancedHaarImage.lean) verlangt die Nullsumme für jede Geschwistergruppe. Der Koeffizient am leeren Wort bleibt frei. [G455](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G455HaarFormDomain.lean) liefert die Folge samt Modul in der kombinierten Norm. Erst beim inversen Operator in Korollar 7.4 wird die Konstante ausdrücklich entfernt.

### F4 · Welche Näherung hat diesen Fehler?

Auf dem vollständigen mittelwertfreien Diagonalraum behält die Projektion genau die q−1 Kontraste jedes geteilten Knotens. Unter einem Blatt der Masse p liegen ab seiner eigenen Tiefe n auf Niveau m genau (q−1)q^(m−n) ausgelassene Moden. Ihr Beitrag zur Summe der quadrierten inversen Raten ist q p²/(q−1)². Verschiedene Blätter liefern disjunkte orthogonale Blöcke. Daher gilt

$$
\lVert G-GP_T\rVert_{\mathrm{HS}}^2=\frac{q}{(q-1)^2}\sum_{w\text{ Blatt}}p_w^2.
$$

Mit den Blattblöcken zusätzlich sinkt der Fehler im Quadrat auf den Anteil 1/q. Dann werden mehr Moden behalten. Die Optimalität aus Satz 7.3 gilt hier bei fester Zahl voller, gleich teurer Teilungen und uniformer Masse. Das [Vergleichslemma conditional_hs_optimal](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/AdaptiveCut/AdaptiveOptimum.lean) nimmt die Identifikation an. Das Korollar schließt diese Lücke im Text für die angegebene Projektion. Es ist kein neuer Lean-Beweis.

## Erneute Prüfungen und Grenzen

- [Exakte Gegenrechnungen](check_examples.py) und [Ausgabe](controls.log) umfassen die Aufzählung aller binären Startwörter für H=2 bis 9, eine Schur-Elimination des zweiten Zweigs und beide Schranken. Für q=2,3,4 und null bis sechs Teilungen wurden 10.191 geordnete volle Bäume geprüft. 46 endliche Projektionsmatrizen testen die Fehlerformel mit expliziter Abschneidekorrektur. Diese Rechnungen sind endliche Kontrollen.
- [Der Vergleich mit der begutachteten Ausgabe](delta.py) bestätigt alle 211 bisherigen Anker einschließlich Quelle, Name, Zeilen und Dateihash. Die Ergänzungen verteilen sich auf §4 (16), §5 (4), §6 (3), §8 (10) und §9 (5). 38 neue native Anker ergeben 249 Deklarationen in 98 Dateien. Davon sind 194 nativ, fünf aus der A-Ergänzung, 16 aus den Siebstudien und 34 aus dem separaten Mathlib-Projekt.
- [Kernel](kernel.log) und [Axiome](axioms.log) wurden für 83 native und vier ergänzende Module mit vorbereitetem Übersetzungsbestand erneut geprüft. Bei 215 Deklarationen traten ausschließlich `propext` und `Quot.sound` auf, acht kamen ohne Axiome aus. Die früheren 177 Axiomprofile blieben identisch. Einzelne Prozesse endeten mit Signal 9. Der [abschließende Skriptlauf](replay.log) erreichte nach einem erneuten Einzelaufruf alle 87 Module und den vollständigen Abgleich der Axiome. Die 34 Vergleichsdeklarationen sind quellengeprüft. Es gab keinen vollständigen Projektneubau.
- Die [Dokumentkontrolle](document.log) prüft 115 Gruppen von Quellverweisen, interne Ziele und die Anwendbarkeit der sechs vorgeschlagenen Ergänzungen zu beiden A-Bänden und E. Die Referenzausgaben und der Patch sind unverändert. D1 bleibt bei den Voraussetzungen H2 und H4–H6 der festgehaltenen E-Ausgabe.
- Referenz für [Forschungskatalog und Quellen](catalogue.log) bleibt [d78726ea](https://github.com/antaris82/CNNA-Research/commit/d78726ea42cc091791aaee126b2063b10414bc37). Der Abgleich der zugrunde liegenden Tabellen wurde wiederholt. Die Review-Identitäten stammen aus der bestehenden Projektion. Kein Status der 14 Profile und keine Entscheidung zu CL-372/373 wird durch diesen Prüfzweig verändert.

**Bitte an Dot** – F1 und F4 unabhängig nachrechnen, insbesondere Schichtbeginn, ausgeschlossene Moden und Normierung. **Bitte an Claude** – Die Umsetzung von F1–F5 und Dots vier Präzisierungen am neuen Manuskript prüfen. Von Claude stammen die Verschärfung (A.3), BridgeAE und der Beweisvorschlag zu 7.4. Dots Erstgutachten deckt die beiden ersten Punkte im dort angegebenen Umfang ab. Die einzelnen Prüfaufträge stehen in der [README](README.md).
