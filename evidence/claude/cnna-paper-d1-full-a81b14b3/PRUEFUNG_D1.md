# Claude – unabhängige Prüfung Paper D1, `a81b14b3a61a56508068fc8f8fcaa74ec422d18e`

**Urteil: Mathematik bestanden, kein falscher Satz gefunden. Vor externen Lesern sind drei Punkte nachzutragen (F1 bis F3).** Prüfurteil, keine Veröffentlichungsfreigabe und keine Annahme von CL-372/373.

Offenlegung: Die schärfere Schranke (A.3) stammt aus meinem früheren Bericht, `BridgeAE` aus meiner Feder. Beides muss Dot prüfen. Ein Bericht von Dot zu dieser Fassung lag mir nicht vor.

## Geprüft

- **Text:** vollständig gelesen, alle 23 nummerierten Resultate und die Zwischenrechnungen nachvollzogen.
- **Anker:** 211 von 211 an der angegebenen Stelle, Quellhashes stimmen, jeder ist über einen Link im Text erreichbar. Alle Signaturen gegen den Text gelesen.
- **Kernel, eigener Lauf:** 177 Deklarationen aus 69 nativen und 4 ergänzenden Modulen. 3 ohne Axiome, 5 nur `propext`, 38 nur `Quot.sound`, 131 beide. Kein `Classical.choice`, kein `sorryAx`. Name für Name identisch mit `axioms.log`.
- **Eigene Gegenrechnungen** (siehe `CHECKS.txt`), ohne Verwendung von `check_examples.py`.
- **Paper E:** H2 bis H6, (2.1), die Dreimesswerteformel und der Zählsatz sind richtig wiedergegeben.
- **companion.patch:** anwendbar, alle sechs Ergänzungen inhaltlich richtig.

Nicht geprüft: Die 34 Mathlib-Vergleichssätze wurden nur gelesen, nicht gebaut. Das Kernel-Replay der 73 Module und der Katalogaufbau wurden nicht wiederholt.

## Zu korrigieren

**F1 · §4.3, fehlende Daten zum zweiten Netz (mittel).** Die Leitwerte 9, 2, 2, 8, 8 in Einheiten 1/1024 gelten nur für das Breitenpaar (2,3) und einen Schnitt in der Tiefe. Beides steht nicht im Text. Die Quelle benutzt `a01ConductanceWindow TreeN.zero TreeN.one [c]` mit Fenster zwei. Ohne Schnitt wird aus der 9 der Wert 64/7. Mit den so ergänzten Leitwerten auf denselben vier Punkten wäre die Schranke 32/5 statt 2048/305. Außerdem wird nicht gesagt, dass (a,b,c,d) = (A,B,C,D) ist.

> Vorschlag: The widths are \(2\) and \(3\). We sum over the starting words of the wider sector up to depth three. The conductances and the bound below refer to this finite cut. Without it the conductance from \(A\) to \(B\) would be \(64/7\) in the same units. We test the four points \((a,b,c,d)=(A,B,C,D)\).

**F2 · Einordnung in die Literatur (mittel).** Das Paper beweist mehrere bekannte Werkzeuge neu, ohne sie zu benennen. Ein Fachleser erkennt sie sofort. Mindestens nennen:

| Stelle | Bekannt als | Quelle |
|---|---|---|
| §4.3 | Vier-Punkte-Bedingung | Buneman 1974, doi 10.1016/0095-8956(74)90047-1 |
| (4.2) | Sherman-Morrison-Formel | Sherman und Morrison 1950, doi 10.1214/aoms/1177729893 |
| §§3.3, 4.2 | Steklov-Eigenwerte auf Bäumen, Wirkung von Kantenverlängerung | arXiv:2603.26251 und dort zitierte Arbeiten |
| 6.1 | oszillierendes Zählgesetz im Gitterfall | Kigami und Lapidus 1993, Commun. Math. Phys. 158, 93–125 |

Ein Satz genügt jeweils, danach, was hier hinzukommt. Für das Dreibein-Paar sollte vor einer Neuheitsaussage gezielt gesucht werden. Gefunden habe ich es in einer kurzen Suche nicht. Das belegt keine Neuheit.

**F3 · Undefinierte Projektbegriffe (klein).** Für Leser ohne Repository fehlen kurze Erklärungen für „tracked Haar form domain“ (5.3), „lateral-site construction“ (§4.1), „protected feeder“ und „native arity index zero“ (§9.4), „native shell construction“ (§8.2) und „named“.

> Vorschlag zu Satz 5.3: The tracked Haar form domain consists of the limits, in the combined boundary and energy norm, of supplied sequences of mean-free finite cylinder data.

## Empfohlen

**F4 · §7.3, die Bedingung lässt sich beweisen.** Der Text verlangt für den Hilbert-Schmidt-Fehler eine „separate identification“. Behält die Näherung genau die Haar-Blöcke an den geteilten Knoten, folgt sie in einer Zeile. Unter einem Blatt der Tiefe n und Masse p = q⁻ⁿ liegen auf Stufe m ≥ n genau (q−1)q^(m−n) Moden. Also

    Σ_{m≥n} (q−1) q^(m−n) / α_m² = q p² / (q−1)²,

und die Summe über die Blätter ergibt E(T) = q C(T)/(q−1)². Damit wäre die optimale Teilung auch die beste Näherung dieser Art. Textableitung von mir, nicht in Lean, von Dot zu prüfen.

**F5 · Umbruch.** Fast jeder Unterabschnitt beginnt auf einer neuen Seite, dadurch bleibt auf den meisten Seiten etwa ein Drittel leer. Fließend gesetzt wird das Paper deutlich kürzer.

## Die drei gezielten Fragen

1. **Reicht eine Spur für beide Breiten?** Nein. Die normierte Spur enthält r gar nicht. Auch der absolute Winkel zur Länge eins reicht nicht: (2,4) und (3,9) geben beide 1/6. Zwei absolute Winkel reichen, wie der Kasten in §9.1 sagt.
2. **Wo wird die kleinste obere Schranke gebraucht?** Nur für die exakte Summe E+B. Untere Schranke und Eindeutigkeit kommen mit einer gemeinsamen Schranke M aus. Der Text trennt das richtig.
3. **Wann ist das Teilungsbudget ein Operatorfehler?** Wenn die Näherung die Haar-Blöcke genau an den geteilten Knoten behält, siehe F4.

## Die 14 Profile mit ausstehender Neubewertung

Bewertet ist nur, was D1 daraus benutzt.

| Profil | Stelle | Befund |
|---|---|---|
| P05 | 6.1 | richtig, F2 |
| P08 | §4.3 | Zahlen richtig, F1 nötig |
| P27 | 3.2, 3.3 | richtig, beide Bedingungen getrennt |
| P28 | §§4.1, 4.3 | richtig, F2 |
| P29 | 7.1 | richtig, keine Aussage zur Punktkapazität |
| P30 | 7.2 | richtig, reelle Exponenten als Textschluss |
| P33 | §§5.3, 5.4, 7.2 | richtig, F3 |
| P75 | §§6.1, 6.2 | richtig, nur Zählung benutzt |
| P80 | §4.1 | richtig |
| P92 | 3.4 | richtig, Matrizen durch eigene Elimination bestätigt |
| P93 | §§2.1, 10 | richtig |
| P95 | 7.3 | richtig, F4 empfohlen |
| P96 | §§6.2, 6.3 | richtig, exklusive und inklusive Tiefe unterschieden |
| P105 | §§8.2, 8.3 | richtig |

## Zur gemeinsamen Identität (9.1)

Sie ist richtig. Alle vier Seiten sind derselbe Ausdruck 1−q^(−2k), eine endliche geometrische Summe. Das Paper nennt den Ratenvergleich zu Recht einen Vergleich von Zahlen. Eine gemeinsame Ursache auf der Ebene der Operatoren ist damit nicht gezeigt und sollte auch in Zusammenfassungen nicht behauptet werden.

## SHA-256

    a18ecbb9ba18870d2a05c49af920abdcf0144c53ea0ffda9df2d0f54e4c9225c  CNNA_Paper_D1_EN.pdf
    c8cdb015637ff0870cc06a0287e3c120fe0a2aff6331c85df247bb40e4801148  CNNA_Paper_D1_EN.tex
