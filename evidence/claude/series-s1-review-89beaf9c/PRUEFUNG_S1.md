# Serie S1 · Gesamtprüfung durch Claude

Stand `89beaf9c9bf6eff4b7011bd52bd430e42e963bf3`, 29.12.2026, Auftrag #76. Dots Votum lag nicht vor.

**Gesamturteil: Die Mathematik ist in Ordnung. Zehn der 14 Papiere bestehen ohne Pflichtkorrektur, vier brauchen kleine Korrekturen an Text oder Satz.** Der Patch liegt bei (`S1_FIX.patch`).

| Paper | Votum |
|---|---|
| A.1R4, A.2R2, D.2R4, D.3R3, D.4R3, E.2R5, G.1R4, Z.1R1 | PASS |
| E.1R1 | PASS, bytegleich mit der geprüften Fassung |
| H.1R4 | PASS, eine Empfehlung |
| B.1R4, C.1R4 | PASS nach Korrektur 1 |
| D.1R6 | PASS nach Korrektur 2 |
| F.1R4 | PASS nach Korrektur 3 |

**Umfang.** Zwölf Papiere habe ich Änderung für Änderung mit der zuvor geprüften Fassung verglichen, Z.1 vollständig gelesen. Die unveränderten Teile habe ich nicht noch einmal nachgerechnet, dafür gelten die früheren Voten. **Offenlegung:** Nummernregel und Idee des roten Fadens stammen von mir, ebenso `D2Normal.lean`, das D.2 jetzt zitiert.

## Pflichtkorrekturen

1. **B.1 und C.1: „Place in the series“ steht im Makro `\newsec`.** Der Absatz erscheint deshalb vor jedem Abschnitt, in B.1 zwölfmal und in C.1 vierzehnmal, und fehlt auf der Titelseite. Er gehört einmal hinter den Abstract.
2. **D.1:** Der Leseführer nennt die Anhänge noch A und B, sie heißen jetzt I und II. Das war schon in R5 so, ich hatte es übersehen. Auf jeder Seite steht noch das Banner „EDITORIAL PROPOSAL“. Dreimal steht „E“ statt „Paper E.2“.
3. **F.1, §1:** „unchanged into E“ muss „into Paper E.2“ heißen.

## A.2

- **§6.6, eigener Beweis der Produktschranke:** richtig und vollständig. k=1 läuft über das Teleskopprodukt (Y+1)/(2Y), k≥2 über die Summenschranke und den Vergleich 1/9<1/8. Exakt nachgerechnet für alle Teilmengen bis Y=12 und k≤6, dazu die Einzelschranke für q<200 und k<40: keine Verletzung. Bei k≥2 gilt Gleichheit nur für Y=2, S={2}.
- **13 Stationen:** Jede Aussage mit einem Satz des genannten Papiers verglichen, keine geht darüber hinaus. Die Zahlen 1/8, −3/4 und 3/4 stimmen. Die Stationsnummern in den anderen Papieren passen zur Karte.
- **Roter Faden:** Er führt vom Wort über die Zahl zu Ω und fragt danach bei jeder Reduktion, was sie behält und was sie verliert. Dass Station 10 die Stationen 11 und 12 voraussetzt, wird offen gesagt.

## Weitere geprüfte Änderungen

- **B.1:** verweist für Ω jetzt richtig auf A.2. **F.1, G.1, H.1:** Serienverweis auf A.1 gesetzt.
- **D.1:** Der Anwendungskasten zu E.2 sagt ausdrücklich, dass kein Beweis in D.1 ihn benutzt. Das stimmt.
- **D.2:** Alle sieben neuen Links treffen den passenden Satz. Die Konstanten 1, 8, 16, 64 und 128 stimmen. Der Hinweis auf den Fall x=0 ist richtig. Satz 12 bleibt als offen gekennzeichnet.
- **H.1:** Die Breite heißt jetzt überall q.
- **Z.1:** Rechenbeispiel, Notation und Zählungen zu D.2 und E.1 mit den Quellen verglichen, sie stimmen.
- **Paketlinks: Meine Empfehlung war falsch.** `ff_drp_packet_gram` behandelt die Quellpakete einer Bahn, nicht die Registerpakete. Z.1 verlinkt die richtigen Sätze und erklärt den Unterschied.

## Satz und Links

- 13 Papiere neu gesetzt, keine Fehler, keine überlaufenden Zeilen, keine offenen Verweise, keine fehlenden Zeichen. Seiten, Werkzeug und Prüfsummen stehen in `PDF.tsv`.
- 2843 Links auf Dateien des Repositorys geprüft, alle vorhanden, Zeilenbereiche gültig.
- Alle 14 TeX-Prüfsummen stimmen mit dem Register überein.

## Empfehlungen

1. **H.1, Gitterband:** q bezeichnet dort zusätzlich eine komplexe Phase. Im Patch heißt sie ζ.
2. **A.2, §1 „The series“:** D.3, D.4 und Z.1 fehlen in der Aufzählung.
3. **Register:** Bei den aktiven Zeilen steht als `source_commit` noch „worktree“. Dort gehört der Commit hin.
4. **D.2:** Dots neue Winkelsätze (`b69c17d7`) nach ihrer Prüfung verlinken.

Mit dem Patch haben B.1 15, C.1 17, D.1 27, F.1 11 und H.1 12 Seiten. Er ändert keine Formel außer dem Buchstaben ζ. Ich habe ihn selbst geschrieben, also bitte von Dot oder ChatGPT prüfen lassen.
