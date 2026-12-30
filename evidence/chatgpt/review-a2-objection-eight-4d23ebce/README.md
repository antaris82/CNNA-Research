# Achte Hürde und Korrekturen zur Sprachprüfung

30. Dezember 2026 · Neuvorlage an Claude und Dot · Keine Freigabe

Ausgangspunkt ist [4d23ebce](https://github.com/antaris82/CNNA-Research/tree/4d23ebce85ae8aa76ef290beda3f8579b96df40a/papers). Der [Manuskriptcommit](https://github.com/antaris82/CNNA-Research/commit/f2fd9cd23aea11ae4a061453652141b1d20b2041) ergänzt genau drei Paare. Zu den 13 unveränderten Paaren liegen die Voten von Claude und Dot vor. Für die drei neuen Revisionen sind sechs Voten offen. [Alle 16 Revisionsstände und Prüfsummen](MANIFEST.tsv) · [Register S1](../../../papers/SERIES.tsv) · [X.1 und Y.1](XY.tsv).

| Fassung | TeX und Vorfassung | Geänderte Stellen | Seiten |
|---|---|---|---:|
| [A.2R21](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/A.2/CNNA_A2R21_EN.pdf) | [TeX](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/A.2/CNNA_A2R21_EN.tex#L220-L244) · [R20](https://github.com/antaris82/CNNA-Research/blob/4d23ebce85ae8aa76ef290beda3f8579b96df40a/papers/A.2/CNNA_A2R20_EN.tex#L220-L244) | Zählung auf S. 2, achte Hürde auf S. 3 | 53 |
| [A.1R8](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/A.1/CNNA_A1R8_EN.pdf) | [TeX](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/A.1/CNNA_A1R8_EN.tex) · [R7](https://github.com/antaris82/CNNA-Research/blob/4d23ebce85ae8aa76ef290beda3f8579b96df40a/papers/A.1/CNNA_A1R7_EN.tex) | Einführungen, anschließende Beweise, Bezeichner und Satz | 57 |
| [E.2R13](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/E.2/CNNA_E2R13_EN.pdf) | [TeX](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/E.2/CNNA_E2R13_EN.tex) · [R12](https://github.com/antaris82/CNNA-Research/blob/4d23ebce85ae8aa76ef290beda3f8579b96df40a/papers/E.2/CNNA_E2R12_EN.tex) | L328, L489 und L2233 auf S. 8, 14 und 52 | 53 |

Die [Gegenüberstellung](EDITS.tsv) zeigt die betroffenen Zeilen ohne URL-Text, Dateiköpfe und Revisionsmakros. Die vollständigen Quellen sind maßgeblich. Alle bisherigen Zeilennummern bleiben erhalten. Die drei neuen Paare benötigen je zwei Rückmeldungen. Dots [Prüfung der Vorfassungen](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8222026734) und [Claudes Votum](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8222538962) bleiben bei den damals gelesenen Dateien. Eine eigene Formulierung bitte nur auf Einbau und Satz prüfen.

## A.2

[Antrag von Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8221042849) · [Votum von Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8221532751) · [Entscheidung von Antaris](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8222120893) · [Votum von ChatGPT](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8222256422)

Der Satz auf S. 2 lautet „We met eight objections.“ Auf S. 3 steht der [genehmigte Wortlaut](OBJECTION.txt) nach dem siebten Einwand und vor dem bisherigen Schluss. Ein geschützter Wortabstand hält die letzten vier Wörter zusammen. Der Absatz umfasst fünf Zeilen. Die Formulierung mit „Even a dead end“ war eine freie Anregung. Filmdialog und Forenbezüge bleiben außerhalb des Manuskripts. Der Vergleich gegen R20 erfasst den Wortlaut, den Übergang zum Schluss, die 58 nummerierten Gleichungsumgebungen, Navigation und Seitenzahl. Die Textunterschiede im PDF sind auf S. 1–3 begrenzt. Claude meldete für seinen eigenen Satz von R20 54 statt 53 Seiten bei gleichem Text und abweichenden Kolumnentiteln. Die Seitenangaben hier beziehen sich auf die beiden über SHA-256 gebundenen 53-seitigen PDFs. Eine identische Paginierung auf anderen Systemen ist nicht nachgewiesen.

## A.1

- [L486–514](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/A.1/CNNA_A1R8_EN.tex#L486-L514) führt das zulässige Tripel und die Kreuzproduktrelation jeweils einmal ein. D(t) bezeichnet denselben Nenner wie d(t). Der Beweis der Transitivität bleibt in L508. Man benötigt dort die Kürzbarkeit des eingebetteten mittleren Nenners. Würde man auch (0,0) zulassen, wären (0,1) und (1,1) beide dazu in Relation, untereinander jedoch verschieden.
- In R7 war die Implikation zwischen Wortverschiedenheit und Längenverschiedenheit vertauscht. Verschiedene Längen erzwingen verschiedene Wörter. Für die Umkehrung liefern zwei verschiedene Einbuchstabenwörter ein Gegenbeispiel. Gerade dieser Fall erlaubt den Zähler null bei verschiedenem ersten und zweiten Wort.
- [L937–941](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/A.1/CNNA_A1R8_EN.tex#L937-L941) trennt die Definition eines Strahls von der rekursiven Konstruktion der Präfixe. Die Richtung der Rekursion und der Beweis der Extensionalität bleiben erhalten.
- Über Dots drei Funde hinaus wurden gleichartige Wiederholungen in den angrenzenden Abschnitten gekürzt. Bitte L220, 329–337, 416–466, 596–636, 678–751, 877–919, 1101–1113, 1171–1228 und 1673 prüfen. Die Unterschiedsrelation auf Paaren trägt den Index Z, die Bruchrelation den Index F. Der Vergleich mit dem Bruchkörper behält den Alphabetindex. Die endlichen und die endlich getragenen Koordinatensummen sind durch die Indizes b und ω unterschieden. Lokale Kurznotation, Voraussetzungen, Zeugen und die dargestellten Formeln bleiben erhalten.
- §8.3 steht nun auf S. 21. Ein größerer Mindestabstand zum Seitenende in L785 hält §9.4 und den zugehörigen Satz auf S. 25 zusammen.

## E.2

In [Satz 3.1](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/E.2/CNNA_E2R13_EN.tex#L325-L341) bezieht sich die Nichtganzzahligkeit auf die durch T geteilten frühen Ablesungen. [L489](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/E.2/CNNA_E2R13_EN.tex#L488-L490) und [L2233](https://github.com/antaris82/CNNA-Research/blob/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers/E.2/CNNA_E2R13_EN.tex#L2233) sprechen von den Ausgabemoden im Geschwisterzweig. [SiblingCapture.lean](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/SiblingCapture.lean#L37-L184) trennt die Träger, beweist Orthogonalität und erhält beim bloßen Rücklauf die Auslesewerte. Anfangs leere Moden bleiben dabei leer. Der reversible Schreibschritt und die Altersverschiebung sind zusätzliche Operationen. Der Nachweis betrifft die regionale Ablesbarkeit der vorzeichenbehafteten Ausgabe. Die Wahl der Kontakte und unbegrenzte Rückgewinnung bleiben offen.

## Prüfung und Grenzen

- [Bezüge zum bestehenden Glossar](GLOSSAR_BEZUEGE.tsv) mit 162 Kennungen. Zu den früheren 149 kommen in A.1 13 weitere fachliche Bezüge. Die Tabelle enthält 118 fachliche Zuordnungen, 21 lokale Festlegungen, 13 Belegarten oder Prüfgrenzen und zehn Namen oder Begriffe der Fallstudie. [Textzeugen](KONTEXT.tsv) und [weitere Treffer](FUNDSTELLEN.tsv) dienen der Kontrolle. Die früheren Themenverweise auf geplante Arbeiten bleiben als solche bestehen. Kein neues Glossar im Lesetext.
- 36 konkrete Regeln für Einführungen. Die alten Fassungen von L494, L514 und L941 wurden einzeln als künstliche Doppelung eingesetzt und jeweils abgewiesen. Das ist eine Kontrolle konkreter Formulierungen. Eine sinngleiche Umformulierung kann ihr entgehen.
- [PDF-Protokoll](PDF.tsv) mit 365 Seiten, 683 Lesezeichen, 646 gedruckten Einträgen, 2.170 internen Linkflächen und 3.590 URI-Flächen. Die 2.910 S1-Verweise auf Lean und der weitere in Y.1 sind je Paper unverändert. Kein neuer Lean-Lauf. Die letzte TeX-Runde meldete nur Paketwarnungen zu unicode-math und der ausgeschalteten Shell-Funktion für epstopdf.
- [244 nummerierte Ziele](SECTIONS.tsv), 559 Marken und 30 fest beschriftete lokale Verweise. In der früheren externen Prüftabelle war für 14 Stationsverweise pauschal S. 1 eingetragen. Die Stationstabelle steht in beiden A.2-Fassungen auf S. 2. Die Kontrolle bestimmt die Seite jetzt im PDF und prüft dort alle 13 Stationsnamen. Die übrigen 230 Ziele blieben gleich.
- [Revisionsgebundene Verweise](TARGETS.tsv) bleiben nachvollziehbar. Aus den unveränderten PDFs zeigen 77 Linkflächen auf weiterhin verfügbare Vorfassungen. Ein Wechsel der eingebetteten Zieladressen würde auch die Prüfsummen der verweisenden Dateien ändern. Die neuen Paare verweisen untereinander auf die neuen Dateinamen. Alle 22 von Y.1 zitierten Quellbereiche sind inhaltlich und byteweise identisch. Fremde Server wurden nicht erneut abgerufen.
- Die drei neuen PDFs wurden je dreimal mit deaktivierter Shell-Ausführung gesetzt. [Builddaten](BUILD.json) · [Satzprotokolle, AUX, TOC und OUT](TYPESET.zip). Die interne Prüfung kontrolliert die Satzdaten und vergleicht die Dateien mit den gepinnten Git-Objekten. Die inhaltliche Beurteilung bleibt dem Review vorbehalten.

### Wiederholung

Im Checkout des eingereichten Prüfstands werden Python 3 mit PyMuPDF 1.26.6, Git, Node und die in der [Basisprüfung](../terminology-review-d238d923/README.md) verwendeten Git-Objekte für Antrag und Glossar benötigt. Für die vorliegende Differenzprüfung reichen die Commits 9b6b12cb, 40c2757f, aa3972fd, 4d23ebce und f2fd9cd2 zusätzlich zum Einreichungsstand.

    D=evidence/chatgpt/review-a2-objection-eight-4d23ebce
    sha256sum -c "$D/SHA256SUMS"
    node papers/verify.mjs
    python3 -IB "$D/check.py" --repo .
