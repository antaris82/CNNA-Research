# Paper A · Ein Baum, zwei Sektoren und eine einzige Ausnahme

**Prüffassung vom 28. Dezember 2026 für #76.** Die deutsche und englische Langfassung führen das Beispiel $(q,r,k)=(2,3,1)$ vom Hauptsatz bis zur Drehung, der Zwischenprojektion und der Haar-Spur. Satz 5 und Satz 6 behalten ihre Nummern. Die unabhängige Gegenprüfung dieser neuen Fassung steht aus.

## Revisionsstand

| Bestandteil | Festgelegte Quelle |
|---|---|
| Vorgängerfassung von Paper A | [5bf4bf33](https://github.com/antaris82/CNNA-Research/commit/5bf4bf33595d636248b948e0cc3558e54699dac9) |
| Nativer Stand mit Lean 4.35.0 | [a289477c](https://github.com/antaris82/CNNA-Research/tree/a289477c3bd955d13f2642bae9fb41fff3df646c) |
| D1 mit Intervallrechnung | [f25b0075](https://github.com/antaris82/CNNA-Research/tree/f25b007564cb4d74a1545cb9244c4be161bb6795/candidates/staging/chatgpt/haar-sieve) |
| Sieben Zusatzdateien | [42772c0a](https://github.com/antaris82/CNNA-Research/tree/42772c0a94bb3b96887ac6d35648a5d187ce7f9b/evidence/chatgpt/cnna-paper-a-omega-5bf4bf33/proof) |
| Ankerproben und Protokolle | [4a0f9988](https://github.com/antaris82/CNNA-Research/tree/4a0f9988872c35d1e25853d85e38e51418343144/evidence/chatgpt/cnna-paper-a-omega-5bf4bf33/audit) |

Die Dateien unter `proof/` ergänzen den Artikel im Reviewzweig. Die beiden D1-Quellen entsprechen bytegenau dem angegebenen D1-Stand. `BridgeAE.lean` ist das frühere Prüflemma von Claude. Die vier Dateien `PaperA_*.lean` sind Ergänzungen von ChatGPT. Die Einordnung als zusätzliche Prüfdaten ändert den produktiven Lean-Bestand und den Katalogstatus von D1 nicht.

## Prüfpfad für das Gegenlesen

| Stelle | Präzise Frage | Beleg und Grenze |
|---|---|---|
| §§1 und 6.1–6.3 | Welches Paar kreuzt sich? | Beim selben nichtleeren, bei $q$ zulässigen Weg gilt $2\le q<r$. Der Kommutator der relativen Übergänge stimmt mit dem der gekreuzten Sektorprojektionen überein. Rational ist das Kosinusquadrat des einzigen nichttrivialen Hauptwinkels. Die Ausnahme $(2,6,2)$ hat auf der Ebene Ordnung drei und auf dem ganzen Träger Ordnung sechs. Die Tabelle umfasst auch identische, verschachtelte und kantendisjunkte Sektoren. |
| §§3 und 5.3 | Welche Daten bestimmen die Orientierung? | Gleiche beschriftete Terminalabstände liefern dieselbe freie Matrix. [recover_parent](proof/PaperA_Complements.lean#L55-L68) benutzt die ganze nach Start und Breite indizierte Operatorfamilie mit zwei verschiedenen zugelassenen Kindern je Sektor. Die Operatorgleichung gilt auf allen Eingaben. |
| §6.4 | Was kehrt über das Komplement zurück? | [bridge_A_to_E](proof/BridgeAE.lean#L8-L19) beweist die Iterationen im binär-ternären Fall. Aus der Ebenenform und $PJe=0$ folgen $T_2m=m/8$ und $T_1^2m=9m/16$. Die Differenz ist $-7m/16$. Die Zahlenrechnung und das Einfügen von $I=P+(I-P)$ stehen im Text. Die Apparatur benötigt weitere Daten. |
| §6.5 | Bestimmt ein Winkel beide Breiten? | $(2,4)$ und $(3,9)$ liefern beide $1/6$ für Länge eins. Ihre zweiten Werte sind $5/24$ und $5/27$. [two_angles_determine_widths](proof/PaperA_TwoAngles.lean#L63-L69) beweist die Injektivität für zwei exakte Werte desselben Breitenpaars. |
| §6.6 | Wie gelangt die Winkelformel zu D1? | [path_angle_trace und angleRatio_eq](proof/PaperA_D1.lean#L32-L48) identifizieren nach Normierung den Quotienten mit $(1-1/q)\tau_{2k}(q)$. [angleProduct_eq und angleProduct_bound](proof/PaperA_D1.lean#L49-L80) behandeln eine beliebige endliche Auswahl und beliebige größere Breiten. Die Grenzlesart des Vorfaktors folgt aus $q^{-2k}\le4^{-k}$. |
| §6.6 | Welcher Fehler wird geschätzt? | Bei Auswahl der Primzahlen folgt die Interpretation über eine volle Periode aus dem chinesischen Restsatz. Für $\{2,3\}$ und $k=2$ ergibt sich der relative Spurfehler $2/27$. [intervalRemainder_haar_bound](proof/HaarSieveInterval.lean#L394-L405) kontrolliert die Änderung des Zählrests bei Ersatz der Dichte. Eine Schranke für $\pi(x)-\operatorname{Li}(x)$ wird daraus nicht abgeleitet. |
| §§7.1–7.3 | Was ist am Viererstern formalisiert? | Unter den Symmetrie-, Nullsummen- und Invarianzbedingungen von `b12Target` ist die Form ein Vielfaches von $Q_{\rm full}-P_{\rm full}$. Beide Vorzeichen sind möglich. $P_{\rm full}$ ist die Blattkontrastprojektion. Im gewählten Vorzeichen ist der Vergleich des Zentrums mit dem Blattmittel positiv. Der markierte Basiswechsel und die Normierung $\sqrt{2/3}$ sind analytisch hergeleitet. [PaperA_Screen](proof/PaperA_Screen.lean#L18-L55) beweist in den angegebenen Karten die beiden Rückwege, die Paarung auf der Haar-Ebene, Vierteldrehung und Spiegelung. Die Rückabbildung auf der Haar-Seite gilt für sichtbare Vektoren. |
| §§8.1 und 8.4 | Welche globale Verträglichkeit scheitert? | [scalar und no_common_complex_structure](proof/PaperA_Complements.lean#L84-L104) verlangen Kommutation mit beiden gewählten Geschwisterkomplementen jedes Sektors. Die lokale Wahl einer komplexen Struktur bleibt möglich. Bei der Zeitdichte vergleicht `equal_iff` die beiden Moden bei eingeschalteter Reflexion. Der Phasenwechsel $z_2\mapsto-z_2$ ist eine andere Operation. |
| §§9–10 sowie B | Welche Grenzen gelten? | Die genannten Moduli, Repräsentanten und Auswahlannahmen gehören zum jeweiligen Satz. Klassische Vergleichsrechnungen, markierte Daten, isolierte Kandidaten und Modellinterpretationen werden getrennt ausgewiesen. |

## Quellprüfung

Beide Texte haben genau 359 verschiedene Lean-Zeilenverweise. Es gibt drei disjunkte Gruppen.

| Gruppe | Bereiche | Module | Verschiedene Deklarationen | Axiomfrei | Nur propext | Nur Quot.sound | Beide |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Nativer Lean-Lauf](audit/anchor-probe.log) | 320 | 188 | 691 | 120 | 23 | 82 | 466 |
| [Zusatzlauf](audit/supplement.log) | 25 | 7 | 44 | 1 | 1 | 8 | 34 |
| Andere Quellverweise | 14 | – | – | – | – | – | – |

Die [native Liste](audit/native-targets.tsv) enthält sämtliche 286 Bereiche des Vorgängers und 34 weitere. Für alle 615 früheren Deklarationen stimmen Modul, Name, Anfangszeile und Axiomprofil überein. 76 Deklarationen sind hinzugekommen. Die [Zusatzliste](audit/supplement-targets.tsv) erfasst die sieben separat gebauten Dateien. Ein überlappender Bereich kann ausschließlich bereits erfasste Deklarationen treffen. Jede Deklaration erscheint im Protokoll nur beim ersten Treffer. Beide Proben brechen bei einem leeren Bereich oder einem unerwarteten Axiom ab.

Für die 188 nativen Module wurden die Lean-Quellen mit dem festen Git-Stand verglichen und die gebauten Module mit `leanchecker --verbose` erneut geprüft. Die benutzten nativen Buildartefakte stammen aus dem vorhandenen Build mit gezieltem Nachbau der zusätzlich benötigten Sternmodule. Alle sieben Zusatzmodule wurden aus den enthaltenen Quellen mit `-DwarningAsError=true` übersetzt und im Kernel erneut geprüft. Die isolierte Wiederholung beider Ankerproben liefert bytegleiche Ausgaben.

Die 14 übrigen Zeilenverweise führen auf Exportwerkzeuge, frühere einzelne Prüflemmas, die klassischen mathlib-Vergleiche und einen isolierten Kandidaten. Geprüft sind ihre Dateien und Zeilenbereiche. Sie zählen zu keinem der beiden neuen Kernel-Läufe. Drei weitere Verweise führen auf vollständige Lean-Dateien ohne Zeilenauswahl. Der Modul-Replay erfasst die genannten Zielmodule. Er ist kein Neubau des gesamten Repositories. Eine gültige Deklaration allein garantiert weder die Übersetzung noch den Geltungsbereich der Prosa.

## Sprach- und Layoutabgleich

[Satzabgleich_DE_EN.tsv](Satzabgleich_DE_EN.tsv) enthält 1 032 zugeordnete Einheiten aus 340 Textblöcken. Dazu zählen Sätze, freistehende Formeln, Tabellenzellen, Überschriften, Kastentitel und zwei Codeblöcke. Die Abschnitte 11, 12 und 13 der Tabelle entsprechen A, B und C im Druck. Abschnitt 0 enthält Titel und Zusammenfassung. Die [Verweisliste](Verweise.tsv) enthält beide Beschriftungen jedes Links. In allen Zeilen stimmen die Formeln und Zahlenfolgen überein. Bei der inhaltlichen Durchsicht standen insbesondere Quantoren, Negationen, Datenauswahl, Grenzwerte und Beweisstatus im Vordergrund. Die semantische Prüfung ist redaktionell.

Die druckfertigen TeX-Dateien enthalten in gleicher Reihenfolge 769 mathematische Ausdrücke, 578 externe und 24 interne Verweise sowie dieselben drei mathematischen Zeichnungen und dieselben Codeblöcke. Jedes PDF hat 60 Lesezeichen und 406 verschiedene externe Ziele. Alle internen Links zeigen auf die vorgesehenen Überschriften. Alle 335 externen Ziele der Vorgängerversion bleiben enthalten. Die 387 verschiedenen GitHub-Dateiziele wurden anhand ihrer Quellen und der angegebenen Zeilen geprüft. Die übrigen externen Webziele wurden auf Übereinstimmung geprüft. Der Seitenumbruch ist sprachabhängig. Deutsch hat 32, Englisch 30 Seiten.

## Rationale Kontrollen

Der Python-Code aus Anhang A wurde aus beiden TeX-Fassungen extrahiert, auf Identität geprüft und ausgeführt. Die Ausgabe stimmt mit dem Abdruck überein. Er prüft 256 endliche Bäume, vier Sternbeispiele und 224 Winkelwerte aus der Widerstandsrekursion. Die zusätzlichen Rechnungen kontrollieren 780 Breitenpaare, 6 240 Winkel-Spur-Identitäten, 4 088 ausgewählte Produkte einschließlich der leeren Auswahl, 20 Dichtevergleiche und alle 24 Anordnungen der vier Kinder. Eine rationale Ebenenrechnung prüft beide Orientierungen des binär-ternären Beispiels. Die Tests sind endliche Gegenproben.

## Reproduktion

Das Archiv `CNNA_Paper_A_Pruefnachweis.zip` enthält die Zusatzmodule, Ankerproben, beide historischen Vergleichsdateien, Rohprotokolle, Prüftabellen, die Manuskriptquellen als Markdown, Satzwerkzeuge und Kontrollprogramme. Die PDF- und TeX-Dateien liegen neben dem Archiv. Jede TeX-Datei lässt sich eigenständig zweimal mit XeLaTeX übersetzen.

1. Im entpackten Archiv mit `sha256sum -c SHA256SUMS` die Dateien prüfen.
2. In einem getrennten Checkout von `a289477c3bd955d13f2642bae9fb41fff3df646c` die in `audit/native-targets.tsv` genannten Module mit Lean 4.35.0 bauen. Die erste Spalte enthält die Modulnamen. Der Prüfpfad benötigt die entsprechenden OLean-Dateien in `.lake/build/lib/lean`.
3. Im Archiv `bash replay.sh /pfad/zum/gebauten/checkout` ausführen. Für einen kürzeren Kontrolllauf ohne erneuten Replay der 188 nativen Module kann das zweite Argument `probes` verwendet werden. Beide Varianten übersetzen die Zusatzdateien und vergleichen beide Protokolle bytegenau.
4. Für den Sprachabgleich im Ordner `manuscript` die Programme `python3 parallel-text.py`, `python3 pair.py test` und `python3 alignment.py` ausführen. Für den zusätzlichen Druckabgleich sind Pandoc, XeLaTeX und PyMuPDF nötig. Das Skript `bash render.sh` erzeugt dort beide TeX-Dateien und PDFs neu und prüft die Links. Die PDF-Binärdateien können sich durch Erzeugungszeit und TeX-Umgebung unterscheiden.

Die angefragte unabhängige Prüfung betrifft diese Überarbeitung. Ältere Gutachten belegen ausschließlich die von ihnen untersuchten Fassungen.
