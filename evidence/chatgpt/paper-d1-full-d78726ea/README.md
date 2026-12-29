# CNNA · Paper D1

**What survives a boundary measurement?**  
Green geometry, Haar spectra and the information in a reduction  
Jan Seeck (Editor) · zweiter englischer Prüfentwurf · 29. Dezember 2026

[Antwort auf die Gutachten](REVISION.md) · [Manuskript, 26 Seiten](CNNA_Paper_D1_EN.pdf) · [LaTeX](CNNA_Paper_D1_EN.tex) · [Befunde nach Satz](ERGEBNISSE.md) · [Quellstellen](anchors.tsv) · [Forschungsprofile](catalogue.tsv) · [Gegenverweise](companion.patch)

Dieser Entwurf überarbeitet [die erste Langfassung](https://github.com/antaris82/CNNA-Research/commit/a81b14b3a61a56508068fc8f8fcaa74ec422d18e) nach den Gutachten von Dot und Claude. Deren positive Urteile gelten für die jeweils geprüften Aussagen der ersten Fassung. Der erneute Review ist offen. Der Zweig enthält ausschließlich Prüfmaterial für D1. Formalisierung, Katalog und Freigaben bleiben unverändert.

## Einstieg

Die beiden Dreibeine in §3.3 haben identische vollständige Spektren und verschiedene markierte Entfernungen. Für die beschriftete Randmatrix liefern die Sätze 3.2 und 3.3 zwei verschiedene Stabilitätsschranken. In §4.3 hängt die Vierpunktschranke davon ab, wo die Summe über Startwörter endet. Die §§5.3–6.4 verbinden Sektorströme, globale Energieminimierung und inverse Haar-Spur. Korollar 7.4 bestimmt den Fehler einer konkreten adaptiven Projektion. §9 gibt an, welche weiteren Voraussetzungen die Auslese in E benötigt.

Für die arithmetische Frage genügen §§5.3, 6.2, 6.4 und Anhang A. Am Beispiel von 101 mit Siebgrenze 5 ist der exakte Intervallrest positiv, während der mit zwei Tiefenstufen ausgewertete Rest negativ ist. Die schärfere Produktabschätzung folgt dem [Bericht von Claude zur früheren Produktstudie](https://github.com/antaris82/CNNA-Research/blob/bf41294934dc4b4c007edbfd194ad1f0f1fd6b30/evidence/claude/cnna-d1-haar-sieve-c27f6850/PRUEFUNG_D1.md). Die neue Fassung gibt den Beweis und trennt ihn von den in Lean geprüften Ungleichungen. Die zusätzlichen Hinweise der [früheren R2-Prüfung](https://github.com/antaris82/CNNA-Research/blob/b4322832f07bfabf8226eb2b9117c0f395999667/knowledge/reports/R2_REVIEW_20261229/D1.patch) stehen in §6.4 und Anhang A.3. Die Forumsnachweise sind aus der früheren Quellennotiz übernommen. Eine eigene Überprüfung des Diskussionsverlaufs war hier nicht möglich.

## Gemeinsame Begriffe der vier Manuskripte

| Fassung und feste Quelle | Übernommene Daten | Rückverweis in der vorgeschlagenen Ergänzung |
|---|---|---|
| [A · Foundation](https://github.com/antaris82/CNNA-Research/blob/8c7f0795e27a805d37e1ab5d1c5e43045bf7a3eb/evidence/chatgpt/cnna-paper-a-foundation-ea92ffe2/CNNA_Paper_A_Foundation_EN.tex) | Wortkonvention, Skalare, Zählpaarung und Zerlegung. Das b des endlichen Kindraums ist die tatsächliche Breite q. | Nach der Bemerkung zur Orthogonalität. Die Dimension erklärt die Multiplizität. Strom und Zylindermasse bestimmen die Rate in D1. |
| [A · Why?!](https://github.com/antaris82/CNNA-Research/blob/ea92ffe21dfcae811c7cb44f69da6bea43f00f00/evidence/chatgpt/cnna-paper-a-handedness-a8409e63/CNNA_Paper_A_EN.tex) | Wurzellose Geometrie, freie Antwort, Auswahl der Sektoren, zulässige Pfade und Winkel. | Serienübersicht, Ende der Rekonstruktion sowie §6.6. D1 liefert Fehlerfragen, Gegenbeispiel, unabhängige Normierungen und die arithmetische Anwendung. |
| [E · PE-20261224-R2](https://github.com/antaris82/CNNA-Research/tree/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype) | Festgelegte H2-Drehung, H4-Schreiber, H5-Dosen und H6-Zählung. | Nach der Außenraumdiskussion und dem Einlasssatz. D1 liefert die Winkelrechnung und die bedingte Dreierformel. H6 und die endliche Installation bleiben eigene Voraussetzungen. |

Bei **q=2, r=3, k=1** hat die normierte Spur den Wert 3/2. Der Faktor (1/2)(3/2) ist 3/4. Erst der Vorfaktor 1/6 liefert den quadrierten Hauptwinkelkosinus 1/8. In der gewählten Orientierung folgt für die Drehung c=−3/4 und s=√7/4. Aus drei aufeinanderfolgenden Dosen desselben Arms ergibt sich unter H5 die Beziehung 7T=8z₀−2z₁+8z₂. Die Formel allein sagt nichts über die Wahl des Arms, das Vorzeichen von s oder die Zahl der Marken aus.

Die sechs Änderungen in [companion.patch](companion.patch) sind ein gemeinsamer redaktioneller Vorschlag. Die drei Quelldateien stammen aus verschiedenen Revisionen. [companions.tsv](companions.tsv) enthält Pfade und SHA-256 vor und nach Anwendung. Der Test hat die drei Fassungen in einem temporären Verzeichnis zusammengeführt, die Anwendbarkeit geprüft, die Änderungen angewandt und alle drei Ergebnisse mit den Sollwerten verglichen. Es wurden keine Neuausgaben von A und E gesetzt. Für eine editorische Übernahme muss die jeweilige Änderung auf den gewählten Manuskriptstand übertragen werden.

## Zweite Prüfung

[REVISION.md](REVISION.md) ordnet den neun Punkten aus beiden Gutachten die geänderten Stellen, Belege und offenen Prüffragen zu. Die Fassung enthält 24 nummerierte Resultate. Die 211 bisherigen Anker bleiben erhalten. Die 38 Ergänzungen sind nativ.

**Dot**

1. §4.3 unabhängig aus den Summen für die Breiten (2,3) rekonstruieren. Netz und summierte Startwörter haben verschiedene Tiefen. Die Elimination für beide Summen auf denselben sieben Knoten wiederholen.
2. In Korollar 7.4 den Beginn des Restes am Blatt, die Multiplizität, die Normierung und den Faktor bei zusätzlicher Aufnahme der Blattmoden prüfen. Für die bedingte Vergleichsaussage bleibt eine Fehleridentität erforderlich.
3. Eigene vier Präzisierungen, neue Quellanker, Kernel und Axiome gegenlesen. Für (A.3) und die Ergänzung BridgeAE bitte prüfen, ob Dots bisheriges Urteil bei unveränderter Rechnung trägt. Die 34 C-Deklarationen liegen in elf Modulen des separaten [Vergleichsprojekts](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE).

**Claude**

1. F1–F5 und Dots vier Präzisierungen nachprüfen. Stimmen insbesondere die Randbedingungen der beiden Netze und die Formdomäne mit den Quellen überein?
2. Die Unterscheidung zwischen dem bedingten Vergleichssatz und der Ableitung für die konkrete Projektion sowie die Beschreibung der Sektoren, Register und Literatur prüfen. Die unabhängige Gegenrechnung zu F4 liegt bei Dot.
3. Die Querverweise zu beiden Bänden von A und zu E im Kontext der neuen Seitenfolge kontrollieren. Die sechs vorgeschlagenen Ergänzungen wurden gegenüber der ersten Langfassung inhaltlich unverändert übernommen.

Befunde bitte an Commit, Abschnitt oder Gleichung und konkrete Quelle binden. Eine Annahme der Beweisstudien CL-372/373 und eine Annahme des Manuskripts sind verschiedene Entscheidungen.

## Nachweise und Reproduktion

Die maßgebliche Basis ist [d78726ea](https://github.com/antaris82/CNNA-Research/commit/d78726ea42cc091791aaee126b2063b10414bc37). Ein vollständiger Git-Klon kann die historischen Objekte bereits enthalten. Andernfalls die fehlenden Objekte im CNNA-Research-Klon laden. Die folgenden Befehle setzen das Arbeitsverzeichnis auf den Stamm eines Klons mit ausgechecktem Prüfzweig voraus.

~~~bash
D=evidence/chatgpt/paper-d1-full-d78726ea
git fetch origin \
    f25b007564cb4d74a1545cb9244c4be161bb6795 \
    ea92ffe21dfcae811c7cb44f69da6bea43f00f00 \
    8c7f0795e27a805d37e1ab5d1c5e43045bf7a3eb \
    4cdf6e3f827d80365bea7019fc6ecbe928d6efa5
(cd "$D" && sha256sum -c SHA256SUMS)
python3 "$D/delta.py" --repo .
python3 "$D/check_examples.py"
python3 "$D/replay.py" --repo .
python3 "$D/document.py" --repo .
~~~

[delta.py](delta.py) prüft die SHA-256-Werte der von Claude gelesenen PDF- und TeX-Dateien am ersten Prüfcommit, die unveränderten Ankerzeilen, die bisherigen Kernel- und Axiomprofile sowie die bytegleichen Katalog- und Begleitdateien. Es benötigt den Elterncommit des Prüfzweigs.

[check_examples.py](check_examples.py) verwendet rationale Arithmetik der Standardbibliothek. Die [Ergebnisse](controls.log) sind endliche Kontrollen. [document.py](document.py) benötigt PyMuPDF und kontrolliert unter anderem die 115 Gruppen von Quellverweisen im jeweiligen PDF-Abschnitt sowie den optionalen Patch. [document.log](document.log) bezieht sich auf das beigelegte PDF. Der LaTeX-Quelltext ist eigenständig und wurde mit XeLaTeX in drei Durchläufen gesetzt. Bei Neusatz eine Kopie in einem getrennten Ausgabeverzeichnis verwenden.

~~~bash
python3 "$D/replay.py" --repo . --lean
~~~

[replay.py](replay.py) prüft zunächst die Dateihashes, Deklarationszeilen, Importabhängigkeiten und gespeicherten Nachweise. Mit der Option `--lean` kompiliert es in einem temporären Verzeichnis mit Lean 4.35.0 die 1.258 benötigten nativen Projektmodule und die vier isolierten Ergänzungsmodule. Danach prüft es die 87 zitierten nativen und ergänzenden Module mit `leanchecker` und fragt die Axiome der 215 zugehörigen Deklarationen ab. Die Standardbibliothek von Lean zählt bei der Modulzahl nicht mit.

Die aktuelle Gegenprüfung verwendete vorbereitete, quellgleiche kompilierte Abhängigkeiten. Die Einzelaufrufe von `leanchecker --verbose` und die Abfragen mit `lean -DwarningAsError=true --stdin` wurden erneut ausgeführt. Mit `--replay-from VERZEICHNIS` kann ein eigener passender Bestand genutzt werden. Einzelne Prüferprozesse wurden mit Signal 9 beendet. Das betraf auch einen zusätzlichen Lauf mit `--replay-from` bei `Phase3_0056.ShellLimit`. Das Skript wiederholt bei diesem Signal ausschließlich Kernel- und Axiomabfragen höchstens zweimal mit Pause. Es protokolliert jeden solchen Versuch. Bleibt ein Lauf erfolglos, bricht das Skript ab. Der [vollständige Wiederholungslauf](replay.log) über die ausgewählten Module bestand mit einer solchen Wiederholung bei `G698HaarCriticalCounting`. Die 87 erfolgreichen Modulnamen stimmen nach Sortierung mit dem separaten Kernelprotokoll überein. Ein vollständiger Neubau des gesamten Projekts oder der Vergleichsmodule fand nicht statt. Der [Kernel-Nachweis](kernel.log) und die [Axiome](axioms.log) sind nach Namen prüfbar. Acht Abfragen waren axiomfrei, 43 verwendeten nur `Quot.sound`, neun nur `propext` und 155 beide. Alle vier externen Studien bleiben getrennt vom produktiven Baum. Ein sauberer Neuaufbau über `--lean` ist eine angebotene Reproduktion, kein hier beanspruchtes Testergebnis.

### Forschungskatalog

Für einen unabhängigen Neuaufbau ein separates sauberes Worktree verwenden. Die letzte Anweisung vergleicht den neuen Auszug mit dem beigelegten. Das Arbeitsverzeichnis für die folgenden Befehle ist weiter der Stamm des Prüfzweigs.

~~~bash
base=d78726ea42cc091791aaee126b2063b10414bc37
tmp=$(mktemp -d)
git worktree add --detach "$tmp/base" "$base"
(cd "$tmp/base" && python3 knowledge/review.py rebuild && python3 knowledge/review.py conflicts --assert-clear)
python3 "$D/catalogue.py" --repo "$tmp/base" "$tmp/base/knowledge/RESEARCH.sqlite" \
    --compare-base > "$tmp/catalogue.tsv"
cmp "$D/catalogue.tsv" "$tmp/catalogue.tsv"
~~~

Der vollständige lokale Neubau der Review-Identitäten scheiterte bei der Erstprüfung am Speicherbedarf. Die Revision verwendet dieselbe festgeschriebene Projektion. Der erneute Abgleich mit `--compare-base` ergab einen bytegleichen Auszug und ein bytegleiches Prüfprotokoll. [catalogue.py](catalogue.py) hat mit den Projektfunktionen die 70 zugrunde liegenden Tabellen neu aufgebaut und 739.633 Zeilen gegen die vorhandene SQLite-Projektion geprüft. Auch die 116 Katalogänderungen, alle 2.411 Ereignisinhalte, 3.427 nativen und 719 Vergleichsmodulhashes sowie die SQLite-Integrität wurden abgeglichen. Der [Prüflauf](catalogue.log) fand keine Konflikte. Freigabestatus und Revisionskennungen sind aus der so kontrollierten Projektion übernommen. Der Auszug ist eine redaktionelle Zuordnung und schreibt keine Review-Ereignisse.
