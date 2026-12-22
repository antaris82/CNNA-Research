# Prüfbasis und Wiederholung

Stand `7b829b5c7146d2162c44ccaa4504653cb8e5cd3a`. Die Rekonstruktion aus Git-Bundle und Connector wurde mit objektweisen Git-Hashes, Baumvergleich und `git fsck --full --strict` geprüft. Die ergänzenden Hostobjekte `4d3030ba` und `764e0ec8` mussten für den Katalog-Replay nachgezogen werden. Die Vorprüfung ergab 0 Konflikte und 0 ungebundene Einträge. Vor dieser Änderung standen die zehn verknüpften Aufgaben auf open. Die drei Abschlüsse CL-238 bis CL-240 und CL-288 waren bereits vorhanden.

## Suche vor der Einordnung

[Search.py.txt](Search.py.txt) protokolliert die thematischen Suchläufe. [search-db2.tsv](search-db2.tsv) enthält die Dateizahlen je Begriffsfamilie und danach die passenden Katalog-IDs. Abgedeckt sind alle 4.746 vom Basiskommit verfolgten Lean-Dateien, darunter 788 unter candidates und 323 unter knowledge. Auch Prosa, inaktive Entwürfe und andere von Git als Text gelesene Dateien werden durchsucht. Getrennt dazu werden die Spalten der rekonstruierten Tabelle proof_obligations ausgewertet. Mehrfachtreffer zwischen Themen sind gewollt. Ein Musterfund ist keine Bestätigung der mathematischen Bedeutung. Die genaue Zuordnung steht im [Haupttext](../README.md), in [Born.md](../Born.md) und in den beiden Teilstudien.

Zum Wiederholen im Wurzelverzeichnis mit der zu diesem Basiskommit wiedergegebenen Datenbank arbeiten. Das Suchskript liegt im neuen Stand. Der Pfad im zweiten Argument darf auf eine Kopie der Basisprojektion zeigen.

```bash
python3 knowledge/reports/PAPER_H/single_omega/checks/Search.py.txt 7b829b5c7146d2162c44ccaa4504653cb8e5cd3a /pfad/zur/Basisprojektion.sqlite
```

Die Hilfsprogramme liegen entsprechend der Publikationsregel als inaktive Textbelege vor. Sie sind weder ausführbar markiert noch Teil von CI oder Produktivcode.

## Lean und Kernel

[replay.py.txt](replay.py.txt) prüft 1.174 zugeordnete Eingabequellen mit SHA-256, darunter die früheren Studien. Die Liste [dependencies.tsv](dependencies.tsv) dokumentiert den textuellen Importabgleich, keinen vollständigen formalen Export. In der Spalte zur Herkunft bedeutet cache übereinstimmende Quelle und vorliegendes Objekt, built ein in der aktuellen Arbeit erzeugtes Objekt. Der abschließende Lauf baut in einem frischen temporären Verzeichnis alle 25 benötigten Studienmodule und Importverweise sowie vierzehn zu prüfende Module. Für die bereits registrierten Projektimporte wurden passende kompilierte Objekte verwendet. Die ältere Datei JointStep.lean stimmt bytegenau mit `Phase3_0261.CL288JointStep` überein. Das Skript ersetzt sie im temporären Verzeichnis durch genau einen Import des integrierten Moduls. So liegen die vollständigen Antworten und der bereits registrierte CL-288-Entscheid im gleichen Namensraum vor.

Mit Lean 4.35.0 und einem vorbereiteten Projektcache aus dem Repository-Wurzelverzeichnis ausführen. Weitere Suchpfade können als Argumente übergeben werden. Es ist kein vollständiger Neuaufbau des Projekts erforderlich, sofern die erfassten registrierten Abhängigkeiten als passende Objekte vorliegen.

```bash
python3 knowledge/reports/PAPER_H/single_omega/checks/replay.py.txt
```

[replay.log](replay.log) dokumentiert den erfolgreichen Lauf mit Warnungen als Fehler, Kernel-Replay aller 39 temporären Module und 151 einzelnen Axiomabfragen. Die zwölf neuen zentralen Module enthalten 98 öffentliche Theoreme, 18 private Hilfssätze und 20 Definitionen. Die aus dem früheren Zweig übernommenen Algebraentwürfe ergänzen 33 Theoreme. Die unabhängigen Teilrechnungen [Gedächtnis](../memory/Zuordnung.md) und [Transport](../diagonal/README.md) enthalten weitere 43 bzw. 55 Theoreme und ihre eigenen Protokolle mit insgesamt 128 Axiomabfragen. Zusammen ergeben sich 196 neue öffentliche Theoreme und die 33 nachgeprüften Algebraresultate. Es sind Hilfssätze mitgezählt. Pro Axiomabfrage wurden höchstens `propext` und `Quot.sound` zugelassen. Kein unbeschränkter Neuaufbau, kein projektweiter Abhängigkeitsexport, keine Versiegelung und keine unabhängige Projektannahme.

## Gegenrechnungen

* `python3 knowledge/reports/PAPER_H/single_omega/BornChecks.py.txt` reproduziert 41.637 rationale Prüfauswertungen. Die Hilfsrechnung im Unterordner memory erfasst 6.144 exakte Dreischrittbahnen und einen eigenen Summierbarkeitstest.
* Die [früheren Rechnungen](../../selection_bounds/README.md) wurden erneut mit Node 24.24.0 ausgeführt. Die generierten Lean-Texte stimmen bytegenau. Es gibt fünf geringfügig abweichende numerische Werte bei identischen Prüfzahlen. Die numerische Stützung der Optimierung ist vom Lean-Nachweis der polynomialen Gleichungen getrennt.
* Die gesonderten Teilstudien hatten bei ihrem Lauf die Basis c388dead. Der einzige nachfolgende Commit bis zur hier angegebenen Basis ergänzte unter candidates/CL-295 und knowledge/events/dot. Die verwendeten Quellen blieben unverändert.
