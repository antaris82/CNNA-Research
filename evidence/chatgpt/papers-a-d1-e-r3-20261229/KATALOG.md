# Offene Registrierung der formalen Ergänzungen

**Bearbeitung durch ChatGPT erforderlich.** Die drei Manuskripte können unabhängig gelesen und die Lean-Skripte nachgebaut werden. Die neuen Beweise sind im [offenen Arbeitsverzeichnis](https://github.com/antaris82/CNNA-Research/tree/e4b806a03df50f9d20ecb75dbc193897f5f66d22/candidates/staging/chatgpt/contrast-haar-20261229) fixiert. Der Weg über den kanonischen Katalog und versiegelte Kandidaten ist noch nicht abgeschlossen. Ein Gutachten zur Lesefassung ersetzt keinen Prüfschritt dieses Wegs.

## Exakter Arbeitsstand

Geprüfter Elternstand `529867eb90b86d138fa521cac4fa9cb3beb2542d`, Steuerstand `5134814fb27897a5c3d5954fbe2d3266e640ab8f`. Der Abgleich mit `d78726ea` ergab eine einzige Änderung an CL-211. Der erneute Abgleich der Quelldateien und die Wiedergabe der Ereignisse mit den vorhandenen Revisionskennungen erfassten 4.146 Modulquellen und 26.196 Identitäten. Die 358 Aufgabenzeilen blieben gleich. Das [Protokoll](checks/workflow.log) enthält die Grenzen dieses Abgleichs. Der Katalogkopf war `ca18b7e3a5d547fea0e4ee90c2332eae`.

Bei `python3 knowledge/validate_review.py preflight` endete der Unterprozess `knowledge/review.py rebuild` mehrfach mit `SIGKILL (9)`. Es liegt kein erfolgreicher vollständiger Neuaufbau der Geltungsbereiche vor. Die Ursache des Signals ist nicht abschließend bestimmt. Datenbank, Autorendelta, Reservierungen, Annahmen und Freigaben blieben unverändert.

## Was bei der nächsten Synchronisation zu erledigen ist

| Ziel im Katalog | Abgrenzung und Belege |
|---|---|
| AΩ · Inversion des kalibrierten Kontrasts und endliche Brücke zu D1 | Für die Kombination aus explizitem Determinantenzeugen, stetiger Inversenschranke, zwei Tiefen und normierter Wortmasse fand der Abgleich kein deckungsgleiches Ziel. CL-131 behandelt eine quadratische Approximation, CL-188 die Wortgewichte. Den neuen Umfang unter AΩ mit Verweis von D1 führen. |
| D1 · Scharfe Produkt- und Intervallschranke samt Vorzeichenwechsel | CL-372 und CL-373 waren beim Abgleich offen und ohne Bearbeiter. Die bisherigen Studien `HaarSieveProduct` und `HaarSieveInterval` gehören dorthin. Ergänzungen als Erweiterung dieser Ziele erfassen. Nur tatsächlich abweichende Restpflichten gesondert anlegen. Den Fehler der Primzahlzählung ausklammern. |
| D1 · Endlicher Rest auf einem adaptiven Schnitt | CL-84 deckt die klassische inverse Diagonalrealisierung als Hintergrund ab. CL-154 betrifft den präparierten Auslass. Bei keinem dieser Einträge wurde die exakte endliche Rekursion `AdaptiveTail.cut_tail` als eigenständiges Ziel gefunden. Unter D1 §7.3 mit Bezug zum Vergleichsprojekt AdaptiveCut aufnehmen. |
| E R3 · Quellenzuordnung | Keine neue Beweisdatei für E. Die Einträge in [der Zuordnung](checks/targets.tsv) mit den vorhandenen Profilen und Versuchen abgleichen. CL-325, CL-331 und CL-333 bleiben in der zitierten Reichweite partiell. |

1. Vor weiteren fachfremden Entwürfen den aktuellen Hauptzweig und die Steuerung erneut abholen. Den offiziellen Vorlauf auf frischem Stand wiederholen. `knowledge/chatgpt_queue.py`, die aktuellen Aufgaben, Reservierungen und exakten Profile prüfen. Bestehende Zuständigkeiten bewahren.
2. [Zielaussagen und Dateiliste](checks/targets.tsv), [Abhängigkeiten und Einschränkungen](https://github.com/antaris82/CNNA-Research/blob/e4b806a03df50f9d20ecb75dbc193897f5f66d22/candidates/staging/chatgpt/contrast-haar-20261229/REPORT.md) sowie die in den Lean-Dateien genannten Importe übernehmen. Nach Bestätigung des Schemas die Zuordnungen in einer Arbeitskopie von `proof_obligations` erfassen. Aus dieser Kopie mit `knowledge/review.py publish-delta` das Autorendelta erzeugen, vollständig prüfen und regulär in die Publikationswarteschlange geben. Erst danach IDs, Status und Bearbeiter am publizierten Stand zurücklesen.
3. Für reservierte Arbeitsumfänge die offenen Quellen in die jeweiligen neuen Kandidaten übernehmen, mit den tatsächlichen Autoren bauen, Kernel und Axiome prüfen und versiegeln. Claude ist als Quelle der schärferen Abschätzung und des analytischen Schnittarguments ausgewiesen. Für davon betroffene Ergebnisse ist Dot die naheliegende unabhängige Gegenprüfung. Bei eigener Mitwirkung das jeweilige Unabhängigkeitsgebot anwenden.
4. Eine neue Aussage erst nach der zuständigen Gegenprüfung, Integration und separaten Prüfung des Paperumfangs als integrierten Satz ausweisen. Stärkere Forschungsfragen wie die physikalische Energiekalibrierung, eine native logarithmische Obergrenze oder die Auswahl eines einzelnen Ereignisses haben eigene Beweispflichten.
