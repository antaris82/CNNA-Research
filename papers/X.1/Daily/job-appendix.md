# X.1 und der tägliche Änderungsbericht

**Zur Abstimmung.** Zusatz zum bestehenden Auftrag „CNNA – täglicher Änderungsbericht“. Der Zeitpunkt bleibt täglich 05:00 Uhr in Europe/Berlin. Die Abschnitte 1 bis 7 des Auftrags gelten weiter. Dieser Entwurf löst keine Änderung am Job aus.

## Vorgeschlagener Zusatz zum Auftrag

8. Der tägliche Bericht ist zugleich die Beobachtungsquelle für Paper X.1. Verwende weiterhin einen einzigen Bericht im vorhandenen Archiv. Behalte den knappen Einstieg und die Datenschutzregeln bei. Trenne Y.1 als Anleitung und X.1 als Fallstudie von der S1-Auswahl. Solange die Auslagerung zur Abstimmung steht, führe sie unter Vorschlägen. Prüfe bei jedem Lauf die maßgeblichen Stände. Das Archiv schreibt keine Manuskripte, Voten oder Register fort.

9. Nutze unter den bereits vorgesehenen Belegen, wenn vorhanden, **einen konkret nachprüfbaren Übergang** aus dem Berichtszeitraum. Zeige kurz, was sich am Wortlaut einer Behauptung, an einer nachweislich zugehörigen Prüfung oder an ihrer Übernahme geändert hat. Verlinke Quelle und Vorzustand mit vollständiger Revision, ein Votum mit Permalink und den Eintrag oder die Integration mit ihrem eigenen Beleg. Vermerke fehlende Zuordnung ausdrücklich. Identische Datei-Hashes bei nachgetragenem Votum sind ein eigener Befund. Gib keinen neuen Prüferfolg allein aufgrund einer Registeränderung an. Fehlt ein geeigneter Fall, genügen die normalen Angaben. Keine Rangfolge und keine Schlussfolgerung über wissenschaftliche Produktivität aus Commitzahlen.

10. Behalte die bestehenden Dateien und Links bei. Fixiere für eine vollständige Erhebung die sechs Spalten der bereits vorgesehenen Commitliste als tabulatorgetrennte UTF-8-Daten in dieser Reihenfolge.

    sha	committed_utc	url	on_main	in_window	since_previous

Eine Zeile pro vollständiger kleingeschriebener Commit-SHA. UTC mit Sekunden und Z. Vollständiger Link `https://github.com/antaris82/CNNA-Research/commit/<sha>`. Die beiden Indikatoren haben Werte `1` oder `0`. Das Fenster ist `(T−24h,T]`. Verwende `new` genau dann, wenn der Commit beim letzten vollständigen Referenzstand von keiner erfassten Referenz erreichbar war, sonst `known`. Erfasst werden alle Commits im Fenster und zusätzlich alle älteren, seit dem Vergleich neu erreichbaren Commits. Für letztere gilt `in_window=0` und `since_previous=new`. Ein älterer, vorher bereits bekannter Commit, der neu auf main erscheint, bleibt als gesonderter Befund im Bericht. Zukünftige Committer-Zeiten gesondert kenntlich machen und aus den beiden Zählungen heraushalten. Die leere vollständige Liste enthält die Kopfzeile.

11. Am Ende des Markdown-Berichts steht eine maschinenlesbare Zeile gemäß diesem Muster. Setze Dateiname des letzten früheren vollständigen Referenzstands und tatsächlich gewählten Paperzweig jedes Mal neu ein. Nutze gegebenenfalls den neutralisierten Ref-Namen aus der Tabelle. Derselbe Ref-Name muss an allen Tagen dasselbe neutrale Kennzeichen erhalten. Bei einem Bruch der Zuordnung weise die Vergleichslücke aus. Runde Zeitstempel im Datenteil nicht. Vergib keinen Status als vollständig, wenn die Daten nicht gebunden sind. Verlinke die beiden Tabellen im Text mit den relativen Zielen `refs/JJJJ-MM-TT.tsv` und `commits/JJJJ-MM-TT.tsv`. Gib die vollständigen SHAs für main, Paper und gegebenenfalls Steuerung wie bisher im Text an.

Berechne über die endgültigen Dateibytes der heutigen Ref-Tabelle, der heutigen Commitliste und der früheren Ref-Tabelle jeweils SHA-256. Ersetze die Platzhalter durch 64 kleine Hexadezimalzeichen. Die Marke steht im Quelltext auf genau einer Zeile.

    <!-- X1-v1 {"status":"complete","previous":"2026-12-30.tsv","paper_ref":"refs/heads/evidence/chatgpt/series-s1-7ccf5859","refs_sha256":"<heutige Refs>","commits_sha256":"<heutige Commits>","previous_refs_sha256":"<frühere Refs>"} -->

Prüfe auch den früheren Vergleichsstand. Eine datierte Ref-Datei allein reicht nicht aus. Der zugehörige Bericht muss vollständig markiert sein und zu seinen Quelltabellen passen. Ein unvollständiger Bericht ohne Ref-Datei bleibt eine dokumentierte Lücke. Bei einer verwaisten Ref-Datei, widersprüchlicher Bindung oder fehlender Prüfung keinen falschen Nullwert und keinen stillen Ersatzvergleich bilden. Einzige Ausnahmen von der regulären Marke sind das Startinventar und die exakt überprüften Dateien des [Probelaufs](https://github.com/antaris82/CNNA-Research/tree/bbeeba2b3ba08aa85af945356c761bd6c27bf7da/papers/reports).

Ist die Erhebung lückenhaft, markiere sie im Text und mit `<!-- X1-v1 {"status":"partial"} -->`. Lege dabei keinen neuen Vergleichsstand an. Der fehlende Wert bleibt unbekannt. Das erste Startinventar genügt als Vergleich für Referenzen. Erst ein voriger vollständiger Tagesbericht liefert ein zweites Berichtsfenster. Vergleiche die Zeitpunkte in UTC und trenne sich überschneidende Fenster und Nachträge. Historische Zählungen der Fallstudie bleiben eingefroren.

12. Ergänze bei der ohnehin vorgesehenen Rücklese einen lokalen Abgleich mit genau der folgenden, unveränderlich festgelegten Datei aus antaris82/CNNA-Research.

    Commit    86df2c55a26c03a63b69128bd692952b0ee03d53
    Pfad      papers/X.1/Daily/observe.py
    SHA-256   d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624

Prüfe vor jedem Ausführen die vollständige Commit-ID und den SHA-256-Wert über die unveränderten Dateibytes. Nur diese geprüfte lokale Kopie darf im Rahmen des Zusatzes mit Python im isolierten Modus ausgeführt werden. Keine Datei von einem beweglichen Zweig nachladen. Eine Änderung des Programms benötigt eine neue Festlegung beider Werte. Verwende als Argumente das vollständige lokale Git-Repository, den nach dem Speichern ermittelten Archiv-Commit des Tages und das Berliner Berichtsdatum. Der Archiv-Commit des Tages ist von der festen Programmversion zu unterscheiden.

    python3 -I -B "$GEPRUEFTE_DATEI" "$REPO" "$ARCHIV_COMMIT" "$DATUM_BERLIN"

Bei einer Abweichung, fehlendem Zugriff oder unvollständigem Objektbestand entfällt dieser lokale Lauf. Melde die ausstehende oder fehlgeschlagene Kontrolle ausdrücklich. Der bestehende Bericht samt regulärer Rücklese bleibt möglich. Die Ausgabe des Zusatztests bleibt lokal. Schreibe keine weitere Datei auf GitHub und verändere den Bericht nicht nachträglich. Ein positives Ergebnis prüft die gespeicherten Listen relativ zu den erfassten Referenzen. Die Vollständigkeit des Live-Abrufs ist separat zu belegen.
