# X.1 und der tägliche Änderungsbericht

**Zur Abstimmung.** Zusatz zum bestehenden Auftrag „CNNA – täglicher Änderungsbericht“. Der Zeitpunkt bleibt täglich 05:00 Uhr in Europe/Berlin. Die Abschnitte 1 bis 7 des Auftrags gelten weiter. Dieser Entwurf löst keine Änderung am Job aus.

## Vorgeschlagener Zusatz zum Auftrag

8. Der tägliche Bericht ist zugleich die Beobachtungsquelle für Paper X.1. Verwende weiterhin einen einzigen Bericht im vorhandenen Archiv. Behalte den knappen Einstieg und die Datenschutzregeln bei. Trenne Y.1 als Anleitung und X.1 als Fallstudie von der S1-Auswahl. Solange die Auslagerung zur Abstimmung steht, führe sie unter Vorschlägen. Prüfe bei jedem Lauf die maßgeblichen Stände. Das Archiv schreibt keine Manuskripte, Voten oder Register fort.

9. Nutze unter den bereits vorgesehenen Belegen, wenn vorhanden, **einen konkret nachprüfbaren Übergang** aus dem Berichtszeitraum. Zeige kurz, was sich am Wortlaut einer Behauptung, an einer nachweislich zugehörigen Prüfung oder an ihrer Übernahme geändert hat. Verlinke Quelle und Vorzustand mit vollständiger Revision, ein Votum mit Permalink und den Eintrag oder die Integration mit ihrem eigenen Beleg. Vermerke fehlende Zuordnung ausdrücklich. Identische Datei-Hashes bei nachgetragenem Votum sind ein eigener Befund. Gib keinen neuen Prüferfolg allein aufgrund einer Registeränderung an. Fehlt ein geeigneter Fall, genügen die normalen Angaben. Keine Rangfolge und keine Schlussfolgerung über wissenschaftliche Produktivität aus Commitzahlen.

10. Behalte die bestehenden Dateien und Links bei. Fixiere für eine vollständige Erhebung die sechs Spalten der bereits vorgesehenen Commitliste als tabulatorgetrennte UTF-8-Daten in dieser Reihenfolge.

    sha	committed_utc	url	on_main	in_window	since_previous

Eine Zeile pro vollständiger kleingeschriebener Commit-SHA. UTC mit Sekunden und Z. Vollständiger Link `https://github.com/antaris82/CNNA-Research/commit/<sha>`. Die beiden Indikatoren haben Werte `1` oder `0`. Das Fenster ist `(T−24h,T]`. Verwende `new` genau dann, wenn der Commit beim letzten vollständigen Referenzstand von keiner erfassten Referenz erreichbar war, sonst `known`. Erfasst werden alle Commits im Fenster und zusätzlich alle älteren, seit dem Vergleich neu erreichbaren Commits. Für letztere gilt `in_window=0` und `since_previous=new`. Ein älterer, vorher bereits bekannter Commit, der neu auf main erscheint, bleibt als gesonderter Befund im Bericht. Zukünftige Committer-Zeiten gesondert kenntlich machen und aus den beiden Zählungen heraushalten. Die leere vollständige Liste enthält die Kopfzeile.

11. Am Ende des Markdown-Berichts steht eine maschinenlesbare Zeile gemäß diesem Muster. Setze Dateiname des letzten früheren vollständigen Referenzstands und tatsächlich gewählten Paperzweig jedes Mal neu ein. Nutze gegebenenfalls den neutralisierten Ref-Namen aus der Tabelle. Verlinke die beiden Tabellen im Text mit den relativen Zielen `refs/JJJJ-MM-TT.tsv` und `commits/JJJJ-MM-TT.tsv`. Gib die vollständigen SHAs für main, Paper und gegebenenfalls Steuerung wie bisher im Text an.

    <!-- X1-v1 {"status":"complete","previous":"2026-12-30.tsv","paper_ref":"refs/heads/evidence/chatgpt/series-s1-7ccf5859"} -->

Ist die Erhebung lückenhaft, markiere sie im Text und mit `<!-- X1-v1 {"status":"partial"} -->`. Lege dabei keinen neuen Vergleichsstand an. Der fehlende Wert bleibt unbekannt. Das erste Startinventar genügt als Vergleich für Referenzen. Erst ein voriger vollständiger Tagesbericht liefert ein zweites Berichtsfenster. Vergleiche die Zeitpunkte in UTC und trenne sich überschneidende Fenster und Nachträge. Historische Zählungen der Fallstudie bleiben eingefroren.

12. Ergänze bei der ohnehin vorgesehenen Rücklese den lokalen Abgleich mit `observe.py` aus der dann freigegebenen X.1-Fassung, wenn der vollständige Git-Objektbestand verfügbar ist. Gib ihm die tatsächliche, nach dem Speichern ermittelte Archiv-Commit-SHA und das Berliner Berichtsdatum. Fehlt diese zweite Kontrolle oder scheitert sie, sage das ausdrücklich. Die Ausgabe bleibt lokal. Schreibe keine weitere Datei auf GitHub und verändere den Bericht nicht nachträglich. Ein positives Ergebnis prüft die gespeicherten Listen relativ zu den erfassten Referenzen. Die Vollständigkeit des Live-Abrufs ist separat zu belegen.
