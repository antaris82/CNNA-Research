# CNNA · Tägliche Änderungen auf GitHub

Die Berichte erscheinen um 05:00 Uhr Berliner Zeit unter [`papers/reports/`](https://github.com/antaris82/CNNA-Research/tree/reports/papers-daily/papers/reports). Die Datei `JJJJ-MM-TT.md` trägt das Berliner Datum des Laufs. Das erste reguläre Berichtsdatum ist der 31. Dezember 2026.

## Was ein Bericht erfasst

- Das Zeitfenster umfasst die 24 Stunden bis zum Abruf auf GitHub. Beginn und Ende stehen in UTC und Berliner Ortszeit im Bericht. Maßgeblich für die zeitliche Einordnung eines Commits ist sein Committer-Zeitstempel. Der Zeitpunkt eines Pushs oder einer späteren Integration kann davon abweichen.
- Jeder Bericht verlinkt den tatsächlich abgefragten [Hauptzweig](https://github.com/antaris82/CNNA-Research/tree/main) und den [Paperstand](https://github.com/antaris82/CNNA-Research/tree/evidence/chatgpt/series-s1-7ccf5859/papers) über ihre vollständigen Commit-IDs. Inhaltliche Änderungen werden den betroffenen Papern und Beweispflichten zugeordnet, soweit die Quellen das belegen.
- Änderungen auf `main`, Paperfassungen, Kandidaten, Prüfnachweise und Freigaben werden getrennt ausgewiesen. Verschieben sich Zweige oder Tags zwischen zwei Abrufen, steht das gesondert im Bericht. Für Zweige, die zwischen zwei Abrufen angelegt und wieder gelöscht wurden, kann die Erfassung lückenhaft sein.
- Bei Zeitumstellung oder einem verspäteten Lauf bleibt das Fenster 24 Stunden lang. Eine Lücke oder Überschneidung zum vorigen Abruf wird kenntlich gemacht. Einträge außerhalb des Fensters sind als Nachtrag gekennzeichnet.
- Auch ein Tag ohne Änderungen erhält einen Eintrag. Fehlende Daten werden ausdrücklich genannt.

## Ablage und Nachvollziehbarkeit

Das Archiv liegt auf `reports/papers-daily`. Der Zweig wurde vom [damaligen Stand der Serie](https://github.com/antaris82/CNNA-Research/tree/0c1fe65fb3afc9f486e49d81ba0518066d697922/papers) abgezweigt. Die dort mitgeführten Manuskripte zeigen diesen Ausgangsstand. Für spätere Fassungen gelten die Links im jeweiligen Bericht.

Unter [refs/](refs/) liegen die beobachteten Zweig- und Tagstände. Der [Startbestand](refs/initial.tsv) vom 2026-12-30T05:21:44.960Z enthält 966 Zweige und 0 Tags. Das Archiv selbst bleibt aus der Auswertung ausgeschlossen. Jeder Lauf liest die aktuellen GitHub-Referenzen erneut. Die Berichte ändern weder Manuskripte noch Register, Voten oder Freigaben.
