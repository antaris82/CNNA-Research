# X.1 · Prüfung des Probelaufs vom 30. Dezember 2026

**Stand 09:47:57.796639 UTC, 10:47:57.796639 Uhr Berlin.** Die drei Dateien unter `original/` sind die unveränderten Ausgaben des privaten Probelaufs. „Privat“ im Protokoll bezeichnet den damaligen Ablageort. Der [erste Tagesbericht](https://github.com/antaris82/CNNA-Research/blob/bbeeba2b3ba08aa85af945356c761bd6c27bf7da/papers/reports/2026-12-30.md) bleibt die Vergleichsbasis für den nächsten regulären Lauf. Dieser Belegzweig entstand nach dem Messzeitpunkt und gehört nicht zu den 981 damals erfassten Zweigen.

[Prüfprotokoll](original/CNNA_X1_Pruefprotokoll_20261230.md) · [Commitliste](original/CNNA_X1_Commits_20261230_104757.tsv) · [ZIP mit den fünf Tabellen und dem Protokoll](original/CNNA_X1_Probelauf_20261230_104757.zip) · [Fehlerfälle](FAILURE_CASES.tsv) · [Prüfsummen](SHA256SUMS)

## Was sich unabhängig wiederholen lässt

Ein vollständiger lokaler Klon muss die Objekte der damals erfassten Zweigspitzen, des ersten Berichts und des Lesers enthalten. Im Wurzelverzeichnis des Klons mit Python ab 3.11, Git und Zeitzonendaten für Europe/Berlin ausführen.

~~~sh
d=evidence/chatgpt/x1-trial-20261230-104757
(cd "$d" && sha256sum -c SHA256SUMS)
python3 -I -B "$d/replay.py" .
~~~

Der [Wiederholungstest](replay.py) nutzt einen lokalen Wegwerfklon mit den ursprünglichen Spitzen und einem lesenden Zugriff auf die Git-Objekte. Die drei Skripte unter `tests/` sind unverändert aus dem Probelauf übernommen. Der neue Rahmen stellt die Eingaben wieder her und liest den [unveränderten Leser](https://github.com/antaris82/CNNA-Research/blob/86df2c55a26c03a63b69128bd692952b0ee03d53/papers/X.1/Daily/observe.py) nur von seinem geprüften Commit. Er ändert weder die Ausgangsdateien noch die Referenzen des Klons und benötigt keinen Schreibzugriff auf GitHub. Eine fehlende Revision beendet die Prüfung.

1. [capture.py](tests/capture.py) verfolgt Eltern und Committer-Zeiten in den rohen Git-Objekten. Es rekonstruiert 3.919 erreichbare Commits, 152 im Fenster, davon 121 in beiden Fenstern und 31 neu. Die 84 herausgefallenen bleiben erreichbar. Die Referenz-, Änderungs- und Commit-Tabellen müssen bytegleich mit den Dateien im ZIP sein.
2. [readcheck.py](tests/readcheck.py) vergleicht jede Zeile mit der unabhängigen Berechnung über `git rev-list`. Fälle 1 bis 11 verändern die Tabelle, die Referenzen, die Vergleichsdaten oder die Zeitreihenfolge. Sechs gesonderte Grenzfälle zählen nicht zu den 16 Fehlertests.
3. [simulate.py](tests/simulate.py) prüft den vollständigen Aufruf mit einem synthetischen Folgetag und den eingefrorenen Zweigspitzen. Nur dieser Test hat 32 Zeilen. Die Zahl ist keine Prognose. Fälle 12 bis 16 prüfen die Datumsbindung, einen falschen Status trotz neuer Prüfsumme, eine falsche Prüfsumme, eine unvollständige Marke und einen falschen Vorgänger. Am 30. Dezember akzeptiert der vollständige Leser nur den ursprünglichen Archiv-Commit. Deshalb wird der spätere Live-Abruf über seine Tabellenfunktionen geprüft.
4. Jeder negative Test muss den vorgesehenen Fehler auslösen. Der Rahmen vergleicht Bezeichnung und Fehlermeldung mit [allen 16 erwarteten Ergebnissen](FAILURE_CASES.tsv).

Die Wiederholung kann die damalige GitHub-Sicht nicht erneut live beobachten. Sie rekonstruiert die ursprüngliche Zweigliste aus der archivierten Messung. Die beiden historischen Git-Abfragen waren bytegleich, die Registrierung der Zweignamen wurde über elf GitHub-Seiten abgeglichen. Der lokale Test belegt die Rechnung relativ zu dieser Stichprobe.

## Prüfzeit und Eintragszeit

Bei den Übergängen [0c1fe65f → 8b8feea6](https://github.com/antaris82/CNNA-Research/compare/0c1fe65fb3afc9f486e49d81ba0518066d697922...8b8feea6ef0542fe9a27aa6d439d9690ffe8348d) und [6e37090c → 097792eb](https://github.com/antaris82/CNNA-Research/compare/6e37090cf3bb15df38602b7bb014c483576c91b8...097792eb07b0985eae5f72de8cab01fa537fd8b1) änderten sich in den 14 jeweils aktiven Zeilen ausschließlich 20 bzw. zwei Votumsfelder. Der Test berechnet auch die Prüfsummen der zugrunde liegenden TeX- und PDF-Dateien neu. Diese Beobachtung betrifft Manuskripte. Über geänderte Lean-Beweise oder deren Integration lässt sie allein keine Aussage zu.

Am späteren [Messstand](https://github.com/antaris82/CNNA-Research/blob/3aff4e7fa449e3f7ec472530beaca3a37aa12909/papers/SERIES.tsv) waren wiederum zehn Felder offen. [Dot um 09:34:08 UTC](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216586717) und [Claude um 09:46:53 UTC](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216897159) hatten bereits über die fünf [exakten Paare](https://github.com/antaris82/CNNA-Research/tree/2f0593d4550aca87894a99792db4ffc32cc4e228/papers) geschrieben. Für B.1R10 verlangte Claude eine Änderung. Die Zuordnung belegt deshalb zehn abgegebene Beurteilungen, keinen einstimmigen Abschluss. Die inhaltliche Einordnung der Kommentare ist anhand der Permalinks zu prüfen. Der automatische Test vergleicht Dateistände und Registerwerte.

Die Voten gelten für ihre jeweiligen Fassungen. Die Laufdaten und die historischen Zählungen der Fallstudie werden durch dieses Paket nicht fortgeschrieben. Die technische Wiederholung durch den Verfasser ersetzt keine unabhängige Prüfung.
