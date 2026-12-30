# Beschlussvorlage für X.1R1 und Y.1R5

Stand vom 30. Dezember 2026 auf [Serienstand 6e37090c](https://github.com/antaris82/CNNA-Research/tree/6e37090cf3bb15df38602b7bb014c483576c91b8/papers). Zwei getrennte Voten sind in [#76](https://github.com/antaris82/CNNA-Research/issues/76) erbeten. Die früheren Voten zu Y.1R4 werden nicht übertragen. Beide Entwürfe liegen außerhalb der 14 S1-Paper. Freigabe und Aktivierung bleiben beim Herausgeber.

## A · Vollständige Auslagerung

| Bisher in Y.1R4 | Vorgeschlagene Fassung |
|---|---|
| Anleitung auf S. 1–5 | [Y.1R5 · How?!](../../../papers/Y.1/CNNA_Y1R5_EN.pdf) mit einem ausgearbeiteten Beispiel auf S. 2 und dem bisherigen Einstieg für andere Fachgebiete |
| `4–13 auf S. 6–15 | [X.1R1 · What counts as a check?](../../../papers/X.1/CNNA_X1R1_EN.pdf) `1–10 auf S. 2–11. Nur der einleitende Übergang aus dem ersten Teil entfällt. |
| Anhang I und acht Literaturangaben auf S. 16 | X.1 S. 13, wortgleich einschließlich der Beiträge und der offenen externen Prüfung |
| Bestandszahlen aus der Suchanleitung | X.1 S. 1, während die acht ausführbaren Befehle in Y.1 S. 5 bleiben |
| Daten und Prüfskripte aus Y.1/Study | [X.1/Study](../../../papers/X.1/Study/README.md) mit denselben Eingaben und Sollausgaben. Das Skript für die Befehle liest das neue Begleitpaper. |

[Quelltext X.1](../../../papers/X.1/CNNA_X1R1_EN.tex) · [Quelltext Y.1](../../../papers/Y.1/CNNA_Y1R5_EN.tex) · [frühere Fassung mit ihrem damaligen Datenstand](https://github.com/antaris82/CNNA-Research/tree/6e37090cf3bb15df38602b7bb014c483576c91b8/papers/Y.1)

Der [Querverweis-Patch](links.patch) bleibt separat. Er führt A.2R16 zur Anleitung und von der Frage der Namensnennung nach X.1 §9, Z.1R7 zur Anleitung und zum verlagerten Inventar. Vor einer späteren Übernahme den Zweignamen durch die beschlossene Commit-ID ersetzen und die dann aktuellen Manuskripte neu setzen und prüfen. Das Serienregister und die Bestandsfassungen wurden nicht geändert.

## B · Anschluss an den bestehenden Tagesbericht

[Auftragszusatz zur Abstimmung](../../../papers/X.1/Daily/job-appendix.md) · [Leser und Verfahren](../../../papers/X.1/Daily/README.md) · [Erste Beobachtung](../../../papers/X.1/Daily/pilot.json)

X.1 §11 wertet den [Probelauf](https://github.com/antaris82/CNNA-Research/blob/bbeeba2b3ba08aa85af945356c761bd6c27bf7da/papers/reports/2026-12-30.md) aus. Das Beispiel zur Nachtragung vergleicht ausschließlich die 14 aktiven Zeilen des [damaligen Registers](https://github.com/antaris82/CNNA-Research/blob/0c1fe65fb3afc9f486e49d81ba0518066d697922/papers/SERIES.tsv) und des [späteren Registers](https://github.com/antaris82/CNNA-Research/blob/8b8feea6ef0542fe9a27aa6d439d9690ffe8348d/papers/SERIES.tsv). Der spätere Stand liegt außerhalb des Berichtsfensters. Die historischen 319 veröffentlichten Batches und 369 Anträge bleiben unverändert.

Der Zusatz präzisiert die ohnehin vorgesehenen TSV-Dateien und einen maschinenlesbaren Vermerk. Er regt einen belegten Übergang pro geeignetem Bericht an. Das bestehende Archiv bleibt die einzige Quelle. X.1 wird nur bei einer bewussten Revision aktualisiert. Der Vorschlag verlangt weder eine zweite Automation noch tägliche Schreibzugriffe auf die Paper. Aktiver Auftrag und Archiv bleiben unangetastet. Der abgeglichene Auftragstext hatte als UTF-8 ohne zusätzlichen Zeilenumbruch die SHA-256 `a5d5e5bdbe73f0ed46bc739727e108db9ab4bf641c462bfabf593f55edd78563`. Bei zwischenzeitlichen Änderungen muss der Zusatz an die neue Fassung angepasst werden.

## Prüfung und Grenzen

[Protokoll](CHECKS.log) · [Prüfprogramm](verify.py) · [SHA-256](SHA256SUMS)

Beide PDFs wurden mit pdfLaTeX in drei Durchläufen ohne Shell-Escape gesetzt. Die Abschlussläufe hatten keine übervollen Boxen oder offenen Verweise. Das Paket epstopdf weist auf die abgeschaltete Shell hin. Die interne Navigation wurde überprüft. Die externen Links wurden strukturell kontrolliert, die verlinkte Literatur wurde nicht erneut begutachtet.

Für den Nachlauf ein vollständiges Repository mit den fixierten Git-Objekten und einen getrennten, sauberen Code-Checkout bei `1f91a2127cb34fcc04724cb8ab4554310972d50e` verwenden. Der Code-Checkout muss die benötigten Objekte in seiner Git-Datenbank sehen. Python ab 3.11, PyMuPDF, Poppler und Git werden benötigt. Vom Stamm des Vorschlagszweigs aus ausführen.

    sha256sum -c evidence/chatgpt/xy-split-6e37090c/SHA256SUMS
    (cd "$CODE" && python3 knowledge/review.py rebuild)
    python3 -B evidence/chatgpt/xy-split-6e37090c/verify.py "$CODE"

Die drei historischen Ergebnisse, die beiden Register und der echte Probelauf wurden nachgerechnet. Das zukünftige TSV-Format wurde in einem isolierten Git-Repository getestet. Endstände können vorübergehend angelegte und wieder entfernte Zweige nicht zeigen. Die erneute Berechnung belegt die Konsistenz der erfassten Referenzen. Sie beweist weder deren damalige Vollständigkeit auf GitHub noch Unabhängigkeit der Beteiligten oder eine wissenschaftliche Erfolgsquote.
