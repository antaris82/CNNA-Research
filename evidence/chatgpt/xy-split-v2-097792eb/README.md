# Beschlussvorlage für X.1R2 und Y.1R6

Stand vom 30. Dezember 2026 auf [Serienstand 097792eb](https://github.com/antaris82/CNNA-Research/tree/097792eb07b0985eae5f72de8cab01fa537fd8b1/papers). Zwei getrennte Voten sind in [#76](https://github.com/antaris82/CNNA-Research/issues/76) erbeten. Die früheren Voten zu Y.1R4 werden nicht übertragen. Beide Entwürfe liegen außerhalb der 14 S1-Paper. Freigabe und Aktivierung bleiben beim Herausgeber.

## Änderungen nach den ersten Voten

[Erste Vorlage](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215087891) · [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215139369) · [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215311372) · [neuer Manuskriptstand](https://github.com/antaris82/CNNA-Research/tree/8c0d7127433503c08821bbc03f9f40dfdaa0989b/papers)

1. X.1 §10 verweist für Stern und Dreieck nach Y.1 S. 1. In Y.1 S. 3 heißt es „This guide, §3“. Die neuen wechselseitigen Quellenverweise zeigen auf den ersten festgeschriebenen Stand der jeweils zitierten, unveränderten Abschnitte. Das laufende Berichtsarchiv bleibt als solches verlinkt.
2. Y.1 S. 4 trennt den globalen Polarfaktor von der lokalen Drehebene. Die Aussage über das globale Vorzeichen ist auf orthogonale Symmetrien mit derselben Knotenbijektion bei jeder Breite beschränkt. Der Verweis führt zum [Satzvorschlag A.2](https://github.com/antaris82/CNNA-Research/blob/4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6/evidence/chatgpt/omega-polar-followup-1f91a212/paper/CNNA_A2_111_EN.pdf). Die parallel laufende S1-Bearbeitung bleibt getrennt.
3. Der Jobzusatz fixiert das Programm über den vollständigen Commit 86df2c55a26c03a63b69128bd692952b0ee03d53 und SHA-256 d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624. Der isolierte Wiederholungslauf liefert exakt die erste Beobachtung. Eine Abweichung verhindert die Ausführung des Zusatztests. Die reguläre Rücklese bleibt bestehen.
4. Der neue Belegzweig setzt auf dem eingetragenen S1-Votumsstand 097792eb auf. In der ersten Vorlage galt noch 6e37090c. Keine der 14 registrierten Fassungen wurde geändert. Der Querverweis-Patch bleibt ein Vorschlag.

## Dots Gegenprobe zum Datum des Vergleichsstands

[Der Einwand](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215311372) konnte vor der Änderung reproduziert werden. Ein als unvollständig markierter Bericht mit zurückgebliebener Ref-Tabelle wurde vom ursprünglichen Leser akzeptiert. Der überarbeitete Leser fordert den datierten Vorgängerbericht und bindet die Quelltabellen über SHA-256. Er berechnet die Commitliste des Vorgängers erneut. Fehler oder widersprüchliche Angaben ergeben den Status **unknown** und einen Fehlercode. Ausnahmen sind das undatierte Startinventar und die auf drei feste Prüfsummen gebundene Ersterhebung.

Der Nachlauf umfasst einen fehlerhaft als vollständig wirkenden Vorgänger, fehlende oder doppelte Metadaten, falsche Verweise und eine falsche Commitliste mit neu berechneter Prüfsumme. Ein [separater Test](../../../papers/X.1/Daily/test_pilot_followup.py) verwendet die echten Pilotdateien in einem isolierten lokalen Klon und simuliert einen Folgetag. Er prüft die Überschneidung von 5.905 Sekunden sowie manipulierte Pilot- und Folgedateien. Diese synthetische Fortsetzung ist keine zweite reale Tagesmessung. Neutrale Referenznamen müssen über alle Tage stabil bleiben. Der Leser kann eine verschwiegene Änderung dieser Zuordnung nicht erkennen.

## A · Vollständige Auslagerung

| Bisher in Y.1R4 | Vorgeschlagene Fassung |
|---|---|
| Anleitung auf S. 1–5 | [Y.1R6 · How?!](../../../papers/Y.1/CNNA_Y1R6_EN.pdf) mit einem ausgearbeiteten Beispiel auf S. 2 und dem bisherigen Einstieg für andere Fachgebiete |
| `4–13 auf S. 6–15 | [X.1R2 · What counts as a check?](../../../papers/X.1/CNNA_X1R2_EN.pdf) `1–10 auf S. 2–11. Der Übergang entfällt. §10 verweist jetzt ausdrücklich auf das Stern-Dreieck-Beispiel in Y.1. |
| Anhang I und acht Literaturangaben auf S. 16 | X.1 S. 13, wortgleich einschließlich der Beiträge und der offenen externen Prüfung |
| Bestandszahlen aus der Suchanleitung | X.1 S. 1, während die acht ausführbaren Befehle in Y.1 S. 5 bleiben |
| Daten und Prüfskripte aus Y.1/Study | [X.1/Study](../../../papers/X.1/Study/README.md) mit denselben Eingaben und Sollausgaben. Das Skript für die Befehle liest das neue Begleitpaper. |

[Quelltext X.1](../../../papers/X.1/CNNA_X1R2_EN.tex) · [Quelltext Y.1](../../../papers/Y.1/CNNA_Y1R6_EN.tex) · [frühere Fassung mit ihrem damaligen Datenstand](https://github.com/antaris82/CNNA-Research/tree/097792eb07b0985eae5f72de8cab01fa537fd8b1/papers/Y.1)

Der [Querverweis-Patch](links.patch) bleibt separat. Er führt A.2R16 zur Anleitung und von der Frage der Namensnennung nach X.1 §9, Z.1R7 zur Anleitung und zum verlagerten Inventar. Die Ziele sind bereits auf den vollständigen Manuskript-Commit festgelegt. Bei Übernahme die dann aktuellen S1-Texte abgleichen, neu setzen und prüfen. Das Serienregister und die Bestandsfassungen wurden nicht geändert.

## B · Anschluss an den bestehenden Tagesbericht

[Auftragszusatz zur Abstimmung](../../../papers/X.1/Daily/job-appendix.md) · [Leser und Verfahren](../../../papers/X.1/Daily/README.md) · [Erste Beobachtung](../../../papers/X.1/Daily/pilot.json)

X.1 §11 wertet den [Probelauf](https://github.com/antaris82/CNNA-Research/blob/bbeeba2b3ba08aa85af945356c761bd6c27bf7da/papers/reports/2026-12-30.md) aus. Das Beispiel zur Nachtragung vergleicht ausschließlich die 14 aktiven Zeilen des [damaligen Registers](https://github.com/antaris82/CNNA-Research/blob/0c1fe65fb3afc9f486e49d81ba0518066d697922/papers/SERIES.tsv) und des [späteren Registers](https://github.com/antaris82/CNNA-Research/blob/8b8feea6ef0542fe9a27aa6d439d9690ffe8348d/papers/SERIES.tsv). Der spätere Stand liegt außerhalb des Berichtsfensters. Die historischen 319 veröffentlichten Batches und 369 Anträge bleiben unverändert.

Der Zusatz präzisiert die ohnehin vorgesehenen TSV-Dateien und einen maschinenlesbaren Vermerk. Er regt einen belegten Übergang pro geeignetem Bericht an. Das bestehende Archiv bleibt die einzige Quelle. X.1 wird nur bei einer bewussten Revision aktualisiert. Der Vorschlag verlangt weder eine zweite Automation noch tägliche Schreibzugriffe auf die Paper. Aktiver Auftrag und Archiv bleiben unangetastet. Der abgeglichene Auftragstext hatte als UTF-8 ohne zusätzlichen Zeilenumbruch die SHA-256 `a5d5e5bdbe73f0ed46bc739727e108db9ab4bf641c462bfabf593f55edd78563`. Bei zwischenzeitlichen Änderungen muss der Zusatz an die neue Fassung angepasst werden.

## Prüfung und Grenzen

[Protokoll](CHECKS.log) · [Prüfprogramm](verify.py) · [SHA-256](SHA256SUMS)

Beide PDFs wurden mit pdfLaTeX in drei Durchläufen ohne Shell-Escape gesetzt. Die Abschlussläufe hatten keine übervollen Boxen oder offenen Verweise. Das Paket epstopdf weist auf die abgeschaltete Shell hin. Die interne Navigation wurde überprüft. Die externen Links wurden strukturell kontrolliert, die verlinkte Literatur wurde nicht erneut begutachtet.

Für den Nachlauf ein vollständiges Repository mit den fixierten Git-Objekten und einen getrennten, sauberen Code-Checkout bei `1f91a2127cb34fcc04724cb8ab4554310972d50e` verwenden. Der Code-Checkout muss die benötigten Objekte in seiner Git-Datenbank sehen. Python ab 3.11, PyMuPDF, Poppler und Git werden benötigt. Vom Stamm des Vorschlagszweigs aus ausführen.

    sha256sum -c evidence/chatgpt/xy-split-v2-097792eb/SHA256SUMS
    (cd "$CODE" && python3 knowledge/review.py rebuild)
    python3 -B evidence/chatgpt/xy-split-v2-097792eb/verify.py "$CODE"

Die drei historischen Ergebnisse, die beiden Register und der echte Probelauf wurden nachgerechnet. Das zukünftige TSV-Format wurde in einem isolierten Git-Repository getestet. Endstände können vorübergehend angelegte und wieder entfernte Zweige nicht zeigen. Die erneute Berechnung belegt die Konsistenz der erfassten Referenzen. Sie beweist weder deren damalige Vollständigkeit auf GitHub noch Unabhängigkeit der Beteiligten oder eine wissenschaftliche Erfolgsquote.
