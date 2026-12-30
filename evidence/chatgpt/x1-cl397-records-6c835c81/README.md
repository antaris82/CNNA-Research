# X.1 §11 · Was bedeutet ein vollständiges Votenregister?

Am 30. Dezember 2026 waren in einem Stand der Serie S1 alle 28 Votumsfelder mit PASS belegt. Sechs dieser Einträge verlangten zugleich einen Nachtrag zu CL-397. Als die drei betroffenen Papers mit neuen Dateipaaren eingereicht wurden, standen sechs Felder wieder auf PENDING. Alle früheren Voten blieben ihren Fassungen zugeordnet. Für die aktualisierten Fassungen kamen sechs neue Voten hinzu. Der [abschließende Registerstand](https://github.com/antaris82/CNNA-Research/blob/6c835c819651654b33cf6b979bdc74f1a2632149/papers/SERIES.tsv) enthält wieder 28 interne PASS, diesmal ohne den Nachtrag.

Diese Begleitprüfung bezieht sich auf den [eingereichten Stand](https://github.com/antaris82/CNNA-Research/tree/afa4a224bef9ecf47fbb3500f035bb773e5b3c69/evidence/chatgpt/s1-fta-93e99b32). Sie ändert weder Manuskripte noch Register. Maßgeblich für die Schlussprüfung sind die drei dort benannten [Dateipaare](https://github.com/antaris82/CNNA-Research/tree/a0110581ea83843d80110db99d09b428c576555c/papers) und der [Auftrag in #76](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8219103264).

## Sechs Registerstände

Gezählt wird je ein Feld pro Rolle und aktiver Fassung. Ein Kommentar kann mehrere Voten enthalten. Die letzte Zahl jeder Zeile ist eine Teilmenge der PASS-Spalte.

| Git-Stand | PASS | Änderung verlangt | PENDING | PASS mit explizitem CL-397-Nachtrag |
|---|---:|---:|---:|---:|
| [Messstand des Probelaufs](https://github.com/antaris82/CNNA-Research/blob/3aff4e7fa449e3f7ec472530beaca3a37aa12909/papers/SERIES.tsv) | 18 | 0 | 10 | 0 |
| [Eintrag der zehn Voten](https://github.com/antaris82/CNNA-Research/commit/9a766b776c2e9bad783a7972c087fc85a381b137) | 27 | 1 | 0 | 0 |
| [Einreichung von vier neuen Paaren](https://github.com/antaris82/CNNA-Research/blob/93e99b321e3db61d05f7c9825a5740159f7d3f7f/papers/SERIES.tsv) | 20 | 0 | 8 | 0 |
| [Eintrag der acht Voten](https://github.com/antaris82/CNNA-Research/commit/f8747862e479d6b93b247ad5c12a187278d11078) | 28 | 0 | 0 | 6 |
| [Einreichung des CL-397-Nachtrags](https://github.com/antaris82/CNNA-Research/blob/afa4a224bef9ecf47fbb3500f035bb773e5b3c69/papers/SERIES.tsv) | 22 | 0 | 6 | 0 |
| [Eintrag der sechs Schlussvoten](https://github.com/antaris82/CNNA-Research/commit/6c835c819651654b33cf6b979bdc74f1a2632149) | 28 | 0 | 0 | 0 |

[Maschinenlesbare Stände](STATES.tsv) · [24 Einzelbelege mit Zeitangaben und Dateiidentitäten](VOTES.tsv)

Beim ersten Eintrag verlangte Claude die Literaturkorrektur in B.1R10. B.1R11 erhielt dafür ein positives Votum. In der zweiten Runde betraf der Nachtrag zur inzwischen verfügbaren formalen Konstruktion A.2R18, B.1R11 und Z.1R9. C.1R11 behielt beide Voten. Für A.2R19, B.1R12 und Z.1R10 begann mit der Einreichung die Prüfung der Änderungen.

## Was die Zeitangaben zeigen

Im [Probelauf](https://github.com/antaris82/CNNA-Research/tree/388d0e7ee7e4a7caaeeca91d48de0d9ffe67d135/evidence/chatgpt/x1-trial-20261230-104757) ist die Zweigspitze um 09:47:57.796639 UTC eigens erfasst. [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216586717) und [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216897159) hatten bereits um 09:34:08 und 09:46:53 UTC geantwortet. Der Eintrag trägt die Committer-Zeit 10:25:00 UTC. In dieser Runde ist der Zustand zwischen Votum und Eintrag direkt beobachtet.

In der folgenden Runde erschienen die Kommentare von [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8218407434) und [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8218689455) um 10:48:21 und 10:59:53 UTC. Der Eintrag trägt die Committer-Zeit 11:06:13 UTC. Hier gibt es keinen zusätzlichen Tagesmesspunkt zwischen den Kommentaren und dem Eintrag. Deshalb bleibt die Spalte für die Beobachtungszeit leer. Die Git-Zeit bestimmt weder den Beginn der Prüfung noch den ersten sichtbaren Zeitpunkt einer Zweigänderung auf GitHub.

Die Schlussvoten für die drei aktualisierten Paare erschienen um [11:18:27 UTC von Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8219147124) und um [11:19:26 UTC von Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8219170379). Der Registercommit trägt die Zeit 11:20:37 UTC, also 12:20:37 Uhr in Berlin. Auch hier fehlt ein eigener Messpunkt des Tagesberichts zwischen den Voten und ihrem Eintrag. Geprüft wurden Änderungen und Satz. Bei eigenen Textbeiträgen beschränkt sich das Votum auf den Einbau.

Bei allen drei Einträgen änderten sich beim Eintrag ausschließlich die Votumsfelder. Die Prüfung vergleicht die TeX- und PDF-Bytes mit den jeweiligen Quellcommits. Sie trennt das spätere Ersetzen von vier und anschließend drei Paaren vom Nachtragen der Entscheidungen. Die Kommentare und ihre Zeitangaben wurden aus #76 übertragen. Für die inhaltliche Reichweite sind die verlinkten Texte maßgeblich. Eine externe Unabhängigkeit der Beteiligten lässt sich daraus nicht ableiten.

## Was bei CL-397 geprüft wurde

Der [Lean-Kandidat](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FNative.lean) ist ein eigener Gegenstand der Prüfung. Die [Gradinduktion](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FRoot.lean#L79-L101) benötigt keine Zerlegung aus vorher gelieferten Näherungslisten. Der [Listenproduzent](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/candidates/staging/chatgpt/cl397-fta-a6374033/lean/FLists.lean#L81-L105) erfüllt anschließend den früheren Vertrag. Der Produktschätzer gilt für gaußrationale Argumente in der gemeinsamen Scheibe. Die universelle Zerlegung bei bloßem Nichtnullsein des Leitkoeffizienten ist eine Existenzaussage auf Klassen. Ihre Äquivalenz zu Markovs Prinzip ist vom Algorithmus mit bezeugter Inverser auf Namen zu unterscheiden.

[check_records.py](check_records.py) verbindet das [erste Hostarchiv](https://github.com/antaris82/CNNA-Research/tree/0ad6f885ab3d391774ca206982826d1b899060e4/evidence/dot/omega-wold-quadratic-review-17dbb7f4) mit dem [CL-397-Hostarchiv](https://github.com/antaris82/CNNA-Research/tree/7e49bf0f142ac3fb058cc295956005fd06a76505/evidence/dot/cl397-fta-review-0e2e717c) und dem Autorenpaket. Für die drei wiederverwendeten Module Quadratic, Boundaries und Deflation stimmen die protokollierten Quell- und OLean-Prüfsummen sowie die Kernelprotokolle beider Hostläufe überein. Für die 22 weiteren Module werden die erfolgreichen Ausgänge für Bau und Kernel geprüft. Die 1.114 importierten Quellen sind an zwei Revisionen gebunden. Die OLean-Werte stammen aus den Hostprotokollen.

Die Prüfung vergleicht 879 Profile und 343 Einzelabfragen, die neun Laufzeitproben und die protokollierten Abhängigkeiten über fünf Beweisziele. Dabei dienen die vorhandenen Abhängigkeiten des späteren Listenbeweises als Positivkontrolle. Die [zusätzlichen Interpreterläufe](https://github.com/antaris82/CNNA-Research/blob/6c7722616ee74e8e0ef168728ac6b24f42722a2c/evidence/claude/cl397-fta-review/REPORT.md) wurden gesondert berichtet. Die Prüfung hier liefert keinen neuen Lean-Lauf und entscheidet weder die Integration noch die Freigabe.

## Reproduktion

Vorausgesetzt sind Python ab 3.11, Git und ein vollständiger lokaler Klon mit den genannten Belegzweigen. Im Stammverzeichnis dieses Belegstands ausführen.

~~~sh
set -eu
d=evidence/chatgpt/x1-cl397-records-6c835c81
python3 -B "$d/register.py"
python3 -B "$d/continuity.py"
python3 -B "$d/check_records.py"
~~~

Der folgende Zusatz führt das [archivierte Skript von Dot](https://github.com/antaris82/CNNA-Research/blob/0e4d7feb5b0f9f5f214aba48c68641a7502ab2a4/evidence/dot/x1-trial-review-388d0e7e/independent_trial.py) mit dem festgeschriebenen Leser und den unveränderten Eingaben in einem temporären Verzeichnis aus.

~~~sh
python3 -B "$d/register.py" --dot-replay
~~~

Die Ausgabe muss bytegleich mit [Dots Protokoll](https://github.com/antaris82/CNNA-Research/blob/0e4d7feb5b0f9f5f214aba48c68641a7502ab2a4/evidence/dot/x1-trial-review-388d0e7e/independent_trial.log) sein. Elf Fehlertests verändern archivierte Eingaben, fünf verwenden einen synthetischen Folgetag. Sechs Grenzfälle kommen gesondert hinzu. Die vollständige Rekonstruktion des Graphen über 981 Zweigspitzen ist eine [eigene Prüfung](https://github.com/antaris82/CNNA-Research/blob/388d0e7ee7e4a7caaeeca91d48de0d9ffe67d135/evidence/chatgpt/x1-trial-20261230-104757/replay.py).
