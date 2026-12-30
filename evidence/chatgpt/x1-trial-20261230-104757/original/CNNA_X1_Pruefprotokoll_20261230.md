# CNNA · X.1 im Probelauf am 30. Dezember 2026

## Was Antaris entscheiden muss

Heute nichts zu entscheiden.

X.1 und Y.1 gelten jetzt getrennt außerhalb von S1.  
Für B.1 verlangt ein Votum eine Quellenangabe.  
Auf `main` kamen vier weitere offene Beweispflichten hinzu.

## Messung und Gegenprobe

**Privates Prüfprotokoll um 10:47 Uhr Berliner Zeit.** Der [archivierte Bericht vom selben Tag](https://github.com/antaris82/CNNA-Research/blob/bbeeba2b3ba08aa85af945356c761bd6c27bf7da/papers/reports/2026-12-30.md) und seine Vergleichsdateien bleiben unverändert. Dieses Protokoll erzeugt keinen weiteren Tagesstand. Alle Zeiten im Text sind UTC, sofern keine Zeitzone angegeben ist.

| 24-Stunden-Fenster | Beginn ausgeschlossen | Ende eingeschlossen |
|---|---|---|
| UTC | 29.12.2026 09:47:57.796639 | 30.12.2026 09:47:57.796639 |
| Berlin (MEZ) | 29.12.2026 10:47:57.796639 | 30.12.2026 10:47:57.796639 |

| Beobachtung | Erster Bericht um 05:38:25 | Probelauf |
|---|---:|---:|
| Zweige ohne Berichtsarchiv | 966 | 981 |
| Tags | 0 | 0 |
| Erreichbare Commits | 3.888 | 3.919 |
| Eindeutige Commits im jeweiligen Fenster | 205 | **152** |
| Davon über `main` erreichbar | 5 | 3 |
| Über die Paperserie erreichbar | 52 | 58 |
| Über die Steuerung erreichbar | 31 | 15 |

Alle 152 Commits (`commits/2026-12-30.tsv`) · 981 Referenzen (`refs/2026-12-30.tsv`) · 18 Änderungen (`changes/2026-12-30.tsv`) · [ursprünglicher Vergleichsstand](https://github.com/antaris82/CNNA-Research/blob/bbeeba2b3ba08aa85af945356c761bd6c27bf7da/papers/reports/refs/2026-12-30.tsv)

## Seit letztem Bericht neu beobachtet

Zwischen den Abrufen lagen 4 h 09 min 32,796639 s. Die beiden 24-Stunden-Fenster überlappen sich um 19 h 50 min 27,203361 s. **121** Commit-IDs kommen in beiden Fenstern vor. **84** ältere Commits sind aus dem Fenster gerückt, bleiben aber erreichbar. **31** sind neu erreichbar. Damit ergeben sich 205 − 84 + 31 = **152** und insgesamt **236** verschiedene IDs über beide Fenster. Keine älteren Nachträge, keine zukünftigen Committer-Zeiten und keine Lücke zwischen den Fenstern.

15 Zweige kamen hinzu. Die drei unten genannten wechselten ihren Stand. Kein Zweig verschwand. Die Endpunkte verraten weder den genauen Push-Zeitpunkt noch Vorgänge, die vollständig zwischen den Abrufen liegen. Auf `main` ist ein Commit neu, auf dem Paperzweig sind es 13 und auf dem Steuerzweig 5. Die Mengen können sich überschneiden. Kein älterer Commit wurde erstmals über `main` erreichbar.

| Bezug | Auf GitHub fixierter Stand |
|---|---|
| `main` | [`a63740334ef141ccc813a6149a1b44d1bad835fb`](https://github.com/antaris82/CNNA-Research/tree/a63740334ef141ccc813a6149a1b44d1bad835fb) |
| `evidence/chatgpt/series-s1-7ccf5859` | [`3aff4e7fa449e3f7ec472530beaca3a37aa12909`](https://github.com/antaris82/CNNA-Research/tree/3aff4e7fa449e3f7ec472530beaca3a37aa12909) |
| `publication/control` | [`ecd4b4a802526d41493015f35b3cd9d2abe31f89`](https://github.com/antaris82/CNNA-Research/tree/ecd4b4a802526d41493015f35b3cd9d2abe31f89) |

## Zwei Beobachtungen für X.1

**1. Votum und Registereintrag haben verschiedene Zeitpunkte.** Der in [X.1 §11](https://github.com/antaris82/CNNA-Research/blob/3aff4e7fa449e3f7ec472530beaca3a37aa12909/papers/X.1/CNNA_X1R2_EN.tex#L380-L381) beschriebene Übergang lässt sich erneut nachvollziehen. Am 29.12. stimmte [Dot um 22:57:22](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8202633269) ab, am 30.12. folgte [Claude um 05:03:59](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8210588835). Der [Eintrag um 06:28:29](https://github.com/antaris82/CNNA-Research/compare/0c1fe65fb3afc9f486e49d81ba0518066d697922...8b8feea6ef0542fe9a27aa6d439d9690ffe8348d) änderte zwischen [0c1fe65f](https://github.com/antaris82/CNNA-Research/blob/0c1fe65fb3afc9f486e49d81ba0518066d697922/papers/SERIES.tsv) und [8b8feea6](https://github.com/antaris82/CNNA-Research/blob/8b8feea6ef0542fe9a27aa6d439d9690ffe8348d/papers/SERIES.tsv) genau 20 Votumsfelder in zehn aktiven Zeilen. Alle 28 TeX- und PDF-Prüfsummen der 14 aktiven Paare blieben identisch. Der Nachtrag dokumentiert bereits abgegebene Voten.

Ein zweiter Fall betrifft **A.2R16**. [Dot um 07:02:20](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8213038951) und [Claude um 07:30:47](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8213673666) prüften Einbau und Satz. Der [Eintrag um 08:38:56](https://github.com/antaris82/CNNA-Research/compare/6e37090cf3bb15df38602b7bb014c483576c91b8...097792eb07b0985eae5f72de8cab01fa537fd8b1) ergänzte in der aktiven Auswahl nur die zwei Votumsfelder. Wieder blieben alle 28 Dateiprüfsummen gleich. Alle 22 nachgetragenen Felder mit ihren Belegen (`Votumsnachtraege.tsv`).

**2. Geänderter Satz und noch offene Einträge.** [A.2R16](https://github.com/antaris82/CNNA-Research/blob/1cf10e3bb2bea9f444b812ca15e0f2b01c0b25ce/papers/A.2/CNNA_A2R16_EN.tex#L226) erklärt, warum die Gleichung J² = −I beide Vorzeichen zulässt. [A.2R17](https://github.com/antaris82/CNNA-Research/blob/2f0593d4550aca87894a99792db4ffc32cc4e228/papers/A.2/CNNA_A2R17_EN.tex#L293-L308) präzisiert die zugelassenen Symmetrien. Eine orthogonale Abbildung, die die Sektorprojektionen bei jeder Breite nach derselben Knotenbijektion umbenennt, kann den globalen Polarfaktor nicht in sein Negatives überführen. Die Wahl des Symbols i bleibt frei. Die Gewichte des Shifts sind gewählt, die primitiven Kantenleitwerte bleiben eins.

Die fünf [Quell- und PDF-Paare](https://github.com/antaris82/CNNA-Research/tree/2f0593d4550aca87894a99792db4ffc32cc4e228/papers) von A.2R17, B.1R10, C.1R10, H.1R11 und Z.1R8 stimmen byteweise mit dem [Prüfstand](https://github.com/antaris82/CNNA-Research/tree/3522bb4096c74e17b59b7586e79c1976931410f0/papers) und der aktuellen Auswahl überein. [Dot um 09:34:08](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216586717) und [Claude um 09:46:53](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216897159) stimmten dazu ab. Bei eigenen Beiträgen ist der Prüfungsumfang eingeschränkt. In [3aff4e7f](https://github.com/antaris82/CNNA-Research/blob/3aff4e7fa449e3f7ec472530beaca3a37aa12909/papers/SERIES.tsv) stehen die zehn Felder zum Abrufzeitpunkt noch auf `PENDING`. Die Zuordnung der Voten (`Voten_und_Register.tsv`) erfasst diese Differenz. Für die neuen Texte ist noch keine abschließende S1-Freigabe belegt.

- **B.1 §5.3.** Beide Voten tragen die [mathematische Konstruktion](https://github.com/antaris82/CNNA-Research/blob/2f0593d4550aca87894a99792db4ffc32cc4e228/papers/B.1/CNNA_B1R10_EN.tex#L301-L336). Dot empfiehlt, ihre bekannte Vorgeschichte zu nennen. Claude verlangt die Quellenangabe als Pflichtänderung. Die konkrete Literaturstelle ist vor einem Einbau gesondert zu prüfen.
- **C.1, H.1 und Z.1.** [C.1](https://github.com/antaris82/CNNA-Research/blob/2f0593d4550aca87894a99792db4ffc32cc4e228/papers/C.1/CNNA_C1R10_EN.tex#L546-L552) unterscheidet den Tabelleneintrag 4/3 vom verschwindenden Eintrag zwischen Geschwistern. [H.1](https://github.com/antaris82/CNNA-Research/blob/2f0593d4550aca87894a99792db4ffc32cc4e228/papers/H.1/CNNA_H1R11_EN.tex#L261) ordnet die Vorzeichenumkehr nach drei Schritten dem gewählten Schaltkreis zu. [Z.1](https://github.com/antaris82/CNNA-Research/blob/2f0593d4550aca87894a99792db4ffc32cc4e228/papers/Z.1/CNNA_Z1R8_EN.tex#L181) nennt 2.902 Lean-Verweise und 2.596 Ziele. A.2 und Z.1 verlinken noch Y.1R4.
- **X.1R2 und Y.1R6.** [Claude um 09:02:14](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215797953) und [Dot um 09:03:09](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215821618) gaben je zwei Ja-Stimmen zur [Vorlage](https://github.com/antaris82/CNNA-Research/tree/9c9c869710d63483c5fd01ec338f561e8ddb026a/papers) ab. Die [Übernahme](https://github.com/antaris82/CNNA-Research/commit/3aff4e7fa449e3f7ec472530beaca3a37aa12909) behielt die vier Manuskriptdateien bei. [Bestätigung um 09:13:54](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8216088615). Die [Fallstudie](https://github.com/antaris82/CNNA-Research/tree/3aff4e7fa449e3f7ec472530beaca3a37aa12909/papers/X.1) bleibt von der [Anleitung](https://github.com/antaris82/CNNA-Research/tree/3aff4e7fa449e3f7ec472530beaca3a37aa12909/papers/Y.1) getrennt. Beide stehen außerhalb von S1. Die historischen Zahlen in X.1 §6 bleiben eingefroren.

## Katalog, Belege und offene Schritte

Die [drei Commits auf main](https://github.com/antaris82/CNNA-Research/compare/5ecf7c0e219732b7552676696307d5928e4ef2df...a63740334ef141ccc813a6149a1b44d1bad835fb) ergänzen ausschließlich Katalogdateien. [CL-374–391](https://github.com/antaris82/CNNA-Research/commit/5d140c838db11989cf1b8b238225c976fe35ec9b), [CL-392/393](https://github.com/antaris82/CNNA-Research/commit/1f91a2127cb34fcc04724cb8ab4554310972d50e) und [CL-394–397](https://github.com/antaris82/CNNA-Research/commit/a63740334ef141ccc813a6149a1b44d1bad835fb) ergeben 24 offene Einträge im Fenster. Nur die letzten vier sind seit dem früheren Abruf hinzugekommen. Die [Steuerung](https://github.com/antaris82/CNNA-Research/blob/ecd4b4a802526d41493015f35b3cd9d2abe31f89/state.json) meldet Generation 1303, Zustand `idle`. Die letzte Veröffentlichung enthält keine Annahmebindung für einen Beweiskandidaten.

| Quelle und Zeit (UTC) | Was der Beleg trägt |
|---|---|
| #109 · 29.12. · [Dot 19:01:27](https://github.com/antaris82/CNNA-Research/issues/109#issuecomment-8196542193) | Der [Prüfbericht](https://github.com/antaris82/CNNA-Research/blob/fb19a4691001d441d9a41e7afcaa863edfdefaa2/evidence/dot/beatcost-d2normal-review-20261229/REVIEW.md) zu CL-375 und CL-391 dokumentiert zwei geprüfte Module. Die Kostenaussage für Z2 verwendet den angegebenen Antrieb und Taktplan. |
| #110 · 30.12. · [Dot 06:01:25](https://github.com/antaris82/CNNA-Research/issues/110#issuecomment-8211751149) | Das [Mehrstrom/GF-Paket](https://github.com/antaris82/CNNA-Research/blob/48ed80badc8384f8b0c5c9ecac3293ec87e29a6d/evidence/dot/cl393-multicurrent-review-e22703fa/REPORT_DOT.md) hat laut Prüfbericht 11 Kernelprüfungen, 173 übereinstimmende Axiomprofile und 54 Gegenproben bestanden. Der [Katalogeintrag zu CL-393](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/knowledge/catalogue_events/chatgpt/df0b2df2f1ed4982871356ab95c0fec2.json) behandelt den Einstromvergleich. Eine produktive Mehrstromintegration ist dadurch nicht belegt. |
| #111 · 30.12. · [Claude 08:58:46](https://github.com/antaris82/CNNA-Research/issues/111#issuecomment-8215712232) | 19 native Zusatzmodule am [Prüfstand](https://github.com/antaris82/CNNA-Research/blob/4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6/evidence/chatgpt/omega-polar-followup-1f91a212/README.md) einzeln bestätigt. [Feste Breite](https://github.com/antaris82/CNNA-Research/blob/4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6/candidates/staging/chatgpt/omega-polar-followup-1f91a212/lean/FixedWidth.lean#L101-L133) schließt die Vierteldrehung auch für die betrachteten Grenzwerte aus. [Recovers.polar](https://github.com/antaris82/CNNA-Research/blob/4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6/candidates/staging/chatgpt/omega-polar-followup-1f91a212/lean/PolarCriterion.lean#L79-L90) benötigt den Energienachweis. [from_approximate](https://github.com/antaris82/CNNA-Research/blob/4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6/candidates/staging/chatgpt/omega-polar-followup-1f91a212/lean/ApproximateSplit.lean#L154-L159) setzt `ApproximateMonic` voraus. Der analytische Beweis in B.1 und ein vollständiger nativer Abschluss sind getrennt zu bewerten. |

| Punkt | Offen seit | Zuständig | Beleg |
|---|---|---|---|
| Konkreter gewichteter Shift und Energieerhaltung, CL-396 | spätestens 30.12.2026 | nicht zugewiesen im Eintrag | [Katalog](https://github.com/antaris82/CNNA-Research/blob/a63740334ef141ccc813a6149a1b44d1bad835fb/knowledge/catalogue_events/chatgpt/a6e7b130c52841bd9c6338bc436a5bb9.json) |
| Endliche rationale Näherungen, CL-397 | spätestens 30.12.2026 | nicht zugewiesen im Eintrag | [Lösungsvorschlag um 09:47:36](https://github.com/antaris82/CNNA-Research/issues/111#issuecomment-8216914542) |

Die genannten Lean- und Hostresultate stammen aus den jeweiligen Belegen. Dieser Lauf prüft die Datenerfassung und Zuordnung. Er hat keinen neuen Lean-Build ausgeführt.

## Wie die Gegenprüfung ablief

1. Zwei vollständige, übereinstimmende Git-Abfragen zwischen 09:47:51.300864 und 09:48:01.321719 erfassten je 982 Zweige einschließlich Archiv. Alle Namen stimmten mit den elf Seiten der GitHub-Zweigliste überein. Der vollständige Abruf aller Zweigspitzen im frischen Git-Repository stimmte ebenfalls überein. `git fsck --full` meldete keinen Fehler. Die 246 im Fenster erstellten oder aktualisierten Kommentare aus #76, #109, #110 und #111 wurden nach Zeit und Bezug gefiltert.
2. Eine unabhängige Auswertung las die Eltern und Committer-Zeiten aus den Git-Objekten, prüfte deren IDs und berechnete die Mengen je Abruf. Die unveränderten Funktionen des [geprüften Lesers](https://github.com/antaris82/CNNA-Research/blob/86df2c55a26c03a63b69128bd692952b0ee03d53/papers/X.1/Daily/observe.py#L58-L75) verglichen alle sechs Felder jeder Zeile mit der aus `git rev-list` ermittelten Erwartung. Alle 152 Zeilen stimmen überein. Die alphabetisch sortierten vollständigen Commit-IDs mit je einem abschließenden LF ergeben SHA-256 `0d4b13c0b91f16c38a8fa9edce0a74dfb8efad16051e32e355d30ead498a09f8`.
3. Der vollständige Leser reproduzierte den ursprünglichen Bericht mit 205 Commits. Für den 30.12. akzeptiert er [ausschließlich dessen Archiv-Commit](https://github.com/antaris82/CNNA-Research/blob/86df2c55a26c03a63b69128bd692952b0ee03d53/papers/X.1/Daily/observe.py#L116-L120). Die neuen Zahlen sind eine Live-Stichprobe desselben Tages und erhalten deshalb keinen zweiten Archivstatus. Nach dem Probelauf waren der Archiv-Commit und alle vier vorhandenen Dateien bytegleich. Der nächste Termin bleibt der 31.12.2026 um 05:00 Uhr in Berlin.
4. **Getrennte Simulation.** Ein flüchtiger lokaler Folge-Commit mit eingefrorenen Zweigen und Testdatum 31.12. um 05:00 Uhr Berlin durchlief das vollständige TSV-Verfahren einschließlich Vergleich mit dem echten Erstbericht. Das ist keine Messung für morgen. Die Simulation wurde verworfen. Elf fehlerhafte Eingaben bei den Einzelprüfungen und fünf beim vollständigen Leser wurden zurückgewiesen. Darunter war eine falsch gesetzte Kennzeichnung `known` bei neu berechneter Dateiprüfsumme. Sechs zusätzliche Grenzfälle prüften die offenen und geschlossenen Zeitgrenzen, künftige Zeiten und alte Nachträge.

Der nächste reguläre Lauf verwendet den dann aktuellen GitHub-Stand. Die Erhebung kann Änderungen zwischen zwei identischen Endpunkten nicht ausschließen.

## Die Tabellen selbst prüfen

Die Dateipfade beziehen sich auf das separate ZIP. Die Tabellen im Prüfpaket sind UTF-8-Dateien mit Tabulatoren als Trenner. `sha256sum -c SHA256SUMS` prüft die sechs Dateien im entpackten Ordner. Pro Commit gibt es eine Zeile. `new` bezeichnet erstmalige Erreichbarkeit gegenüber dem ursprünglichen Referenzstand. `on_main` prüft die Erreichbarkeit am fixierten Hauptzweig. `in_window` verwendet die Committer-Zeit. Die Votumstabellen zählen einzelne Felder je Rolle und Fassung. Ein Kommentar kann mehrere Entscheidungen enthalten.

| Bezug | SHA-256 |
|---|---|
| Archivierte Referenzen vom ersten Bericht | `a9750a5ed3978014a692141ff5dd5e54670111cfca2d50f9c5f28483421ba0cd` |
| Leser am geprüften Commit | `d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624` |
| Referenzen des Probelaufs | `389b95aa27e5c979cab0f1e3cf76c7bb22ee581431591dab1413ed62a53bc7aa` |
| Commits des Probelaufs | `231d53809f8c75ce401ae0ec4938e014f14ed4e09294273fb9208395df6fcf13` |
