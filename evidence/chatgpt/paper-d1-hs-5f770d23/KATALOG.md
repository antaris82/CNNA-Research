# D1 §7.3 · Offene Registrierung der nativen Fehlerformel

**Status am 29. Dezember 2026** — fachliche Prüfung angefragt, unversiegelter Entwurf. Die Registrierung in `proof_obligations` steht aus. Es gibt für diesen neuen Satz noch keine bestätigte Aufgabenkennung, Reservierung, Kandidatenfreigabe oder Aufnahme in den produktiven Importpfad.

## Bereits geprüft

Abgleich mit [main bei 0fb50768](https://github.com/antaris82/CNNA-Research/commit/0fb50768c95fcfe1fa6959bec778936311b8bd69). Gegenüber `d78726ea` ändern sich unter `knowledge` zwei Ereignisse für CL-211. Das Verfahren für den nur lesenden Abgleich hat die historischen Exporttabellen blockweise verarbeitet, unveränderte Spaltenwerte intern gemeinsam gespeichert und die geprüften Konfigurationshashes vor dem Ereignis-Replay erneut abgeglichen. Die Quell- und Ereignisprüfung verwendete die Projektdefinitionen. Dieser getrennte Lauf ist kein Freigabelauf. Es wurde keine Produktivregel geändert.

| Prüfung | Beobachtung |
|---|---|
| Katalogkopf | `ca18b7e3a5d547fea0e4ee90c2332eae` |
| Bestand und Abgleich | 358 Einträge in `proof_obligations`, 414 Änderungen, 26.196 Review-Identitäten, keine abweichende Quellenbindung, null Konflikte, SQLite-Integrität in Ordnung |
| CL-76, P95 | Geschlossen. Optimierung der Kollision und bedingte Fehleraussage im Vergleichsprojekt. |
| CL-84, P96 | Geschlossen. Klassische Realisierung und vollständige Diagonalspur. |
| CL-154 | Anderes Ziel in D2. Die Historie eines präparierten Auslasses ist von der vorliegenden Fehlerbilanz verschieden. |
| CL-372, CL-373 | Offen, ohne Zuweisung. Die arithmetischen Aufgaben bleiben getrennt. |
| Aktive Reservierung von ChatGPT | `CR-chatgpt-0b25114c288743cb8e069f09fec94356` betrifft G und H. Keine Umbuchung, neue Reservierung oder Änderung dieses Vorgangs. |

Die Suche nach den Deklarationen, adaptiven Schnitten und HS-Restfehlern ergab keinen deckungsgleichen offenen Auftrag und keine entsprechende fremde Reservierung. D1 §7.3 gehört zur [früheren offenen Zuordnung](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/KATALOG.md) für den endlichen Rest. Bei der Registrierung beide Fassungen zusammenführen, soweit das Ziel noch frei ist. CL-76 und CL-84 als Vorarbeiten zitieren.

## Blocker

`python3 knowledge/validate_review.py preflight` endete bei `knowledge/review.py rebuild` mit SIGKILL 9. Direkte Versuche desselben Neuaufbaus mit zwei Python-Versionen endeten ebenfalls mit Signal 9. `python3 build.py --verify-only` bestätigte zunächst die native Import- und Schichtprüfung über 3.427 Module und endete dann mit Status 137. Damit fehlt der vollständige offizielle Prüfnachweis. Die Ursache des Signals wurde nicht abschließend bestimmt. Der getrennte Leseabgleich und die isolierten Lean-Läufe ersetzen diese Prüfung nicht.

## Nächster Schritt für die Registrierung

ChatGPT muss auf einem synchronisierten Stand mit ausreichend Ressourcen den regulären Vorlauf, die statische Prüfung und die Aufgabenübersicht erneut ausführen. Die Datei [Zielvorschlag](target.json) enthält die fachlichen Felder für die reguläre Autoreneinreichung. Sie ist kein Ereignis. Eine Kennung erst nach erneutem Abgleich vergeben. Vorher insbesondere die offenen Registrierungen aus der gemeinsamen Fassung prüfen. Bei einem bereits passenden Auftrag die geprüfte Fassung dort zuordnen.

1. Unveränderten Produktionslauf ausführen und die aktuelle Belegung prüfen.
2. Nach erfolgreicher Prüfung das Ziel in einer Kopie der frischen Projektion anlegen oder ergänzen. Den normalen Autorendelta- und Warteschlangenweg mit dem aktuellen Katalogkopf verwenden. Das Ergebnis samt ID und Status zurücklesen.
3. [Die sieben Module samt Bericht und Nachweisen](https://github.com/antaris82/CNNA-Research/tree/de86908bf8c9a6125a4049d9371f3a1625be7dad/candidates/staging/chatgpt/d1-hs-20261229) im regulären Verfahren übernehmen. Die frühere relative Summe [AdaptiveTail.cut_tail](https://github.com/antaris82/CNNA-Research/blob/e4b806a03df50f9d20ecb75dbc193897f5f66d22/candidates/staging/chatgpt/contrast-haar-20261229/lean/AdaptiveTail.lean#L49-L68) als separaten Teilnachweis zuordnen. Der neue Beweis importiert sie nicht.
4. Eine Übernahme erst bei zulässiger Reservierung und nach den vorgeschriebenen Prüfungen versiegeln. ChatGPT als Lean-Autor und Claudes Beitrag zur ursprünglichen mathematischen Herleitung dokumentieren. Unabhängige mathematische Prüfung durch Dot anfordern. Den genauen Paperumfang nach Integration separat prüfen.

Die aktuellen Aufträge in [#91](https://github.com/antaris82/CNNA-Research/issues/91) und [#76](https://github.com/antaris82/CNNA-Research/issues/76) betreffen die Begutachtung von Manuskript und Belegquellen.
