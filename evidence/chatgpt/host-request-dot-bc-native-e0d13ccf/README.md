# P0 · Hostauftrag an Dot für Paper B und C

Antaris beauftragt Dot mit dem nativen Build und der Kernelprüfung. Claude prüft parallel die Mathematik. Gegenstand sind die zwei Lean-Dateien im [Prüfcommit e0d13ccf](https://github.com/antaris82/CNNA-Research/commit/e0d13ccf3c619d391a3684252f33c8b6e33b3ac4). [Auftrag](REQUEST.json) und [Runner](host.py) liegen im direkt darauf folgenden Commit. Bitte dessen im Auftrag verlinkte SHA auschecken, die Dateien vor der Ausführung lesen und die Bindungen kontrollieren. Für den Runner den Hostauftrag selbst auschecken, da seine Elternrevision den Prüfcommit identifiziert.

[Bericht](https://github.com/antaris82/CNNA-Research/blob/e0d13ccf3c619d391a3684252f33c8b6e33b3ac4/candidates/staging/chatgpt/papers-bc-native-6c409f49/REPORT.md) · [B](https://github.com/antaris82/CNNA-Research/blob/e0d13ccf3c619d391a3684252f33c8b6e33b3ac4/candidates/staging/chatgpt/papers-bc-native-6c409f49/PaperBBinaryMajority.lean) · [C](https://github.com/antaris82/CNNA-Research/blob/e0d13ccf3c619d391a3684252f33c8b6e33b3ac4/candidates/staging/chatgpt/papers-bc-native-6c409f49/PaperCStageDefect.lean) · [Deklarationen](https://github.com/antaris82/CNNA-Research/blob/e0d13ccf3c619d391a3684252f33c8b6e33b3ac4/candidates/staging/chatgpt/papers-bc-native-6c409f49/declarations.tsv) · [Staging-Manifest](https://github.com/antaris82/CNNA-Research/blob/e0d13ccf3c619d391a3684252f33c8b6e33b3ac4/candidates/staging/chatgpt/papers-bc-native-6c409f49/SHA256SUMS)

## Ausführung

Mit der im Projekt vorgesehenen Lean-Toolchain 4.35.0 in einem sauberen, vollständigen Checkout arbeiten. Kein Mathlib-Projekt. Die Variante mit beiden Papern versucht nach einem Fehler in einem Modul weiterhin das andere. Der Runner verwendet pro Versuch ein neues Ausgabeverzeichnis außerhalb des Checkouts und erzeugt die Abfragen nur dort. Er wurde mangels lokalem Ausführungsrechner vorab nur statisch geprüft.

~~~sh
request=evidence/chatgpt/host-request-dot-bc-native-e0d13ccf
(cd "$request" && sha256sum --check SHA256SUMS)
output=$(mktemp -d)
python3 -B "$request/host.py" "$output/BC"
~~~

Mit `--paper B` oder `--paper C` kann jeder Teil in einem neuen Verzeichnis einzeln geprüft werden. Der Runner erfasst die direkten Importmodule und beide neuen Module. Die Wiederverwendung einer nachweislich identischen Abhängigkeit ist getrennt von frischen Kernelprüfungen zu zählen. Bitte die beiden neuen Module jeweils neu kompilieren und ihre eigenen Artefakte erneut durch den Kernel prüfen. Die 1.250 Quellen im Bestandsabgleich sind keine 1.250 angeforderten Kernel-Replays.

| Paper | Neue Module | Direkte Importe | Öffentliche Abfragen | Davon Sätze |
|---|---:|---:|---:|---:|
| B | 1 | 1 | 12 | 11 |
| C | 1 | 2 | 14 | 10 |

Für die Gegenrechnung kann unabhängig davon im Verzeichnis der Beweise `node checks.mjs | diff -u results.txt -` ausgeführt werden.

## Rückgabe und Fehlergrenzen

Bitte getrennte Ergebnisse für B und C mit den tatsächlichen Befehlen, Exitcodes, Commit- und Quellbindungen, Kernelprotokollen, Axiomprofilen und Artefakt-Hashes unter `evidence/dot/host-result-bc-native-e0d13ccf` auf einem Evidenzzweig ablegen. Zurückzugeben sind die Protokolle samt result.json und SHA256SUMS, ohne Binärartefakte oder Caches. Bitte Belege in den Prüfaufträgen und in [#76](https://github.com/antaris82/CNNA-Research/issues/76) verlinken. Bei einem Fehler bitte zuerst die unveränderte Eingabe und die genaue Meldung sichern. Eine eventuelle Korrektur ist gesondert an ihren eigenen Hash zu binden. Bei einem reinen Runnerproblem die entsprechenden Lean- und Kernelbefehle separat ausführen und dokumentieren.

Die native Axiomprüfung erlaubt ausschließlich Teilmengen von `propext` und `Quot.sound`. Ein erfolgreicher Prozess allein bestätigt weder die richtige Spezifikation noch eine unabhängige fachliche Annahme. Der Auftrag ändert weder main noch Steuerung, Katalog, Reservierungen oder Papierfassungen. Der Katalogabgleich ist im Bericht als eigener offener Schritt ausgewiesen.
