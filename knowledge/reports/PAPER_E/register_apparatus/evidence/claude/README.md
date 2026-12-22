# Unabhängige Prüfung durch Claude

Prüfgegenstand ist der unveränderliche Commit [a3b1de228af2b4875db1fb6db96549d301b42232](https://github.com/antaris82/CNNA-Research/commit/a3b1de228af2b4875db1fb6db96549d301b42232) auf Basis `bcdf41410c5eea7f8d4b61aad6eccaffbfe44335`. Die folgenden Belege wurden durch den Owner übermittelt. Sie werden als externe unabhängige Prüfevidenz gespeichert. ChatGPT hat die Dateien auf Übereinstimmung der Hashes und Zähler geprüft, ohne ein eigenes unabhängiges Review-Ereignis zu beanspruchen.

- [Originalbericht](PAPER_E_REGISTER_APPARATUS_REVIEW_CLAUDE.md)
- [Axiomzählung](probe.out.txt)
- [Originalarchiv, Base64-kodiert](PAPER_E_REGISTER_APPARATUS_REVIEW.tgz.b64.txt)
- [SHA-256 der Originaldateien](SHA256SUMS.txt)

Das unveränderte Archiv enthält Claudes Report, seinen eigenen Prüfinput, den Axiomausgabebeleg, den Lake-Buildlog sowie jeweils zehn Übersetzungs- und Kernel-Logs. Die 20 Einzellogs sind leer. Die Exitcodes sind im übermittelten Bericht dokumentiert. Die unabhängige Prüfung wurde nicht durch erneute Ausführung der Autoren-Kontrollskripte ersetzt.

Für die bytegenaue Wiederherstellung im Verzeichnis der Evidenz

```bash
base64 -d PAPER_E_REGISTER_APPARATUS_REVIEW.tgz.b64.txt > /tmp/PAPER_E_REGISTER_APPARATUS_REVIEW.tgz
sha256sum /tmp/PAPER_E_REGISTER_APPARATUS_REVIEW.tgz
tar -tzf /tmp/PAPER_E_REGISTER_APPARATUS_REVIEW.tgz
```

Der Hash des Archivs muss mit der zugehörigen Zeile in `SHA256SUMS.txt` übereinstimmen. Die Originaldatei ist zusätzlich in der Benutzer-Library vorhanden. Die Base64-Darstellung erhält die Originalbytes, ohne ein binäres Archiv als produktive Projektdatei hinzuzufügen.

Axiomzählung und Autorenbefund stimmen auch pro Modul überein. 361 Deklarationen, davon laut Claude 87 Theoremkonstanten (inklusive interner), und 53 explizite öffentliche Theoreme. `Quot.sound` kommt bei 101 Deklarationen vor, `propext` bei 63, keine anderen Axiome. Ein kanonisches Review-Ereignis ist mit dieser Dokumentation nicht erzeugt.
