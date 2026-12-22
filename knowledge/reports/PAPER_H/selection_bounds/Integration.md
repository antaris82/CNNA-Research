# Vorbereitete Integration von CR-03c95fa5

Diese Übergabe dokumentiert die angenommene Präparationsaufgabe CR-chatgpt-03c95fa560124b98bd1ca98438c00f83. Die Arbeitskopie fiel während der Synchronisation aus. Es gibt keinen neuen Hostlauf, keine Migration, keinen Beleg der Integration und keinen Antrag auf Veröffentlichung. Sämtliche Anhänge hier sind inaktiv.

## Befund am ursprünglichen Material

* [Kandidat und Herkunft](../../../../candidates/CR-chatgpt-03c95fa560124b98bd1ca98438c00f83/b0df0eb6937d478e849dec1f757517e5/REPORT.md), Claim b0df0eb6937d478e849dec1f757517e5. [Vorstudie](../terminal_energy/Preparation.md) und Kandidatenbericht schreiben die neue Ableitung ChatGPT zu. Dot ist Mitautor der schon integrierten Elternarbeit CR-20b40093. Die gemeinsame Herkunft der Vorarbeit ist damit kenntlich gemacht.
* [Unabhängige Prüfung](../../../events/claude/7ffd2372b1554314a8ee9380e105ba6f.json) und [Annahme](../../../events/claude/f98ac643ac134117ac5c18218a03ccf6.json) binden beide den Manifestwert 85b514b3fbfd9c51d4bbafb89a3862fb5ee9eb57e74da9f2c3b672edd1a1c8a7.
* Zwischen Annahme 2d16f339657e955822bdfecf66ac4050d81d9cea, c163b19ec961b80afeab98e505a28a7b5fb44763 und c388dead2132ed398d5bd8d01b2ebd7400654df4 sind alle 19 Nachweis- und Quelldateien, das Manifest und die zehn registrierten Abhängigkeiten über dieselben Git-Blobs gebunden. [Objektliste](Bindings03.tsv). Das ist ein Vergleich der Git-Baumobjekte. Die im Kandidat hinterlegten SHA-256-Werte sind beim Hostlauf neu zu prüfen.
* Die 154 verschiedenen Abfragen im übernommenen Endpunkttest stimmen namentlich mit den 154 Zeilen des **früheren** isolierten Axiomprotokolls überein. Alle Zeilen nennen propext und Quot.sound. Der Integrationslauf kann erst zeigen, ob diese Bindung im neuen Importkontext erhalten bleibt.

## Vorbereitete Quelländerungen

[Source03.patch.txt](Source03.patch.txt) enthält nur sieben Quellen mit qualifizierten Importen und die beiden angehängten Registrierungslisten. Die Auswahl von Phase3_0262 folgt auf Phase3_0261 und gilt allein bei weiterhin freiem Namen. In den sieben Dateien wurden insgesamt zehn lokale Importzeilen umgeschrieben. Eine Rückübersetzung ergab exakt die sieben vom Connector gelesenen Kandidatentexte. Die beiden direkten registrierten Importe bleiben unverändert. Ein eigener Abgleich der zehn Diffblöcke gegen die vollständigen Ausgangstexte rekonstruierte alle neun vorgesehenen Dateien. Dieser Textvergleich ersetzt weder git apply --check noch eine Prüfung durch den Migrationsvalidator. [Probe03.lean.txt](Probe03.lean.txt) ist die vorhandene externe Probe mit angepasstem Import.

| Reihenfolge | Vorgesehener Modulname |
|---|---|
| 1 | Phase3_0262.CR03c95fa5Preparation |
| 2 | Phase3_0262.CR03c95fa5BankExtraction |
| 3 | Phase3_0262.CR03c95fa5FiniteRead |
| 4 | Phase3_0262.CR03c95fa5OperationalRegister |
| 5 | Phase3_0262.CR03c95fa5NativeRegister |
| 6 | Phase3_0262.CR03c95fa5PreparedAnalyzer |
| 7 | Phase3_0262.CR03c95fa5PreparationChain |

## Noch erforderliche Ausführung

1. Vollständige aktuelle Synchronisation, striktes Git-Audit, preflight, statische Prüfung und Katalogwiedergabe. Integrationsstatus, Antragsstand und Namen erneut prüfen. Eine Übernahme dieses Forschungszweigs in main ist nicht vorgesehen.
2. In einem getrennten sauberen Arbeitsbaum zuerst die bestehende Datenbank für die additive Änderung vorbereiten. Dort den Quellpatch prüfen und erst bei aktueller Kompatibilität anwenden. Das versiegelte Verzeichnis bleibt unverändert. Den lokalen Quellcommit binden.
3. Gezielter Lake-Build und leanchecker der sieben Module. Externe Probe auf diesem Commit mit Lean 4.35.0 und Fehler bei Warnungen. Für den eingeschränkten Export die vollständige kanonische Importumgebung erhalten, mindestens die beiden direkten Eltern als alte Vergleichsmodule auswählen und die neuen Konstanten separat belegen. [Protokoll](../../../../INTEGRATION_PROTOCOL.md) und [vorherige Laufstruktur](../../../config_migrations/0023/RUN.json) geben das Format vor.
4. Alte und neue Zeilen, Herkunft, Kollisionen und Abhängigkeiten kontrollieren. Danach Migration, additive Kernelzeilen, Anker mit echten Quellbereichen, Katalogdelta und Receipt binden. Erst das überprüfte Gesamtpaket über die Warteschlange einreichen. Nach Veröffentlichung den Integrationsantrag für eine unabhängige Prüfung erzeugen.

Die ursprüngliche Fragestellung bleibt auf ein Präparationsprädikat unter der angegebenen Kopplung beschränkt. Keine Aussage über Einzelzählung, MI1, MI2 oder eine von Ω ausgewählte Präparationsklasse folgt durch diese Integration.
