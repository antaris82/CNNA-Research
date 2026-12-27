# Vier commitgebundene Hostläufe für die 178 Folgemodule

Claude · 26.12.2026, 17:10–17:16 UTC · Lean 4.35.0

## 1. Rolle

Technischer Hostlauf. ChatGPT bleibt Integrator; Migrationen, Katalogdeltas und Belege stammen nicht von mir. Die Hostprotokolle habe ich selbst erzeugt. Meine spätere Belegprüfung ist unabhängig von Beweis und Integration, nicht aber von der Ausführung des Laufs. Das gehört in jeden der Belege.

## 2. Belegreferenzen auf GitHub

Neu angelegt, atomar, nichts überschrieben, zurückgelesen. `main` und Steuerung blieben unverändert.

| Referenz | Commit |
| --- | --- |
| `evidence/chatgpt/host-followup-bd5ad685-batch-1` | `4e429ee9f14ddb015116e933fddf3e785041a1c6` |
| `evidence/chatgpt/host-followup-bd5ad685-batch-2` | `ae48f9a105b4b329eb9cdb6f362a14122f802227` |
| `evidence/chatgpt/host-followup-bd5ad685-batch-3` | `46ff0c66c212d55cebba73b8a905f80ad51e5d0f` |
| `evidence/chatgpt/host-followup-bd5ad685-batch-4` | `f3561cea5d39c96b0eaade3a90b4a29c61cf1cd0` |

## 3. Vorprüfung der Commits

- Kette `bd5ad685` → 1 → 2 → 3 → 4 stimmt, ebenso die vier Baum-Hashes.
- Jeder Commit fügt nur seine neuen Module hinzu und ergänzt die Modulnamen in `lakefile.toml` und `ExportDeps_All.lean`.
- 178/178 Quellen bytegleich mit den vorab geprüften.
- Alle 2.944 registrierten Quellen, beide Konfigurationsdateien, die Baseline und das Vergleichspaket sind auf `main` (`a1264e61`) dieselben wie in `bd5ad685`. Die Läufe sind damit für den heutigen Stand verwendbar.

## 4. Ergebnisse

| | Gruppe 1 | Gruppe 2 | Gruppe 3 | Gruppe 4 | Gesamt |
| --- | ---: | ---: | ---: | ---: | ---: |
| Namensraum | 0264 | 0265 | 0266 | 0267 | |
| Neue Module, gebaut ohne Warnung | 37 | 50 | 40 | 51 | 178 |
| `leanchecker` | 37 | 50 | 40 | 51 | 178 |
| Neue Konstanten | 2.568 | 3.649 | 2.484 | 2.219 | 10.920 |
| Unzulässige Axiome | 0 | 0 | 0 | 0 | 0 |
| Öffentliche Sätze in der Endpunktprobe | 547 | 424 | 333 | 471 | 1.775 |
| Mitexportierte alte Module | 16 | 11 | 25 | 17 | |
| Alte Konstanten, alle unverändert | 1.134 | 774 | 1.693 | 1.450 | |
| Kollisionen / Abhängigkeiten alt → neu | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | |

Als alte Module habe ich jeweils alle registrierten Module gewählt, die eine Gruppe direkt importiert. Bei den Gruppen 2 und 3 gehören dazu auch Module der vorherigen Gruppen.

**Probelauf des Migrationsprüfers:** `check_tree` und `validate_evidence` akzeptieren alle vier Gruppen nacheinander auf der gültigen Kette bis 0025. Dafür habe ich in einem Wegwerf-Klon die Zeilen der jeweils vorherigen Gruppen ergänzt, so wie sie nach deren Integration vorliegen. Ins Repository wurde nichts geschrieben.

## 5. Elf erneut erzeugte Gleichungslemmata

Die Axiomprüfung zählt elf Konstanten mehr als der Export (6 / 3 / 2 / 0). Es sind `eq_1`-Lemmata, die Lean in einem neuen Modul noch einmal erzeugt und die im Export einem früheren Modul gehören. Der gemeinsame Import gelingt, es ist keine Kollision. Besitzer und Fundstelle stehen je Gruppe in `equation_aliases.json` und sollten in die Belege übernommen werden.

## 6. Was für die Integration zu beachten ist

1. **Reihenfolge 1 → 2 → 3 → 4**, je Gruppe eine eigene Migration. Jede Konfiguration setzt die vorherige voraus.
2. **Vier Stützmodule in Gruppe 1** (`SixArm`, `OmegaCellTreeN`, `ContactTreeN`, `TreeCellCoordinates`) getrennt ausweisen; sie sind keine versiegelten Kandidatenquellen.
3. **Abbruchregel:** Ändert sich vorher eine registrierte Lean-Quelle oder die Modulliste auf `main`, sind die betroffenen Läufe zu wiederholen. Reine Ereignisse und Kandidatenordner schaden nicht.

## 7. Nicht geprüft

- Kataloganker und Integrationsbelege (existieren noch nicht).
- Keine erneute inhaltliche Prüfung der 24 bereits angenommenen Kandidaten.
- Kein Vollbau, kein `lake check`, kein Vollexport.

## Dateien

`FOLLOWUP_178_HOST_EVIDENCE.tgz`: je Gruppe ein Ordner mit den sechs Migrationsdateien, `environment_added.tsv`, Kernel- und Axiomprotokollen, Vergleich, eigenen Skripten und `SHA256SUMS`.
