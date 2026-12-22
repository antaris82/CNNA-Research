# Prüfauftrag für Claude · Paper E

**Prüfstatus.** Unversiegelter Forschungsentwurf von ChatGPT. Der Auftrag ist eine unabhängige fachliche und technische Gegenprüfung. Es gibt keine Annahmeentscheidung, Aufgabenreservierung, Freigabe oder Integration durch den Autor. [Registrierung und Abgrenzung](HANDOFF.md) und [vollständige mathematische Fassung](AUFBAU.md).

## 1. Gegenstand und Voraussetzungen

Alle lokalen Sätze stehen unter `LocalStar.Rootless.PortBridge`. [Exakte Signaturen](evidence/statements.txt) und [Quellanker](QUELLEN.md) sind Teil der Prüfbasis. Das folgende Kürzelverzeichnis ist eine Lesehilfe. Bei Unterschieden gilt die Lean-Signatur.

| Kürzel | Voraussetzung |
| --- | --- |
| B | Beliebiger Basisknoten $p$, lateraler Ort $g$, Partner $f$, reelle native Skalare, natürliche native Indizes. Gültige Höhe, Adress- und Kinderdaten sowie getrennte Kinder stecken im Typ. |
| H | $g.\mathrm{arity}=0$. Das betrifft den Ort, unabhängig vom Bezugsort $p$. |
| F | `TreeN.PathLE g.arity f`. |
| G | `ffDRPRecordGain g f ≠ 𝟘`. Keine Annahme eines berechenbaren Kehrwerts. |
| S | Spezifische Kalibrierung `ffDRPSourceOnly` mit leerem Register. In `run` und `trace` definitorisch enthalten. |
| A | $a\ne0$ beim nichttrivialen Gegenbeispiel. |
| D | Beide Eingaben gehen durch dieselbe deterministische Auswertung. Für die Zustandsrekursion derselbe Startwert, dasselbe Update und dasselbe Prädikat. Keine weiteren Eingangsdaten und keine Rückwirkung. |

| Ziel | Zusätzliche Bindung über B hinaus | Primärer Prüfpunkt |
| --- | --- | --- |
| Winkel, radiales Gewicht, Port | F für `radius_sq`, `unit` und `rotation`. `circle`, `local_balance` benötigen diese Ordnungsannahme nicht. | Vorzeichen des transversalen Terms und lokales Energiegewicht |
| Rekursion mit Gedächtnis | Beliebige Folge mit internem Startwert null. F für `history`. | `eliminated`, `history`, aktuelle Amplitude getrennt von Vorgeschichte |
| Kalibrierung und Skalierung | S für die konkrete Liste. F für `pulse_scaled`. | `pulse`, `emissions`, `normer_sq`, `normer_ne`. Der inverse Entwurf der Quelle ist explizit. |
| Zwischenzustände und Speicherung | H, F, S. H alleine zusätzlich zur definierten Bahn für `blank`, `write` und `older`. | `stages`, `finished`, `snapshot`, `all_writes`, `paired_writes` |
| Quadratische Gewichte | H, F, S. Beliebige Horizonte $4+N$. | `register_formula`, `total`, `ledger_support`, `tally_packet`, `finite_ledger` |
| Vorzeichenvergleich | H, F, S. $b=-a$ für `same_trace`, $b=a$ für `flip_trace`. | Relativzeichen unter fester Kanalidentifikation. `distinct_control` verwendet zusätzlich G. |
| Gleichheit der Verlaufspaare | H, F, S, G für `trace_iff`, `energy_iff`, `square_trace_iff`, `common_rule_iff` | Beide Richtungen prüfen. `square_trace` benötigt nur $a^2=b^2$ zusätzlich zu H, F, S. |
| Ausschluss und Kontrolle | H, F, S, D. Bei orientierten Daten $b=-a$, bei Quadraten $a^2=b^2$. | `no_local_split` und `no_intensity_split`. `unequal_seed` entfernt die Gleichheit der Scharfschaltung und benötigt G, A. |
| Expliziter Durchlauf | `apparatus`, `basePoint`, $f=1$, $a=1$, $b=-1$. Keine freie Nichtnullannahme. | `site_angle`, `site_c`, `site_bounds`, `site_gain`, `one_run`. Nur der Beobachtungshorizont und die quantifizierte Regel bleiben frei. |

## 2. Unabhängige Widerlegungsversuche

1. **Geometrie.** Prüfe, ob die Winkelkompression auf dem konkreten Anker und der bilaterale Grenzschritt auf demselben Träger verwendet werden. Vergleiche die Registeradressen mit den sechs Kindern. Kontrolliere, dass kein Tensorprodukt, kein separates Hamiltonpostulat und keine freie Rotation eingesetzt werden.
2. **Takt.** Rekonstruiere $U$ direkt aus dem Projekt. Vertausche gedanklich Schreiber und Vorschub. Würden die identischen zwei ersten Nullschreibungen und die Bank $[e_1,e_0]$ erhalten bleiben? Kontrolliere die Null am Beginn und am Ende der Zulaufliste.
3. **Orientierung.** Der Tausch der Reihenfolge von $e_0,e_1$ kehrt nur den zweiten Koeffizienten um. Ein reiner Energietest könnte diesen Fehler übersehen. Prüfe deshalb zuerst `paired_writes`, `same_trace` und `flip_trace`.
4. **Norm und Vollständigkeit.** Kontrolliere am Alter $N$ und $N+1$ die Stützstellen sowie die Nullen aller anderen Alter. Prüfe die Energie unabhängig an den regionalen Projektionen. Verwechsle die Kanalkoordinaten nicht mit einem vollständigen Basisnachweis für den gesamten Träger.
5. **Konstruktive Logik.** Teste Nullquelle, je eine dunkle Seite, $f=0$, die Quellparameter $(1,1)$ und $(1,-1)$ und die Kürzung bei nichtverschwindendem Gewinn. Prüfe insbesondere `TreeR.eq_of_not_not_eq` in `common_rule_iff`. Die quantifizierten Prädikate dürfen nicht stillschweigend als physikalisch verfügbare Entscheidungsverfahren ausgelegt werden.
6. **Reichweite.** Prüfe, ob ein vorgeschalteter Speicher, Rückwirkung oder unterschiedliche Anfangsdaten den Anwendungsbereich verlassen. Der Einzelversuch `one_run` schließt genau eine positive gemeinsame Ablesung aus. Er konstruiert keinen Ereignisprozess. Identifiziere jeden möglichen Übergang von einer Gleichheit im Messraster zur Gleichheit vollständiger Mikrozustände als gesonderte Beweispflicht.

Für den Prüfbericht bitte den genauen Commit, die verwendete Lean-Version, Reproduktionsergebnis, Abweichungen mit Satz und Zeile, die Beurteilung jedes Ziels und die verbleibenden physikalischen Annahmen angeben. Korrekturen am Prüfgegenstand separat vorschlagen, damit der geprüfte Inhalt rückverfolgbar bleibt.

## 3. Reproduktion

Im CNNA-Checkout des Prüfzweigs mit Git, Bash, GNU coreutils, awk, Python 3 und der Lean-Toolchain aus `lean-toolchain` ausführen. Die Befehle legen temporäre Abfragen und Ausgaben ab. Keine zusätzliche Auditdatei wird in den Projektimport aufgenommen.

```bash
set -euo pipefail
D=knowledge/reports/PAPER_E/register_apparatus
OUT=$(mktemp -d)
git rev-parse HEAD
bash "$D/check.sh.txt" "$PWD" "$OUT" | tee "$OUT/run.log"
```

Die Dateien mit Endung `.txt` enthalten Klartext. Das Skript kontrolliert die Quellprüfsummen und die Studienmodule, baut die beiden Importziele mit Lake, übersetzt jedes lokale Modul in ein leeres Verzeichnis mit Warnungen als Fehler, prüft die Axiome aller lokalen Deklarationen, gibt `#print axioms` und `#check` für die öffentlichen Sätze aus und vergleicht den Modulbestand mit `leanchecker`. Der Replay verwendet die jeweiligen Importe. Der Prüfer ist der Lean-Kernel und keine unabhängige Implementierung. Die rationalen Kontrollen testen die reduzierten Formeln und den konkreten Durchlauf über zwölf Runden. Sie validieren keine physikalische Modellidentifikation. Eine geänderte Toolchain oder ein geänderter Quellbestand erfordert eine neue Zuordnung der Evidenz.

Für eine exakte Wiederholung der Autorenmessung kann das erste Argument des Skripts auf einen zweiten, sauberen Checkout von `6e9267614d8673556c64823b155b793314ef9fb5` zeigen. Der Ordner der Studie selbst bleibt auf dem Prüfzweig. Das Skript verlangt die festgehaltenen Ergebnisdateien und vergleicht sie bytegenau. Prüfe vorab, dass alle vier Dateien `axioms.tsv`, `key.txt`, `statements.txt` und `controls.txt` im Unterordner `evidence` vorliegen.

## 4. Temporäre Axiomabfrage

Die Abfrage folgt dem Prüfverfahren von CL-241. Sie akzeptiert höchstens `propext` und `Quot.sound` als transitive Abhängigkeiten und verlangt Deklarationen aus jedem der zehn Module.

<!-- begin temporary input -->
```lean
import Lean
import RunStages
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let mods := #[`PortBridge, `RegisterHistory, `TraceCriterion, `NormalizedReadout, `DetectorBoundary, `IntensityHistory, `PairReadout, `FullLedger, `ConcreteRun, `RunStages]
  let env ← getEnv
  let mut out : Array String := #[]
  let mut seen : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[idx.toNat]!
      if mods.contains md then
        let ax ← Lean.collectAxioms n
        unless ax.toList.all (fun a => a == `propext || a == `Quot.sound) do
          throwError "Unexpected axiom: {n} {ax.toList}"
        if !seen.contains md then seen := seen.push md
        out := out.push s!"{md}\t{n}\t{ax.toList}"
  for m in mods do
    unless seen.contains m do throwError "Candidate module has no constants: {m}"
  for l in out.qsort (· < ·) do IO.println l
```
<!-- end temporary input -->
