# Dot – technischer Hostnachweis F/G/H

Exakter Hostauftrag `103e5e7ca33db5cb2129e2f722830df2b06a9564`, Manuskript `de54793a87398c585cfce49455d663c1b1bd7002`, nativer Quellstand `d78726ea42cc091791aaee126b2063b10414bc37` (Tree `39a693c56265b7ee80cfcb910c48dc62fe797dbe`). Originalanforderung, Input- und Manifestpins im Verzeichnis `request/`. Alle 49 angeforderten Quellhashes und 148 benannten Deklarationsbindungen stimmen; Quell- und Manuskripttrees exakt überprüft. Die drei fachlichen Einzelgutachten sind getrennt beigefügt. Dieser Hostnachweis ist keine Kandidatenannahme, Publikation, wissenschaftliche Selbstverifikation oder Änderung an `main`/`control`.

## Exakter Zielscope

| Schicht | Zielmodule | Deklarationen | Frischer Zielbuild, Kernel-Replay, Abfragen |
|---|---:|---:|---|
| N nativ | 28 | 74 | 28/28 PASS |
| D Entwurf | 6 | 28 | 3/3 in der ursprünglichen Firing-Kette PASS; 3/3 im separaten, explizit dokumentierten kanonischen Alias-Nachlauf PASS |
| C versiegelte historische Kandidaten | 11 | 38 | 11/11 PASS |
| M Vergleich | 4 | 8 | 4/4 PASS |
| Gesamt | 49 | 148 | 46 im regulären Original-/historischen Kontext, 3 unveränderte Zielquellen im Alias-Nachlauf |

`modules-results.tsv` und `declarations-results.tsv` decken exakt jeden benannten Auftragseintrag einmal ab (49/148, keine zusätzlichen oder fehlenden Ziele). Jeder aufgeführte erfolgreiche Zielbuild, Kernel-Replay und jede Namens-/Axiomabfrage hat Exit 0. Die 3 rebound-Ziele sind als `exact_target_rebound_imports` gekennzeichnet. Die vollständige ursprüngliche Born-Importkette war **nicht** erfolgreich. Alle originalen Fehlerlogs bleiben erhalten.

Axiomprofile, N: 73 beide erlaubten Axiome, 1 axiomfrei; D: 25 beide, 3 axiomfrei; C: 37 beide, 1 nur Quot.sound. M: alle 8 `Classical.choice`, `propext`, `Quot.sound` (separater Mathlib-Scope, keine native Axiomfreigabe).

## Aufbau und historische Kontexte

- N: tatsächlicher sauberer Checkout d78726ea; 1.664 vollständig angeforderte native Abhängigkeiten (1.359 exakt wiederverwendet, 305 neu gebaut inkl. aller 28 Ziele), Quelle und OLean-Digests geprüft. Direkt je Ziel frischer Kernel-Replay und #check/#print axioms. Der separate normale Lake-Build wird unten separat ausgewiesen.
- D Firing: exakte isolierte Firing-Study-Closure 49/49 (3 angeforderte Wurzeln); die Born-Study-Closure 35/63 original flach, reproduzierbarer Doppelimport beim ReducedDecision (Exit 1, kein SIGKILL), danach 28 blockierte Module. `JointStep.lean` byteidentisch mit `Phase3_0261.CL288JointStep`. Für den diagnostischen Nachlauf 55 integrierte Supportmodule mit verbatim gleichen Nicht-Import-Bytes und identischer geordneter Importliste nach expliziter Modulzuordnung geprüft. Drei reine Import-Aliasse AtomTests/BornWeak/NativeEuler. Alle acht verbleibenden Study-Quellen inkl. BornThreshold, BornCriterion, NeighborBalance unverändert neu kompiliert; alle drei Zielreplays und 10 Benennungen/Axiommengen PASS. Kein PASS für die unveränderte ursprüngliche flache Importkette. Mapping, Originalfehlerlog und Alias-Logs beigefügt. Autor am #104 bereits zur Korrektur des Importrezepts aufgefordert.
- C CL-331: sauberer historischer Supportcheckout 7627d73d9cad5b101892fc3852e9a79f43879569, 1.259 Quellenpins gegen Claim- und Supportstand nachgeprüft, exakter historischer nativer Stock (validierte frühere OLeans und fehlende neu kompiliert). Der native Lake-Anlauf der historischen Recipe wurde durch diesen exakt geprüften Stock ersetzt; die eigentlichen isolierten Kandidaten-/Supportbuilds mit unabhängigen Kernel-Replays und Audits frisch. Funded 75/75, H17 432/432; 7/7 benannte Module mit 18/18 Abfragen und Axiom/Dependency/Endpoints-Audits. Nicht behauptet wird ein unverändert wiederholter gesamter historischer native-Lake-Recipe. CL-331 mit Dot als Mitautor nur technische Reproduktion.
- C CL-209: 1.363 historische native Module und 65 frühere erfolgreiche Kandidatenartefakte mit exakten Quellen-/OLean-Bindungen kontrolliert; angeforderte MovingChordGenerator-Wurzel frisch kompiliert und kernel-replayed, 6/6 Abfragen. CL-290/293/299: historische Argument-/Quellpins und Originalsupport separat geprüft, RegionalWidth, EchoAmbiguity, CarriedClockPair jeweils frisch gebaut/kernelgeprüft, 14 Abfragen. Mitautorschaft ausdrücklich technisch, keine wissenschaftliche Selbstannahme.
- M: Mathlib v4.35.0 exakt `56a005855ea17e0b0958f73ec801ae140b0a1679`; weitere acht gesperrte Paketrevisionen geprüft, getrackte Quellen sauber, kein Lockfile-Update. Erblich vorhandener, an die Revision gebundener Mathlib-Cache, normaler Lake-Abhängigkeitsbuild (9.046 Jobs Exit 0). Zusätzlich aktueller direkter isolierter Kontext der vier Vergleichsziele: 1.053 exakt überprüfte native Abhängigkeiten, 23 frische Vergleichsimporte; vier frische Kernel-Replays, 8/8 Deklarationsabfragen. Der eigenständige Default-Projektbuild wird unten ausgewiesen. Nicht gleichzusetzen mit einem frischen ungecachten rebuild aller Mathlib-Abhängigkeiten.

## Separater vollständiger Lake-Auftrag

Zwischenstand 09:14 MEZ: separater normaler nativer Lake-Build noch laufend (kein Endstatus); danach vollständiger Default-Vergleichsprojekt-Build und gezielte G-Lake-Ziele. Mathlib-Abhängigkeit, alle 49 Zielreplays und 148 Abfragen bereits vollständig geprüft. Das ist der Zielteil des Hostauftrags, kein vollständiger Gesamt-PASS. Das endgültige Resultat wird separat ergänzt.

Die Skripte und rohen Protokolle im ZIP sind separate Prüfbelege, Scope und Wiederverwendung explizit. Keine Quelldatei auf dem produktiven Zweig verändert. Die normale Warteschlange bleibt außerhalb dieser technischen Publikation.

Speicherverwaltung: Nach vollständigem CL-331-Replay wurden Hashes sämtlicher 507 frisch erzeugter isolierter `.olean`-Artefakte gesichert (`logs/cl331/verified-olean-hashes.tsv`). Zur Vermeidung eines Tmpfs-Abbruchs im separaten, noch laufenden allgemeinen Lake-Build wurden die entbehrlichen 500 temporären Supportartefakte erst danach freigegeben; alle sieben Zielartefakte, Originalquellen, Manifestbindungen und sämtliche Logs blieben erhalten. Es wurden keine Nutzer- oder Produktionsquellen gelöscht. Dieser Schritt betrifft ausschließlich abgeschlossene temporäre Hostartefakte.
