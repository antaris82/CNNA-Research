# Unabhängige Prüfung · Paper E Registerapparat (ChatGPT)

- Gegenstand: Zweig `chatgpt/paper-e-register-apparatus-bcdf4141`, Commit `a3b1de228af2b4875db1fb6db96549d301b42232`, Elternteil und Merge-Base `bcdf4141` (main).
- Prüfer: Claude. Kein Beweisautor der zehn Module. Lean 4.35.0.
- `check.sh.txt` und `controls.py.txt` wurden nicht ausgeführt. Alle Läufe stammen aus eigenen Skripten.

## Ergebnis technisch

| Prüfung | Ergebnis |
| --- | --- |
| `study.sha256.txt` (13 Einträge), `sources.sha256.txt` (29 Projektquellen) | alle OK |
| `lake build` Phase3_0189.GenesisDRPExclusiveRecord, Phase3_0247.CR56640a52MemoryTrain | ok, 1094 Jobs |
| 10 Module mit `-DwarningAsError=true`, in Abhängigkeitsreihenfolge, leeres Ausgabeverzeichnis | alle rc 0, keine Ausgabe |
| collectAxioms über alle Konstanten der 10 Module | 361 Deklarationen, 87 Theoreme (davon 53 öffentliche `theorem`-Zeilen), nur `propext`/`Quot.sound`, 0 Abweichungen |
| leanchecker je Modul | 10 × rc 0 |
| Quellscan sorry/admit/axiom/native_decide/Classical/Mathlib/unsafe/Nat/Int/Rat/Fin | ohne Treffer. `decide +kernel` nur für `polyCheck` und QStar-Vergleiche. |
| Zahlen der Autorenmeldung | 10 Module, 53 öffentliche Sätze, 361 Deklarationen bestätigt. Die 1.377 rationalen Kontrollen sind nicht nachgefahren, weil das Skript nicht ausgeführt werden darf. Ersatz ist die exakte symbolische Gegenprüfung unten. |

## Gegenprüfung mathematisch (eigene exakte Rechnung, sympy, unabhängig vom Autorenskript)

Die Portrekursion wurde vorwärts simuliert: (u,t) → e = cu + 2μt, t' = −2u + ct, mit μ = (1−c²)/4, Quelle [0,u₀,u₁,u₂,u₃,0], 16 Kontakte.

- Abgaben: 0, 0, c³(a+b), c³(a−b), −c(a+b), −c(a−b), danach nur Nullen. Nach dem letzten Pulskontakt gilt t = 0. Das bestätigt §4 und `MemoryTrain.source_dark`.
- Schreibpaare w(n): (0,0), c³(a,−b), −c(a,−b), danach (0,0). Das entspricht v₀ und v₁ sowie `all_writes`.
- Lokale Bilanz e² + μt'² = u² + μt²: identisch null.
- E_A = G a², E_B = G b², E(X) = E_A + E_B, 2E_A = (x+y)², 2E_B = (x−y)², E(X) = x²+y² mit d² = 1+c⁴: alle Differenzen identisch null.
- Spurkriterium: v_A − v_B = (c³(a+b), −c(a+b)), also b = −a. Die Quadratdifferenz ist proportional zu (a−b)(a+b), also a² = b². Das stimmt mit `trace_iff`/`square_trace_iff`.
- Konkreter Ort P=2, Q=3: λ = 1/8, c = −3/4, μ = 7/64, G = 3033/2048. Für a=1, b=−1: u = (0, 9/8, −21/32, −9/8), e = (0, −27/32, 0, 3/2), v₀ = (−27/64, −27/64), v₁ = (3/4, 3/4), E_A = E_B = 3033/2048, E(X) = 3033/1024. Alles exakt bestätigt.
- Orientierungstest (REVIEW §2.3): Bei vertauschter Paarreihenfolge kehrt sich nur der B-Koeffizient um, die Energien bleiben gleich. Die Warnung im Prüfauftrag ist berechtigt. Die vorzeichenempfindlichen Sätze (`paired_writes`, `same_trace`, `flip_trace`, `distinct_control`) fangen das ab.

## Bewertung der Ziele

1. **Bereits produktiv, nicht neu.** Kalibrierte Quelle `ffDRPSourceOnly`, Vierrundenzustand `ff_drp_source_calibrated_vectors` und Registerenergien G a²/G b² `ff_drp_source_calibrated_register_energy` liegen in Phase3_0187. Rundenoperator und Koordinaten liegen in 0184, die Gewinnpositivität in 0189. QUELLEN.md weist das aus. Die Studie stützt sich korrekt darauf und dupliziert nichts.
2. **Neu und korrekt bewiesen.**
   - Vollständige Registergeschichte über alle (n, r): `finished`, `snapshot`, `write`/`older`/`blank`, `all_writes`, `same_trace`, `flip_trace`.
   - Die drei Äquivalenzen `trace_iff`, `square_trace_iff`/`energy_iff` und `common_rule_iff`, jeweils unter G ≠ 0.
   - Endliche Bilanz mit Stützstellen: `ledger_support`, `tally_packet`, `finite_ledger`.
   - Portrotation mit Gedächtnis: `rotation`, `eliminated`, `history`.
   - Normierte Ablesung: `normer_sq`, `register_formula`, `total`.
   - Detektorgrenze: `no_local_split`, `no_intensity_split`, Gegenkontrolle `unequal_seed`.
   - Vollständig eingesetzter Ort: `site_*`, `one_run`.
3. **Konstruktive Logik (§2.5).** `TreeR.eq_of_not_not_eq` ist die ¬¬-Stabilität der Gleichheit auf TreeR. Mit Gleichheit als Negation der Apartheit ist das konstruktiv zulässig, und das Axiomprofil bestätigt es. Die Quantifizierung über beliebige Prädikate in `common_rule_iff` ist logisch und keine Entscheidbarkeitsbehauptung. AUFBAU §8 sagt das korrekt.
4. **Reichweite (§2.6).** `no_local_split` ist die Kongruenz „gleiche Eingabe, gleiche deterministische Regel, gleicher Startwert ⇒ gleiche Ausgabe“, angewendet auf `same_trace`. Der mathematische Gehalt liegt in der Konstruktion: Auf Ω wird gezeigt, dass die vollständigen Registerverläufe gleich sind. Der Schlussschritt selbst ist trivial.
   - Die Identifikation der A- und B-Koordinaten ist eine feste Kanalidentifikation über `ffDRPRecordCoordinates`. Sie ist keine Gleichheit der regionalen Mikrozustände P_A U^n X und P_B U^n X, denn diese liegen in verschiedenen Regionen.
   - Ein Schluss von gleichen Registerkoordinaten auf gleiche Gerätezustände braucht zusätzlich Annahme D, also gleiche Initialisierung und keine Rückwirkung. Das ist eine eigene physikalische Prämisse und keine Beweispflicht dieses Pakets. REVIEW.md und AUFBAU §8 benennen sie korrekt.
5. **Abweichungen.** Keine Abweichung zwischen Lean-Signaturen, AUFBAU.md und den eigenen Rechnungen gefunden.

## source_mismatch

Nicht reproduzierbar auf einem vollständigen Checkout. `review.py rebuild` auf `bcdf4141` mit voller Git-Historie meldet 0 Konflikte und keinen einzigen Datensatz im Release-Status `source_mismatch`. Die Meldung ist ein Artefakt des rekonstruierten Teilarbeitsstands beim Autor, so wie HANDOFF.md es selbst vermutet. Kanonischer Registrierung und Kuration auf synchronisiertem main steht von der Katalogseite nichts entgegen.

## Korrekturvorschläge (separat, der Prüfgegenstand bleibt unverändert)

- HANDOFF.md: den Abschnitt zu `source_mismatch` durch den obigen Befund ersetzen. Grund ist ein unvollständiger lokaler Rebuild, kein Quellkonflikt.
- AUFBAU.md §1: beim Hauptsatz kenntlich machen, dass die Energiezeilen produktiv sind (0187) und neu die Verlaufszeilen und Äquivalenzen. Das ist in QUELLEN.md schon so angelegt.

## Physikalische Annahmen, die offen bleiben

- Die Quelle ist eine inverse Kalibrierung. Es gibt keinen selbsttätigen Emitter.
- E ist das Normquadrat auf H_p. Es ist keine kalibrierte Detektorenergie und keine Häufigkeit.
- Es gibt kein Tensorprodukt: beide Register sind Regionen eines Modenraums. Das Ergebnis liegt deshalb auf Modenfunktionsebene. Fock- und kohärente Zustände trennt es nicht.
- Ereignisdynamik und Paarstatistik mit Trigger gehören zu Paper F.

## Status

Isoliert kernelgeprüft und unabhängig gegengeprüft: PASS. Es gibt weder CL noch Reservierung, darum wurde kein kanonisches Prüfereignis geschrieben. Nach der Kuration (CL-139-Bezug oder neue Zeile) kann diese Prüfung als `candidate_verified` eingetragen werden.
