# Teil 3 · Quell-, Empfangs-, Register- und Echozeit im selben nativen Ω-Lauf

## Bindung und Gegenstand

LEAN 4.35.0; nativer Quellstand CNNA-Research `d78726ea42cc091791aaee126b2063b10414bc37`, Git-Tree `39a693c56265b7ee80cfcb910c48dc62fe797dbe`. Keine Produktionsquelle verändert; vier neue isolierte autorenseitige Module. Alle physikalischen Verallgemeinerungen bleiben getrennt.

Die alte CL-333-Konstruktion `SiblingEcho` hatte schon einen tatsächlichen unabhängigen Pilot im *unfunded* CL-313-Lauf, aber nutzte die Sibling-Bahn, die der spätere tatsächliche CL-328/CL-329-Donor-Registerlauf für geschützte Records braucht. CL-327 zeigt außerdem die Unmöglichkeit einer festen skalaren Ein-Kontakt-Verkabelung der zwei späten H17-Zeilen; CL-333 enthält die direkte H17-Mirror-Obstruktion, den separaten Zwei-Echo-Pilotaufbau und bedingte additive Raten-/Driftkorrektur. CL-318 enthält die tatsächlichen Inlet-Zeitablesungen und ein exaktes finites Prädiktionshindernis. `Link13Light/Scale` (historischer Paper-E-Stand) koppelt definierte relative Pilot-/Empfangszahlen, nicht eine autonom gewählte physikalische Zeit oder einen universellen SI-Faktor. Der neue Gegenstand ist eine tatsächlich gemeinsame, *funded* DonorReload-Ω-Präparation mit einem explizit anders gerouteten Pilot.

## Vier Module

1. **ClockCoupling** definiert die anfängliche räumliche Quellablesung `source`, tatsächliche Slotablesung `receive` und die tatsächlich geschützte `register`-Ablesung des kanonischen `DonorReload.run`. Konstantes x, c, b; kein Wechsel der Präparation zwischen Ablesungen. `receive_source` verbindet den Inlet-Rang d mit dem tatsächlichen Slot zum Index succ d; `register_contact` verbindet den gleichen Kontakt mit der realen folgenden Registerablesung zum Index succ(succ d)+age, also mit der tatsächlich erzeugten frischen Emissionsablesung und nicht mit einer frei unterstellten Kopie des Inputs. `same_preparation` enthält beide Gleichungen und die Erhaltung der vollen Energie. `native_age` subtrahiert die native Alterszahl vom Registerzeitindex; `corrected_rank_unique` zeigt die Eindeutigkeit des Quellrangs nach dieser Alterskorrektur. `two_funded_tags` spezialisiert auf den vorhandenen `DonorReload.start`: erste und zweite tatsächliche Slotablesung haben die Vorzeichen +1/−1 und die entsprechenden geschützten Records sind für jedes Alter strikt positiv bzw. negativ. `funded_record_mirror_obstruction` zeigt einen neuen exakten Grund für andere Routung: die bereits als Register genutzte Sibling-Ausgangsbahn lässt sich nicht transparent in eine Echo-Bahn umwandeln, indem man dort die beiden In-/Out-Moden austauscht. Der zugehörige I-Modus bleibt in diesem Lauf dunkel; die Spiegelung setzt den belegten Read auf null und verändert beide tatsächlichen Recordzustände.
2. **AuxGeometry** wählt explizit die *zweite* nachfolgende Geschwisterstelle `auxSite = ffDRPSiblingSideSite (ffDRPSiblingSideSite source.node).node`. `aux_root` identifiziert sie durch denselben Elternknoten und den nativen Eingangsindex succ(succ incoming). Der Quellknoten hat incoming und die vorhandene Register-Siblingstelle succ incoming. `source_orth` und `record_orth` beweisen für sämtliche Kind- und Tiefenindices Paarungsorthogonalität zu beiden vorhandenen Trägern mittels der bereits vorhandenen disjunkten Ω-Kegel, nicht als zusätzliche Annahme.
3. **AuxCovariance** beweist `next_extra`: der wirkliche kanonische nichtlineare Schritt `DonorReload.next` am Zustand x plus einem beliebigen benannten Modus der Aux-Bahn ist der wirkliche Schritt an x plus derselbe Aux-Modus. Der proof bindet den unveränderten Steuerparameter der Kontaktrotation, die Rotationswirkung auf orthogonalem Zusatz, Rundlauf, Writer, Registershift und Donor-Swap. `next_aux_read`, `start_dark`, `run_dark` beweisen, dass die Aux-Bahn im ursprünglichen *funded* Zustand und seiner tatsächlichen Evolution vollständig dunkel bleibt.
4. **AuxEchoRun** erweitert nun ein und denselben Start um eine explizite Einheitsmode auf der Aux-Ausgangsbahn; der feste gemeinsame Schritt ist `advance(d) ∘ DonorReload.next`, wobei `advance` an der vorgegebenen Rangstelle d den angezeigten In-/Out-Spiegel und den bereits vorhandenen Lateraltransport ausführt. Im Vorlauf und Rücklauf hat die volle Zustandsidentität exakt die Form des unveränderten funded Runs plus einer einzigen wandernden Aux-Mode. `outward_source/return_source` bzw. `outward_record/return_record` belegen daher alle ursprünglichen Quellen- und geschützten Register-Modeablesungen auf beiden Teilstrecken. `no_early_echo/return_read/echo_at_roundtrip` ergeben exakt null im Rückkanal vor Beginn des Rückweges, den bedingten exakten Rückkanalwert auf der Rückstrecke (1 bei Alter/Rückrang null, sonst null), und +1 beim nativen Rang (succ d)+(succ d). `pilot_cost` und `experiment_energy` weisen die positive Pilotenergie +1 und die Erhaltung der *gesamten* Energie aus.

## Gemeinsamer Satz `coupled_funded_tags`

Fixiere dieselben p,c,b und eine vorgegebene Spiegelstelle succ d mit 3 ≤ succ d. Setze die eine tatsächliche erweiterte Präparation z = DonorReload.start + eine Aux-Einheitsmode. Setze K auf genau den oben definierten, einheitlichen Schrittverlauf dieser Präparation. Dann gelten gleichzeitig:

- initiale Quell-/Inlet-Modeablesungen (Rang 0,1): +1, −1;
- tatsächliche Empfangs-Slotablesungen bei nativen Zeitindices 1,2: +1, −1;
- tatsächliche geschützte Registerablesungen beim ersten Schreibalter (Mode 1) zu 2,3: strikt positiv bzw. negativ;
- tatsächlicher Rücklauf-Read auf der Aux-Eingangs-Mode 0 bei Zeitindex 2·(succ d): +1;
- Gesamtenergie an diesem Zeitpunkt = ursprüngliche funded Startenergie +1.

Beide Registrierungen fallen bei der gewählten Bedingung in die Vorlaufstrecke des Piloten. Alle native Indizes gehören zu ein und demselben Schritt und einer einzigen vollen Ω-Präparation. Die Phasen-/Energierechnung am tatsächlichen Kontakt wird nicht durch ein abstraktes Register ersetzt. Das ist ein konstruktiver positiver Teilfortschritt gegenüber dem früheren CL-333-Hindernis.

## Grenzen

Der Spiegelrang und die ausgewählte Aux-Einheitsmode werden explizit vorgegeben; die Pilotenergie wird nicht unterschlagen. Weder die autonome Auswahl dieser Route noch der physikalische Wert eines nativen Schrittes in Sekunden wurde hergeleitet. Die 'Quellablesung' ist hier die initiale räumliche Inlet-Mode der tatsächlichen Donor-Präparation, keine schon identifizierte H17-Emissionszeit eines separaten Oszillators. Insbesondere **keine** Gleichsetzung des gefundeten Donor-Laufs mit dem vollständigen historischen H17/H13-Messgerät, keine Bindung der vier CL-321-Phasenakquisitionstags an dessen tatsächliche Uhr und keine universelle Taktgleichheit. Eine allgemeine Verknüpfung des Original-H17/funded-Zustands und der H13-Service-/Settling-Ledgers bleibt offen und darf nicht unter diesem Befund geschlossen werden.

## Reproduktion

`stock.py` stellt lokal aus dem exakt gepinnten nativen Checkout und validierten OLean-Ledgern den isolierten Importstock her. Der tatsächliche Stock umfasste 1.286 Module; 1.280 OLeans wurden gebunden über übereinstimmenden SHA-256 von Quellen und OLean-Artefakten wiederverwendet; die 6 fehlenden `Phase3_0265.{ReloadPrefix,CycleControls,TwoInletPreparation,PreludeFunding}` und `Phase3_0266.{Res17Reference,Res17Remote}` wurden frisch seriell gebaut. Die beiden letztgenannten gehören zum geprüften historischen Echo-Vergleich, nicht zu den direkt notwendigen neuen Rootimports. `stock-ledger.jsonl` bindet alle 1.286 Zeilen. Der ursprüngliche Stockversuch ohne Lean-OLean-Sidecars scheiterte; die exakt zugehörigen Sidecars wurden danach mit ihren OLeans verlinkt und der Stockbuild erfolgreich wiederholt. Für die neue Arbeit wurden keine Produktionsdateien oder FGH-Artefakte verändert.

Führe mit Lean 4.35.0 im temporären isolierten Ordner aus (Stock im Unterordner `stock`):

```sh
export LEAN_PATH=.:stock LEAN_NUM_THREADS=1
for m in ClockCoupling AuxGeometry AuxCovariance AuxEchoRun; do
    lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
    lean -j1 -DwarningAsError=true "$m.lean" || exit 1
done
lean -j1 -DwarningAsError=true PublicAudit.lean
lean -j1 -DwarningAsError=true AllAxiomAudit.lean
```

Nur die vier genannten Quellmodule und die reinen Prüfscripte sind die Abgabe. Die verworfene kombinierte Entwurfsdatei AuxEcho.lean ist nicht Bestandteil des Kandidaten; die erste lange kombinierte Elaborationsabfrage wurde manuell beendet (Exit 130), nach modularer Aufteilung und expliziten Typ-/Notation-Konvertierungen sind die vier tatsächlich abgegebenen Module einzeln geprüft. Keine Selbstannahme oder kanonische Publikation.

## Kanonischer Bindungsabgleich des Root-Prüfers

Alle 1286 Quellen und zugehörigen OLean-Artefakte wurden zusätzlich erneut gegen die SHA256-Zeilen und den aktuellen kanonischen main `5ecf7c0e219732b7552676696307d5928e4ef2df` (Tree `110e1418db1ef9256e534df789184dde375f6cdd`) rückgeprüft, kein betroffener Produktionsquellpfad weicht vom lokalen d78726ea ab. Erhalt der bisherigen Laufprotokolle, keine Änderung der produktiven Quellen. Vier frische Build- und vier frische Kernel-Replays Exit0. `PublicAudit` erfasst 51/51 explizite öffentliche Definitionen und Theoreme mit ausschließlich propext, Quot.sound oder weniger: 48 beide, 1 Quot.sound, 1 propext, 1 axiomfrei. `AllAxiomAudit` ist ein getrenntes Werkzeugaudit, kein Bestandteil des produktiven Lean-Moduls. SHA256-Pin-Ledger und Build-/Kernel-/Axiomlogs im Paket.

Getrennte vollständige Konstantenaudit-Abfrage `AllAxiomAudit` zusätzlich beendet Exit0: 399 Konstanten aus den vier Zielmodulen einschließlich privat/generiert (328 ohne Axiome, 67 propext+Quot.sound, 3 nur propext, 1 nur Quot.sound), keine unerlaubten Abhängigkeiten. Die exakt 51 öffentlichen Definitionen/Theoreme sind darin enthalten, werden nicht doppelt gezählt. Der native Code nutzt keine neuen Axiome, kein Mathlib oder Classical.choice; das Werkzeug-Audit selbst ist ausdrücklich separate Lean-Inspektion.
