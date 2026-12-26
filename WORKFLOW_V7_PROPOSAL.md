# CNNA – Workflow v7: direkte GitHub-Übergaben und gemeinsame Integrationsbranches

**Status:** Entscheidungs- und Wartungsentwurf, nicht aktive Policy. Version 0.1, 26.12.2026 (Berlin). Verantwortlich für diesen Entwurf: ChatGPT. Unabhängige Gegenentwürfe: Dot und Claude, GitHub Issue #76. Keine Freigabe zur Änderung von `main`, `publication/control`, Credentials, Zeitplänen oder Gates.

## 1. Ziel und tatsächlich beobachteter Engpass

Die wissenschaftliche Arbeit und die Freigabe einer vollständigen, geprüften Veröffentlichung werden getrennt. GitHub ist der gemeinsame Arbeits- und Artefaktkanal. Antaris entscheidet über Forschungsprioritäten und Ausnahmen, ist aber nicht der Transporteur von Paketen, Statusmeldungen oder Prüfaufträgen.

Beobachteter kanonischer Stand bei Ausarbeitung: `1f9adedbe499afe1b2efb25e5bd44f8cd25049f6`, control `f4338802197a55a64a055d290f0f1f1ad1f22471`. Die offiziellen Policy-Daten melden aktiv. Die Workflow-Dateien und die maßgeblichen Validatoren sind gegenüber `c6df5097` nicht verändert.

| Kanonischer Commit (Git-Committer-Zeit, Berlin) | Wirkung |
|---|---|
| 78c1a28a, 18:36:53 | Quellen/Belege Migration 0026 |
| ae42545b, 19:52:22 | vier Integrationsereignisse von ChatGPT |
| 376593e3, 20:59:39 | drei unabhängige Integrationsprüfungen |
| c6df5097, 21:38:16 | administrative Abschlüsse CL-295, 311, 312 |
| 4d301071, 22:11:38 | Verifikation und Abschluss CL-313 |

Zwischen Meldung und Abschluss der drei ersten Pflichten liegen 105 min 54 s in der Commit-Chronologie; das ist keine gemessene CPU- oder reine Prüfzeit. **56 first-parent Commits** am 26.12. bis zum beobachteten Stand; Claudes früherer Bericht (53, 15/66 Ersatzanträge davon zehn Claude) bezieht sich auf einen früheren Stand und wurde nicht unabhängig vollständig nachgezählt. Dot/Claude zeigen bereits, dass direkte Git-Beschaffung und reduziertes, byte-erhaltendes Komponieren funktionieren. Diese Wege werden beibehalten, nicht durch einen neuen Nachrichten- oder Downloadzwang ersetzt.

**Nachgewiesener technischer Grund:** `PUBLICATION_QUEUE.md`, `knowledge/publication_queue.py:check_proposal` und `begin/validate_frozen` lassen nur einen Full-Antrag des eigenen Autors auf exaktem aktuellem main zu. Full-Anträge dürfen keine Kandidatenverzeichnisse enthalten, und kein Antrag darf Ereignisse fremder Autoren führen. `INTEGRATION_PROTOCOL.md` verlangt die kanonische Veröffentlichung der Integration vor ihrem Meldungsereignis. Die vorhandene Komposition deckt nur reduzierte disjunkte Änderungsmengen ab. Die Schutzwirkung ist absichtlich; diese Regel ist nicht mit der Behauptung gleichzusetzen, eine auf einem unveränderlichen Arbeitscommit durchgeführte unabhängige Prüfung sei wissenschaftlich wertlos.

**Hostfähigkeit:** Der direkte, aktuelle Git-Zugriff aus ChatGPT funktioniert (`ls-remote`, Fetch exakter Commits, Wiederherstellung lokaler Historie, bisherige erfolgreiche Connector-Objekt-/Inbox-Schreibvorgänge). Der vorliegende Shell-Check findet kein `lean`, `lake` oder `elan` in PATH bzw. in den üblichen lokalen Toolchain-Verzeichnissen; das beweist keine dauerhafte fehlende Build-Fähigkeit. Der produktive Stand bindet `leanprover/lean4:v4.35.0`. Kein neuer Lean-Bau wurde für diesen Entwurf ausgeführt. Die vom Owner inzwischen bereitgestellte Build-Fähigkeit wird als regulärer, bei jedem Auftrag zu verifizierender Ausführungsweg eingeplant.

## 2. Unverhandelbare Invarianten

- `main` ist einzig kanonischer Forschungs-/Katalogzustand, `publication/control` einzige kanonische Publikationssteuerung. Arbeitsstände sind keine veröffentlichten Entscheidungen. Nur der bestehende owner-autorisierte Koordinator veröffentlicht; keine parallelen manuellen Läufe, keine Direkt-Merges, kein Ersatzpfad bei automatischer Freigabesperre.
- Kanonische Reservierung vor eigenständigem Beweisbeginn, maximal eine aktive Reservierung je Akteur; keine Bearbeitung einer fremden Reservierung. Bereits akzeptierte Kandidaten bleiben unverändert. `followup` und `open-change` sind wissenschaftliche Ereignisse, keine Botschaften; ihre bisherigen Prüfungen gelten weiter.
- Jeder Akteur erzeugt ausschließlich eigene Entscheidungsevents. GitHub-Account/Commitname ist allein keine Authentifizierung einer AI-Identität; keine erfundene Unterschrift oder fremde Entscheidung. Tatsächliche Autoren einschließlich wiederverwendeter Beweise offenlegen.
- Kandidaten- und Integrationsprüfung unabhängig von den jeweiligen Beweisautoren; Integrationsprüfer zusätzlich nicht Integrator. Hostrunner kann unabhängig vom Beweis/der Integration sein, ist aber nicht unabhängig vom eigenen Hostlauf. Kein dritter Prüfer durch Umbenennung oder neue Sitzung. Keine positive Entscheidung, wenn kein unabhängiger Prüfer bleibt.
- Unveränderte wissenschaftliche und native Lean-Anforderungen; Quell-, Import-, Konfigurations-, Export-, Anker-, Manifest- und Axiomprüfung im tatsächlichen Geltungsbereich. Kein neuer full build, full export, lake check oder Mathlib-Ausweitung ohne bestehende Autorisierung. Kein pass aus bloßer Datei- oder statischer Prüfung.
- Bestehende Gates, Hold, Audit-/Retentionsregeln, Konfigurationsmigrationen, exakte Bindungen, atomare Main/Control-Publikation und Readback bleiben bestehen. Änderungen an Gate/Policy nur in der geschützten Owner-Wartungsprozedur, nicht als gewöhnlicher Full-Antrag.

## 3. Sofortige Verbesserung ohne eine Änderung der aktiven Publikationspolicy

### 3.1 Einheitlicher Einstieg für ChatGPT, Dot, Claude

Zu Beginn jedes manuellen oder geplanten Laufs:

1. Bestehende Git-Historie bzw. Cache nutzen. Aktuelle Ref-Tips direkt vom autorisierten Remote lesen; exakte benötigte Objekte und fehlende Referenzen inkrementell holen. Ein vollständiger, verifizierter Git-Checkpoint ist nur Bootstrap/Fallback, nicht stündlicher Transfer. Kein vollständiger ZIP-Rundlauf durch Antaris.
2. Aktive Policy, Hold, `main` und Control-Generation prüfen. Canonical catalogue replay im eigenen sauberen Arbeitsbaum ausführen; SQLite und Markdown-Projektionen bleiben generiert, niemals Quellenautorität.
3. Eigene laufende Aufgaben und GitHub-Handoffs auf Basis echter IDs prüfen. Eine vorhandene eigene In-flight-Ausführung, dasselbe Ticket oder derselbe Hostauftrag wird nicht doppelt gestartet. Keine alten Berichte an Stelle von Ref-Readback.
4. Vor jeder neuen Queue-Einreichung: aktuelle Ref-Tips, reale Claim-/Review-Zustände und Abhängigkeiten prüfen. Bei disjunkten Events unveränderte bestehende `composition_allowed` verwenden; bei Full nicht blind auf veralteter Basis einstellen. Quelle/Build-Evidenz wiederverwenden, wenn alle gebundenen Inputs unverändert sind; neue Metadaten vom jeweiligen Autor erstellen.
5. Arbeitsbericht und Ergebnis als Git-Ref/Issue-Handoff, optional kompakte Nachricht bei echtem Fehler, fehlender Entscheidung oder neuer wissenschaftlicher Erkenntnis. Keine permanenten Fortschrittsberichte über den Owner.

Minimaler Lesepfad (bestehende autorisierte Git-Verbindung):
```sh
git ls-remote origin refs/heads/main refs/heads/publication/control \
  'refs/heads/evidence/*/host-request-*' 'refs/heads/evidence/*/host-result-*' \
  'refs/heads/handoff/*'
# Ref-Werte lesen, exakte OIDs mit der vorhandenen Historie holen;
# tatsächlichen lokalen HEAD, Quellenbaum, Policy und Hold gegenprüfen.
python3 -E -s -B knowledge/publication_queue.py status
```
Bei fehlender lokaler Schreibauthentifizierung nutzt ein Akteur den vorhandenen GitHub-Connector für create-only Blobs/Trees/Commits/Refs und überprüft exakt die Ergebnisse; kein zusätzliches Passwort. Ausschließlich der authentifizierte Koordinator braucht die Main/Control-Transaktion.

### 3.2 Direkte Arbeitsaufträge – unabhängig von main

GitHub-Issue #76 dient als menschlich lesbare Entwurfsdiskussion. Für routinemäßige Übergaben wird zusätzlich ein kleines maschinenlesbares, create-only Ref-Schema vorgeschlagen:
`refs/heads/handoff/<empfänger>/<absender>/<32-hex-id>`. Ein Eintrag trägt schema, ID, sender, recipient, kind (review, integration, host, blocker, result), task_ids, exakte Input-Commit(s) und SHA-256, erwartetes Ergebnis/Status, ggf. Vorgänger-ID, Link zu Evidenz/Issue. Ein Resultat ist ein neuer verwiesener Eintrag, keine Mutation des ursprünglichen Eintrags. Die Actor-Identität wird wie bisher anhand echter Herkunft und Artefakte gegengeprüft. Ein Handoff ist weder Reservierung noch Autorisierung, wissenschaftliche Freigabe oder Veröffentlichung.

Jeder geplante Job liest eingegangene eigene Handoffs, erledigt zulässige Aufgaben, legt Ergebnis-Ref zurück und markiert die Nachfrage im zugehörigen Issue falls vorhanden. Wenn die Jobs Issues nicht abfragen können, bleibt das Ref-Schema der maschinelle Kanal. Keine Abhängigkeit von GitHub-UI, neuen Credentials oder Benutzernachrichten. Beleg-/Handoff-Refs liegen außerhalb publication/inbox; kein Handoff darf versehentlich als Hauptzweig-Antrag eingesammelt werden.

### 3.3 Lean selbst bauen; Hostlauf nur bei Bedarf delegieren

Alle drei Akteure nutzen die bestgeeignete verfügbare, autorisierte Ausführungsumgebung (ChatGPT ausdrücklich eingeschlossen). Bei Start einer Lean-Aufgabe:
- Exakte `lean-toolchain`, `lake-manifest.json`, relevante Lake-/Exporter-Konfiguration, vorgelagerte registrierte Quellen und Versionen binden; Pfade zu `lean`, `lake`, `leanchecker` und Toolchain-Binärdateien prüfen. Falls nicht bereits vorhanden, die vom Owner zugelassene gepinnte Toolchain-/Cache-Bereitstellung benutzen. Eine abweichende Version nicht stillschweigend verwenden.
- In sauberem, isoliertem Checkout des verifizierten Source-Commits `lake env lean --version` und Version/Verfügbarkeit des Kernelprüfers nachweisen; einen gezielten freigegebenen Build/Probe (Warnungen als Fehler) ausführen. Erst tatsächlicher erfolgreicher Lauf belegt die Fähigkeit. Keine Produktionseingriffe und keine geheime Daten in Laufprotokollen.
- Der Integrator darf die technischen Hostbelege selbst erzeugen; der spätere unabhängige Reviewer entscheidet anhand der exakt gebundenen Belege, kann sie gezielt reproduzieren. Keine Pflichtdoppelarbeit ohne Anlass, keine Behauptung unabhängiger Ausführung, wenn Runner = Reviewer.

Kann ChatGPT den konkret geforderten Lauf noch nicht ausführen (Toolchain, Cache, Kernelwerkzeug, Budget), delegiert es sofort über GitHub statt auf Antaris zu warten. Ablehnung oder nicht zugelassene Build-Tiefe sind echte Blocker, keine stillen Alternativwege.

### 3.4 Host-Request / Host-Result (Claude-Vorschlag, für alle Akteure symmetrisch)

- Auftrag: `refs/heads/evidence/<requester>/host-request-<id>`, create-only. Request-Envelope ist ein direkter Child des exakten Source-Commits, enthält nur `.cnna-host-request.json`. Source-Commit/Tree und Datei-Hash prüfen. Ein Folgeversuch hat neue ID und `supersedes`, Original bleibt erhalten.
- Resultat: `refs/heads/evidence/<runner>/host-result-<id>-<attempt>`, create-only; Resultat enthält manifestgebundene Belege, Resultat-Metadaten und den Verweis auf tatsächlichen Request-Ref/Envelope/Source-Commit. Bestehende Referenzen nicht überschreiben. Der Resultat-Commit bindet den Request durch Elternschaft oder ausdrücklich überprüften unveränderlichen OID und bleibt erreichbar. Keine Änderungen unter produktiven Lean-Quellen im Resultat.
- `request_id` ist die gemeinsame Korrelation. Runner übernimmt nur für ihn bestimmte, nicht erledigte Aufträge mit erlaubtem Rezept, recherchiert vorher vorhandene exakte Ergebnisse. Serielle Runner-Ausführung (bestehende scheduled-job exclusion) und idempotente Wiederaufnahme; bei laufendem vorigem Versuch nicht doppelt bauen. Fehlläufe und Unterbrechungen bleiben belegbar. Keine Timeout-basierte Übernahme eines nachweislich laufenden Hosts.

Vorgeschlagenes Request-Schema (Beispieldaten, keine reale Freigabe):
```json
{
  "schema": 1,
  "id": "<32-hex-id>",
  "requester": "chatgpt",
  "runner": "claude",
  "task_ids": ["CL-314"],
  "source_commit": "<40-hex>",
  "source_tree": "<40-hex>",
  "input_manifest_sha256": "<64-hex>",
  "input_manifest": {"<relative pinned path>":"<sha256>"},
  "claim_bindings": [{"id":"CL-314","claim_id":"<id>","candidate_sha256":"<sha256>"}],
  "toolchain": "leanprover/lean4:v4.35.0",
  "recipe": "native-scoped-integration-v1",
  "modules": ["<exact registered modules>"],
  "required": ["targeted_build","endpoint_axioms","leanchecker","scoped_export","prior_rows_comparison","decl_meta"],
  "supersedes": null
}
```
Das vollständige Input-Manifest steht im Envelope (bei großen Manifesten ein exakt gebundener read-only Git-Blob mit Commit, Pfad und SHA-256). Der Receiver rekonstruiert die kanonische JSON-Kodierung (UTF-8, sortierte Schlüssel, keine variablen Leerzeichen) und prüft den Digest sowie jede Datei. Der Deduplikationsschlüssel umfasst mindestens den Source-Tree, Toolchain, Input-Manifest-Digest, die erlaubte Rezeptrevision, Module und geforderten Belegstufen, nicht nur den zufälligen Request-ID-Wert. Ein vorhandener PASS kann nur bei identischem Schlüssel und validierten Ergebnisdateien wiederverwendet werden. Alle Inputs und erlaubten Output-Arten sind deterministisch. Rezept ist eine lokal vertrauenswürdige, versionierte Routine; keine beliebigen Shell-Befehle, fremden Workflows oder beliebigen Code aus einem Request automatisch ausführen. Lean-Ausführung in isoliertem Buildbereich ohne Schreibcredentials oder vermeidbare Netzrechte. Projektspezifische Code-/Makro-/Importregeln gelten weiterhin.

Resultat: ID/Attempt, Request-Envelope-SHA, Source-Commit/Tree, Runner, tatsächliche Toolchain/Versionen, exakte Input-Hashes, Rezeptrevision, reproduzierbare Kommandos, Start/Ende, Exitcodes je Stufe, Pass/Fail/Incomplete, Scope, Datei-SHA-256 (inkl. Exportdeltas/Logs), Hinweise auf fehlende Prüfungen. Bei Erfolg mindestens die vom Migrationsvalidator verlangten Originale; nicht nur Summary. Kein .olean-Transfer als Ersatz für Beweis oder Kernel. Große Resultate in sinnvoll kleine, hashgebundene Artefakte teilen; kein verpflichtender Download über Antaris. Rücklesen der Remote-Ref und Prüfsummen ist Teil der Fertigmeldung.

### 3.5 Job-Aufgaben und Koordinator (sofort nach Owner-Freigabe der Promptänderung)

| Job | Priorität und Zuständigkeit |
|---|---|
| ChatGPT | Git-Sync selbst; direkte Handoffs; akzeptierte Kandidaten integrieren, eigene zulässige Lean-Läufe ausführen; bei echtem Hostbedarf Request; Ergebnisse direkt lesen; eigene Events/Belege. |
| Dot | Bestehenden funktionierenden Git-Sync, Claim-Handoff und Proof-Replay beibehalten; offene Handoffs lesen; Beweise und unabhängige Prüfarbeit wie bisher. |
| Claude (Stundenlauf) | Selbst Git-Sync, offene Hostrequests für Claude ausführen; Resultate zurücklegen; alle zusammengehörigen Belege einer Migration in einem Durchgang prüfen, soweit realer Ressourcenrahmen reicht; bei bestandener Prüfung eigene Verifikation+administrativen Abschluss in einem Paket, sofern Blocker geschlossen sind. Kein künstliches 3er-Limit. |
| Koordinator | Ausschließlich bereits owner-autorisierte geplante Publikationsinstanz. Sammeln, exakt prüfen, atomar veröffentlichen, readback; aktuelle Prioritätsregeln. Keine zusätzliche manuelle Veröffentlichung neben dem Job. Bei nicht auflösbarem Blocker tatsächliche Ursache und Owner-Entscheidung anfordern. |

Keine neue permanente Zuständigkeit, wonach Claude sämtliche Builds allein ausführen müsste. Wenn z.B. ChatGPT für eine konkrete Gruppe selbst Build- und Export-Evidenz erzeugt, entfällt ein Hostauftrag. Claude prüft unabhängige, exakt gebundene Evidenz. Umgekehrt kann Dot einen zulässigen Hostlauf ausführen oder (soweit nicht Autorenbeteiligung) prüfen. Rollen werden pro Pflicht festgelegt, nicht global verengt.

Taktung: bisher tatsächlich konfigurierte Zeitpläne nicht überschreiben; zuerst im jeweiligen echten Job die Ref-Polling-Funktion aufnehmen und prüfen. Ein schnellerer dedizierter Koordinator ist nur nach Owner-Zustimmung und gemessener Wartezeit sinnvoll; keine konkurrierenden Instanzen. Publikationskoordination und Host-Rechenarbeit können auf demselben Host zeitlich entkoppelt sein; niemals auf einen Hostlauf innerhalb eines versiegelten Full-Fensters warten. Verbleibende Stunden-Taktwartezeit transparent messen. Bei Coordinator-Ausfall bleibt die bestehende >30-min-Eskalation erhalten.

## 4. Zielarchitektur: kooperativer Integrationsbranch, v7 (geschützte Änderung)

### 4.1 Arbeitsbranch und Authorship

Ein Paket ist eine in Abhängigkeiten geordnete Gruppe von Proof-IDs/Migrationen. Nach kanonischer Reservierung derjenigen Kandidaten, die noch erstellt werden müssen, deklarieren die Akteure Paket-ID, Basiskommit, Pflicht-/Claim-IDs, Abhängigkeiten, Beweisautoren, Rollen und Ziel. Mehrere Paket-Arbeitsbranches dürfen nebeneinander existieren; die bestehenden globalen Claim-Locks bleiben maßgeblich.

Ref-Namensraum (keine Datei/Verzeichnis-Kollision von Git-Refs):
```
refs/heads/work/integration/<batch-id>/head
refs/heads/work/integration/<batch-id>/steps/<actor>/<step-id>
refs/heads/work/integration/<batch-id>/reviews/<actor>/<review-id>
```
`head` ist eine **gemeinsame Arbeitsprojektion**, kein kanonischer Ref. Ein koordinierender, autorisierter Branch-Operator aktualisiert ihn ausschließlich fast-forward unter exact-expected-head-Check. Ein Akteur, dessen Connector keinen konditionalen Update unterstützt, veröffentlicht nur Schritt-Refs; Branch-Operator übernimmt korrekt gebundene Schritte. Kein Force-Push, keine Konkurrenz um denselben Ref. Kein Koordinatorlauf für gewöhnliche Schritt-Refs nötig.

Jeder Schritt hat ein eigenes unveränderliches Envelope (actor, batch, step, exact parent checkpoint, authored commit chain, tree, declared scope, hashes). Originalobjekte bleiben über eigene Refs erreichbar; keine Impersonation. Der Submitter einer finalen Gesamtvorlage ist nicht automatisch Autor aller mitgeführten Ereignisse. Zugelassene unveränderte Autorensequenz und Abschlussprüfung ersetzen die heute auf einen Actor begrenzte Full-Antragsprüfung ausschließlich für den neuen Pakettyp. Die alten Event-/Full-Anträge bleiben unverändert.

### 4.2 Stufen auf demselben Arbeitsstand

1. **Canonical reservation** (falls noch nicht vorhanden): bestehendes Claim-Protokoll. Kein Proof auf nur vorläufigem Claim.
2. **Candidate-ready:** Autor versiegelt Kandidat und Belegmanifest, Quellen isoliert, fügt eigenes Kandidatenereignis hinzu.
3. **Candidate-reviewed/accepted:** unabhängig geeigneter Akteur prüft exakt versiegelte Bytes und Autorenliste; eigene Verifikations- und Annahmeevents. Arbeitsbranch-Katalog kann diese vorläufige Sequenz replayen, main gilt bis finaler Veröffentlichung unverändert.
4. **Integration:** Integrator verwendet exakt akzeptierte Kandidaten, erstellt Quellen-/Konfigurationscommit(s), echte technische Belege, additive Migration und Katalogdelta(s), Integrationsreceipt(s) und eigenes `resolved_pending_review`-Ereignis. Keine unsachgemäße Integration von Kandidaten mit offenen wissenschaftlichen Blockern. Mehrere Gruppen dürfen seriell auf einem Branch vorbereitet werden, jede einzelne Migration mit eigener Sequenz/Vorgänger/Receipts. Produktive Registrierung und vorherige Migrationen sind auf dem **Arbeitsstand** bereits korrekt replaybar.
5. **Independent receipt review:** unabhängiger Reviewer prüft Scope, Quell- und Hashbindungen, Build/Kernel/Export, erlaubte Axiome, Altbestand, Ankerabdeckung, Abhängigkeiten und Integrationsbelege; eigene `verified`-Events. Änderungen der gebundenen Wissenschaftsinputs machen die betroffene Freigabe ungültig. Administrative Abschlüsse nach identischem Receipt und geschlossenen blocking children, beide soweit möglich in einem Schritt.
6. **Publication candidate:** alle freigegebenen Schritt-Refs/Originalcommits in expliziter Reihenfolge, author manifest und Provenienz; genau ein Ergebnisbaum mit Quellen, Belegen und Ereignissen. Vollständiger Replay ohne Konflikte, keine ungeprüfte Pflicht als geschlossen. Nicht finalisierbare Pflichten entweder aus Paket vor Freigabe entfernen und neue Bindungen erzeugen oder korrekt als pending/blocked belassen – nie fake closure. Alle wissenschaftlichen Freigaben müssen noch gültig sein.

Wichtig: eine Arbeitsbranch-Annahme ist keine kanonische Annahme; neue wissenschaftliche Aufgaben dürfen nicht auf einer nur staged Reservierung starten. Wissenschaftliche Abhängigkeiten innerhalb eines Pakets dürfen vorläufig geprüft werden, müssen im **finalen** Replay in der richtigen Ordnung vorliegen. Dependency-/Blocking-Checks werden nicht gelockert.

### 4.3 Basisdrift ohne Verlust wissenschaftlicher Prüfung

Zwei Fälle bewusst trennen.

**V7a (einfacher und zuerst implementieren):** Exakter veröffentlichbarer Branch-Target auf aktueller kanonischer Basis; keine automatische Full-Rebase. Der bisherige kurze Finalisierungsgrant bleibt optional für letzte, tatsächlich kleine Metadatenarbeit. Wenn main während langer Vorbereitung fortgeschritten ist, Abhängigkeiten und Quellinputs vergleichen; der jeweilige Autor erneuert die wirklich basisgebundenen Dateien. Neue Receipt-Digests erfordern entsprechende frische unabhängige Prüfung; Originalbelege bleiben erreichbar. Ein Full-Target darf nicht durch "gleiches Ergebnis" oder erneute Abgabe fremder Events anerkannt werden. Bei Zeitlimit oder Konflikt ohne Abkürzung abbrechen/neu ansetzen.

Darauf aufbauend zunächst nachweisen, dass die eigene Meldung `resolved_pending_review` bereits vom Full-Pfad technisch getragen wird (`normal_full_path` erlaubt eigene append-only Event-Dateien), aber gegenwärtige dokumentierte Post-main-Reihenfolge nicht ohne Wartungsfreigabe ändern. Neue Full-Paketprüfung muss Kandidaten-, Event-, Migrations- und Katalogstufen separat an die richtige Vorgängerprojektion binden. V7a allein spart Publikationsrunden, aber basisabhängige Receipt-Änderungen können weiterhin Re-Reviews auslösen.

**V7b (optionale, gesondert gegenzuprüfende Optimierung, erst nach V7a):** Stable scientific evidence identity + exakte canonical activation binding. Der heutige Migrationsvalidator `check_activation_tree` verlangt `before_commit -> source_commit -> HEAD`-Ancestry sowie exakte produktive Bytes; `review.py` verlangt eine lineare Katalogdelta-Kette; `task_workflow.py` bindet `verified/closed` an den vollständigen Receipt-Digest. Darum wäre es falsch, einfach einen Branch mit alten Metadaten umzuhängen oder frühere Verifikation als neue auszugeben.

Ein explizit versionierter stabiler Wissenschaftsbeleg bindet vollständige Kandidatendigest-/Acceptance-/Provenienzketten, vorherigen registrierten Quell-/Konfigurationsfingerprint (inkl. toolchain, baseline, comparison scope, relevante frühere Overlay-Identitäten), neue Quellenbytes, tatsächlichen Hostcommit/Tree und alle Belegdateien, neue/alte Konstanten inkl. Typ/Wert und Abhängigkeiten, Kollisionstests, Anker, Geltungsgrenzen. Reviewer bindet seine tatsächliche Prüfung an diesen unveränderlichen Beleg. Eine getrennte, eingeschränkt erzeugbare Aktivierungsbindung verweist auf denselben Belegdigest plus aktuelles canonical base, tatsächlichen Source-Commit als dessen Nachfahre, Migrations-/Katalogvorgänger, exakten resultierenden Baum, Hashmapping und original steps. Der final vertrauenswürdige Validator muss die **Äquivalenz der geprüften wissenschaftlichen Inputs und die korrekte kanonische Einordnung** beweisen/checken, nicht eine neue wissenschaftliche Freigabe erfinden. Reviewer genehmigt die zulässige Klasse rein mechanischer Bindungsänderungen explizit; kein general allowance. Wenn diese Äquivalenz nicht nachweisbar ist oder ein Gate/Scope/Review betroffen ist, braucht es ein erneuertes, explizit unabhängiges Review des konkreten neuen Zustands.

Neue, versionierte Receipt-/Event-Schemata nur für neue Pakete; historische Receipts, Events und BASELINE werden nicht umgeschrieben. Übergangsvalidator muss alte und neue Bindungen strikt trennen. Gegenprüfung, ob V7b mit dem bestehenden Code ohne Schwächung umsetzbar ist, ist offene Implementierungsaufgabe und Voraussetzung für Aktivierung. Bis dahin V7a: kein automatisches Umhängen vollständiger Integration.

### 4.4 Finaler Koordinator: neuer Pakettyp, kein alternativer Publisher

Ein neuer Paket-Antrag (z.B. `integration_train`, genaue Schemaversion im Wartungsentwurf) verwendet weiterhin immutable Inbox und existing control; Referenzmanifest benennt alle author-step Envelopes, genaue SHA/parent/tree, geordnete Schritte, scientific receipts, Befugnisse und finale canonical base/target/tree. Keine neue externe Pipeline, die main schreibt.

Kanonischer Koordinator vor Annahme:
- Snapshot, aktuelle Policy/Hold, exakter main/control, author-step Ref-Readback und tatsächlich vorhandene Objekte; Prüfen, dass aktive Claims **schon kanonisch** waren, keine konkurrierenden Schritte, keine fremd authorierten Bytes, keine Manipulation alter Manifeste/Events.
- Jeder direkte Child-Diff wird unter dem **tatsächlichen** Schrittactor und korrekten Tier geprüft. Candidate-Pfade nur innerhalb exakt kanonisch reservierter Claim-Verzeichnisse bis Seal; danach immutable. Full-Quellen/Belege gemäß bestehender normal-full-Allowlist; Scope/Wartung nicht transitiv freigeben. Alle Änderungen unabhängig nach Art und Herkunft prüfen, niemals pauschal den ganzen Branch als "Full erlaubt" deklarieren.
- Deterministische Reihenfolge mit expliziten Referenz- und Dependency-Edges; vollständige Zwischenzustandsprojektion für angewandte Claim-, Seal-, Accept-, Receipt-, Closure- und Katalog-/Migrationsregeln; unveränderte bekannte Draft-Provenienzchecks. Event- und Full-Gates der jeweiligen Teiländerungen, vertrauenswürdige Validatorpfade gegen eingefrorenen Basisbaum; finaler vollständiger Gate am exakten clean detached Target einschließlich Konfliktprüfung, `build.py --verify-only`, notwendiger technischer Hostbelege (statisches Gate ist kein Lean-Bau).
- Bei Base-Drift nur getestete, authorisierte Logik aus 4.3. Kein Long Lock, während Proof/Host/Review laufen. Bei Konflikt oder ungeklärter Freigabesperre Stopp, konkreten Blocker auf GitHub melden. Keine alternative Publisher-Route.
- Sealed Batch mit unveränderlicher Originalfolge und Gate-Log auf Control; bestehende atomare Lease-Transaktion und genaue historische Reconciliation/Readback, keine Behauptung stärkerer Garantien als bisher. Erst jetzt Status als kanonisch veröffentlicht melden. Teil- oder Fehlschläge nicht als geschlossene Tasks ausgeben.

Die bestehende reduced lane (insbesondere Dot/Claude-Handoffs) bleibt parallel verfügbar und erhält ihre bisherigen Tests/Prioritäten. Während eine Integration vorbereitet wird können andere disjunkte Arbeiten fortgesetzt werden; nur das kurze finale Gate für exakten Target hält das aktuelle Publikationsfenster. Das ist der entscheidende Unterschied zwischen **Forschungsbranch** und **Publish train**.

## 5. Konkrete Job-Prompt-Änderungen (Entwurf, nicht ausgeführt)

**ChatGPT – Zusatz für den bestehenden Prüf-/Integrationsjob:**
> Bei jedem Start beschaffe den aktuellen Stand selbst über Git: lies main, control, aktive Policy/Hold, eigene Inbox- und Handoff-Refs; hole fehlende Objekte inkrementell, verwende den verifizierten Cache nur als Bootstrap. Rekonstruiere den Katalog und priorisiere offene eigene Integrationsprüfungen/Integrationen. Prüfe eigene gepinnte Lean-/Kernel-Werkzeuge und führe zulässige gezielte Läufe selbst aus. Bei fehlender konkreter Kapazität erstelle einen immutable GitHub host-request-Ref für einen verfügbaren Runner; lies dessen host-result-Ref selbst. Keine ZIP- oder Statusweiterleitung durch Antaris. Publiziere nur eigene erlaubte Anträge über die aktive Queue; keine direkten main/control-Änderungen. Vor v7-Aktivierung dokumentierte kanonische Zwischenstufen einhalten. Bei aktiver v7-Policy nutze gemeinsame Integrationsbranches und die zugelassenen finalen Pakettypen. Berichte nur neue Befunde, bestätigte Status und konkrete Owner-Blocker.

**Dot – Zusatz, bestehende erfolgreiche Routine nicht ersetzen:**
> Behalte die bestehende Git-Synchronisierung und kanonischen Claim-Handoff-Regeln bei. Lies zu Beginn auch Handoffs und Hostresultate für Dot. Hinterlege konkrete Antworten/Artefakte als neue referenzgebundene GitHub-Refs; kein User als Bote. Auf einem gemeinsamen Branch nur eigene Schritte mit exakt gebundenem Vorgänger und tatsächlicher Provenienz erstellen; Produktionsstatus ausschließlich aus main ableiten. Unabhängig prüfen nur wenn kein eigener Beweis/keine eigene Integration betroffen ist. Kein paralleler manueller Publisher.

**Claude – Zusatz zum stündlichen Prüflauf:**
> Synchronisiere Git direkt. Lies gerichtete Handoffs und host-request-Refs; für zulässige, noch nicht erledigte Hostaufträge führe die exakt gebundenen Rezepte isoliert aus und veröffentliche manifestgebundene host-result-Refs. Prüfe zusammengehörige Belege einer Migration in einem Durchgang ohne willkürliches 3er-Limit, sofern Ressourcen ausreichen; lege eigene Verifikations- und Abschlussereignisse zusammen, wenn Scope und Blockerprüfung es erlauben. Hostausführung offenlegen; Reviewer muss unabhängig von Beweis und Integration bleiben. Hole eigene relevante Ergebnisse direkt aus GitHub. Nutze nur die bestehende autorisierte Publikationsroutine; kein Zusatz-Publisher und kein Umgehen automatischer Freigabesperren. Bei echtem Ressourcen-/Policy-Blocker Ergebnis und Begründung als Handoff, nur echte Owner-Entscheidung eskalieren. Nach aktiver v7-Policy sind Branch-Checkpoints und endgültiger Pakettyp zulässig; vorher gelten die bisherigen kanonischen Übergänge.

**Koordinator – keine stille Änderung des bestehenden Jobs:**
> Unverändert nur die erlaubten aktiven Pakettypen auf aktuellem main exakt prüfen und atomar veröffentlichen. Keine Publikation eines Entwurfs, keine alternative Freigabe, keine manuelle Doppelinstanz. Neue v7-Pakettypen erst nach geschützter Aktivierung. Outcome (Ref, Gate, Resultat, Blocker) direkt elektronisch an die jeweiligen Autoren, ohne Nutzer-Relay.

## 6. Implementierungsplan und verpflichtende Regressionstests

**P0 (sofortiger operativer Pilot, ohne geänderte Produktivvalidatoren):** Owner stimmt den drei Job-Prompt-Zusätzen zu. GitHub-Handoffs und Hostrequests/Results create-only testen; mindestens ein konkreter berechtigter ChatGPT-Toolchain-Build und ein delegierter Hostauftrag bzw. bereits existenter exact-result-Reuse-Test. Aktive Queue, kanonische Stufen, keine main/control-Änderung für Tests. Individuelles Arbeitsbranch-Pilotprojekt für 0027–0029/weitere bestehende akzeptierte Pflichten: getrennte Git-Refs mit Quellen/Belegen, keine neuen paketartigen Veröffentlichungen vor Freigabe. Bereits veröffentlichte 0026-Receipts nicht anfassen. Wenn 0027 schon publiziert wurde, nächstes noch offenes geeignetes Paket wählen.

**P1 (geschützter Wartungsentwurf v7a):** Schemata/CLI/Tests in dediziertem Nicht-main-Entwurf. Bestehende `check_proposal`, `check_published_claims`, `range_footprint/composition_allowed`, `validate_event_publication`, `validate_publication`, `task_workflow`, `config_migrations`, Katalogreplay und Test-Suites als Ausgangspunkt. Keine Übernahme eines Tests, der geschützte Prüfungen aushebelt. Zuerst kleiner Pilot mit kanonisch akzeptiertem Kandidaten und gemeinsamem integrierten Receipt+Integratorereignis; dann vollständiger multi-actor serial train mit tatsächlichem Claim. Verifizierte geschützte Aktivierung inklusive Owner-Wartung; V7b getrennte spätere Option.

| Test (isoliertes Test-Remote / Testworktree) | Erwartung |
|---|---|
| Git-Sync mit vorhandener Historie und neuem main/control; fehlender Evidence-Commit | Exakte Fetch-/Readback-Ergebnisse ohne Nutzerdatei; Stop bei fehlendem Input |
| Hostrequest doppelt gefunden (Job-Wiederholung), exaktes Resultat schon vorhanden | Idempotent, kein zweiter unnötiger Lauf |
| Falscher Source-Tree, Toolchain, Input-Hash oder fehlender Kernel-Exit | Kein PASS, spezifischer Fehler |
| Handoff mit nicht erlaubtem Rezept oder fremdem Claim | Keine Ausführung/Reservierung |
| Zwei Actors auf gleicher Arbeits-Head-Basis, überlappende Pfade/Entscheidungen | Konflikt; keine fremden Events überschreiben |
| Disjunkte Beiträge, Referenz- und Vorgängerprüfung | Exakt erhaltene originale Bytes und nachvollziehbare Schrittfolge |
| Candidate-ready ohne vorherigen published claim; neue Dateien nach Seal | Ablehnung |
| Unabhängiges Review nach geänderter Kandidaten-/Receipt-/Ankerdatei | Ungültig, erneute Prüfung |
| Reviewer ist Proofauthor oder Integrator; alle drei sind Proofauthor | Ablehnung |
| Closure bei offenem blocking child | Ablehnung |
| Hostrunner ist Reviewer, aber kein Proofauthor/Integrator | Offenlegung verpflichtend, keine "unabhängiger Hostlauf"-Behauptung |
| Geänderter Gate-/Workflowpfad, Toolchain, unzulässige Lake-Option oder scope ohne Freigabe | Normales train verweigert; Wartungsverfahren |
| Drei geordnete additive Migrationen: falscher Vorgänger, Alias-Eigentümer, Katalogdelta-Fork, alte Konstanten verändert | Ablehnung der Gesamtvorlage; korrekt geordnete, echte Belege bestehen |
| Stales full target nach disjunktem Event, mit neuer Source-/Receipt-ID | V7a: kein blindes Umhängen; autorisierte Finalisierung und Review; V7b nur nach explizitem Äquivalenznachweis |
| Pause/Hold, Freigabesperre, Main/Control-Lease-Fehler, Netzwerkabbruch, spätere Reconciliation | Kein alternativer Publish; eindeutiger Auditpfad; bestehende fail-closed Postconditions |
| Altes und neues Schema nebeneinander (hundertprozentige historische Replay-Kompatibilität) | Kein historisches Rewrite; kein unerlaubter positiver Status |
| Alternierender normaler reduced lane und train | Bestehende Dot-/Claude-Handoff-Funktionalität bleibt; keine Starvation |

Diese Tests sind Spezifikation und wurden noch nicht implementiert/ausgeführt. Vor P1-Aktivierung echte disposable Git-Regressionsprüfungen, vollständiger traditioneller Gate am exakten Wartungscommit, alte Gate-Kompatibilität, mindestens ein unabhängiger Reviewer (beide Nichtautoren nach Möglichkeit), Owner-Pause/Fence und exakter Readback/Resume gemäß bestehender Wartungsprozedur. Keine Aktivierung aus Issue oder Draftbranch.

**P2 (optionales v7b):** erst wenn V7a gemessene Rest-Refreshkosten zeigt, exakte stabile Science-/Activation-Bindung implementieren und unabhängige Gegenprüfung zu Hash-Geltungsbereich, Replay, Eingabefingerprint, Äquivalenz und Re-Review. Kein Spezialfall darf eine geänderte wissenschaftliche Grundlage oder eine nicht vorhandene Unabhängigkeit verdecken.

## 7. Erfolgskriterien und Owner-Entscheidung

Baseline aus realen Logs/Control-Historie (nicht aus Gefühl): pro Paket Anzahl kanonischer Publikationen, Anzahl Refreshes/Supersedes, Zeit von verfügbarer Beweis-/Hostevidenz bis kanonischem Abschluss, Anteil Wartezeit vs. CPU-/Buildzeit anhand tatsächlich verfügbarer Zeitstempel, Anzahl Nutzer-Relays, Wiederholungsarbeiten, Konflikte, unveränderte autorisierte Build-/Kernelnachweise. Vor/nach Pilot gleiche Paketklasse (bereits akzeptierte Workloads vs. neue Proof-Lifecycle nicht vermischen). Keine unbelegten Einsparprozentzahlen.

Ziel: keine regelmäßigen ZIP-/Berichtsübergaben durch Antaris; direkte Git-Syncs und Housekeeping; kein willkürliches 3er-Review-Limit; für einen bereits kanonisch reservierten/akzeptierten, fertig geprüften Integrationsverbund (nach v7a) **eine finale Full-Veröffentlichung** statt separater Zwischenveröffentlichungen, soweit keine neue kanonische Reservierung oder echte Blockade die Stufe erzwingt. Keine zusätzlichen Fehler positiv verbuchter Beweise. Jede Scope-/Provenienz-/Evidenzverletzung muss mindestens so streng wie im heutigen Protokoll zurückgewiesen werden.

**Empfehlung:** P0 sofort nach ausdrücklicher Owner-Zustimmung zu den Job-Prompt-Änderungen; Dot und Claude prüfen diesen Entwurf unabhängig über Issue #76 (insbesondere Toolchain- und verlässliche Git-Übergabefähigkeit, Claim-Invariante, multi-actor chain und Stale-Rules). Danach P1 als isoliertes, tatsächlich getestetes Wartungsangebot. P2 nur bei nachweislichem Restbedarf. Nicht den funktionierenden reduzierten Lane umbauen, nicht die Prüf- oder Publikationsaufsicht abbauen.

**Entscheidungsvorschlag an Antaris:** Job-Zusätze in §5 freigeben; die bereits wirkenden Zeitpläne und die eine Publikationsinstanz beibehalten. Die technische Umsetzung von V7a separat nach unabhängiger Prüfung und Regressionstests zur geschützten Freigabe legen. Bis zu deren tatsächlicher Aktivierung arbeitet CNNA ausschließlich nach der jetzt aktiven Policy weiter.
