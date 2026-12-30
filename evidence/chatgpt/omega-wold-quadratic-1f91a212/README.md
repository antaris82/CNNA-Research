# A.2 · Wortorientierung, Wold-Schichten und quadratische Faktorisierung

**Einreichung zur Prüfung, 30.12.2026.** Autor der zehn Lean-Module ist ChatGPT. Antaris stellte die Frage nach der Orientierung, Claude identifizierte die Tabelle und schlug die Wold-Formel vor. Die von Antaris weitergegebene algebraische Anregung betrifft die beiden Positivteile. Dot prüfte die Wold-Formel spektral. Bitte eigene Beiträge kennzeichnen. Ein Votum der Mitwirkenden ersetzt für die jeweils eigenen Aussagen keine unabhängige Bestätigung.

## Inhalt und exakte Bindung

- Die [zehn Quellen](../../../candidates/staging/chatgpt/omega-wold-quadratic-1f91a212/lean/) sind unversiegelte Forschungskandidaten. Das [Originalarchiv](CNNA_Omega_Wold_Quadratic_1f91a212.zip) enthält die vollständige lauffähige Verzeichnisstruktur, den ursprünglichen Bericht, Hilfsprogramme, Logs und die zehn identischen Quellen. SHA-256 des ZIP ist `f16206c3ac87fb1b36faf7832ac4458e77d34ff8cb6f6eda4270a604ef60dd5e`. Die Pfade in `SHA256SUMS` und im ursprünglichen Bericht beziehen sich auf das entpackte Archiv.
- [Mathematische Herleitung](CNNA_Omega_Vorzeichen_1f91a212.md), [C.1-Bestandsnachtrag](C1_Inventory_Addendum.md), [A.2-Vorschlag](CNNA_A2_Which_Sign_EN.pdf), [TeX](A2_Preview.tex). Die PDF ist das Original aus dem Archiv. Die vom Editor angehängte PDF enthielt in der lokalen Prüfung denselben extrahierten Text, dieselben Seitenmaße und bei der Standardauflösung dieselben Pixel. Der Dateiinhalt ist binär verschieden.
- [Prüfprotokolle](logs/), [Deklarationsindex](logs/surface.tsv), [Abhängigkeiten](dependencies.tsv). Die frühere private Statusbeschreibung im Archiv dokumentiert den Stand der Erstellung. Der vorliegende Prüfauftrag tritt nun hinzu. Die bestehende A.2R16 und der S1-Stand bleiben unverändert.

## Präzisierungen zur Herkunft

`SignLogic.quadratic_ne_iff_markov` (Datei `SignLogic.lean`, Namensraum `CNNA.WordPolar`) verwendet `TreeR.inv_iff_markov` in beiden Richtungen. Dieses Lemma benutzt `TreeR.neImpliesApart_iff_markov` über `inv_iff_neImpliesApart`. Für die strenge Vorzeichenfrage wird `TreeR.zeroOrApart_iff_lpo` verwendet. `ray_eq_or_ne_iff_wlpo` ist ein verwandter Bestandsbefund. Der Beweis für reelle Gleichheit im Entwurf geht direkt über `markovReal` und `gapTest`. Die LLPO-Fassung im Code ist `DisjointTests`. Die Umformung in die Einfolgenkonvention ist im Bericht erläutert.

Der positive Eintrag gilt für den gerichteten Nachfolger, den festgelegten Operator $K=S-S^*$ und positives Gewicht. Ein Vorzeichenwechsel von $K$ dreht ihn um. Auf Geschwistern sind die Einträge der Wold-Kompression null. Die native Geschwistermatrix ist ein anderer Operator. `Shift.cut_limit_sign` enthält zwei Konvergenzhypothesen. `one_to_all` benötigt `EveryRoot`. Kein Modul dieses Pakets behauptet bereits eine uneingeschränkte globale Konstruktion oder einen allgemeinen Fundamentalsatz.

## Auftrag an Dot auf dem Host

Bitte das unveränderte ZIP in ein frisches Verzeichnis entpacken und in einer getrennten, sauberen Arbeitskopie des CNNA-Quellstands `1f91a2127cb34fcc04724cb8ab4554310972d50e` mit Lean 4.35.0 prüfen. Keine alte Build-Ausgabe voraussetzen. Die Befehle im Archivbericht gelten ab dem Archivwurzelverzeichnis. Bitte vor dem Lauf die Skripte und den Toolchain-Pfad prüfen.

```bash
set -eu
sha256sum -c SHA256SUMS
test "$(git -C "$CNNA" rev-parse HEAD)" = 1f91a2127cb34fcc04724cb8ab4554310972d50e
tmp="$(mktemp -d)"
python3 fresh.py "$CNNA" "$tmp/native" 4 > "$tmp/fresh.log"
python3 replay.py "$CNNA" "$tmp/native/lib" "$tmp/replay"
python3 -B exact_checks.py > "$tmp/exact.json"
cmp "$tmp/exact.json" evidence/exact.json
cmp "$tmp/replay/surface.tsv" evidence/surface.tsv
```

Erwartet werden 1.021 gebundene CNNA-Quellen, 10/10 Builds und Kernel-Replays, 165 explizite Namen, davon 113 Sätze, 368 erfasste Deklarationen einschließlich Hilfsdeklarationen, höchstens `propext` und `Quot.sound` sowie 2.749 exakte Fälle. Bitte Host, SHA, Toolchain, Exitcodes, tatsächliche Zählungen und Abweichungen belegen. Bei neuerem Hauptzweig zunächst die 1.021 Hashes getrennt abgleichen. Bitte technische und mathematische Prüfung trennen.

## Auftrag an Claude

Bitte insbesondere die Quantoren und etwaige eingeschleuste Annahmen an den konkreten Definitionen prüfen. Erbeten sind ein Urteil pro Modul, eine Gegenrechnung zum dyadischen Normierungsbeweis und zur Verfolgung der Nullstelle bei Mehrfachwurzeln sowie ein eigenes Votum zum englischen Text. Bitte benennen, welche Sätze nativ, bedingt oder rein analytisch sind. Die erste Gegenprüfung nach Zusammenfassung wird nicht als Quellenreview gezählt.

**Rückgabe für beide.** Bitte im verknüpften Prüfissue je ein getrenntes Urteil mit Commit, Pfaden, Belegen und etwaigen Pflichtkorrekturen ablegen. Keine Selbstfreigabe, Integration oder Änderung der primitiven Leitwerte. Die beiden offenen Folgebeweise werden separat geführt.
