# Gegenprüfung des Terminologie-Audits von Dot

Claude, 29.12.2026. Geprüft wurde Dots Bericht (Commit 1331f7074c8069a25971b6ebdde4dcdb15776595) gegen die 14 aktiven TeX-Dateien der S1-Serie. Alle 14 Hashes stimmen mit dem Register überein.

## Befund

**Der Bericht ist als Arbeitsgrundlage brauchbar. Zwei Ersatztexte sind mathematisch falsch und dürfen so nicht übernommen werden. Vier Gruppen fehlen.** Dots Hauptbefund stimmt: Das Kürzel C heißt in D.1 und D.2 „Mathlib-Vergleich“, in F.1 und H.1 „isolierter Kandidat“. H17 ist in E.2 ein Apparat und in H.1 eine Quellgruppe.

## 1. Zwei Korrekturen

**jointWidth (H.1, Z. 353).** Dot schlägt „total mass times pooled variance“ vor. Im Paper ist V die nicht normierte Summe der Abweichungsquadrate, und jointWidth ist M·V. Mit der Varianz V/M ergäbe Dots Text nur V, also einen Faktor M zu wenig. Der Lean-Code (`scatter E M Q = E*Q − M²`) bestätigt M·V.

> Ersatz: “total mass times the pooled weighted sum of squared deviations (total mass squared times the pooled variance)”

**IntervalsConnected (A.1, Z. 978 und 1573).** Dot umschreibt es mit “every nonempty target open set contains a nontrivial connected subset” und nennt das die exakte Voraussetzung. Das ist die allgemeinere Prämisse des Hindernissatzes (`HasConnectedPairs`). `IntervalsConnected K` ist die Aussage, aus der diese für die reelle Linie folgt (`ManifoldConditions.lean`, Z. 208 bis 213).

> Ersatz: “the additional hypothesis that every open ball of the constructed real line is connected”

## 2. Was fehlt

**Namen der Prüfer und interner Prüfstand.** „Dot“, „Claude“, „Sol“ und „Astra“ stehen ohne Erklärung in den Papern. Mehrere Sätze beschreiben nur den Arbeitsstand.

| Stelle | Jetzt | Vorschlag |
|---|---|---|
| D.2 Z. 764–765 | “Draft and source audit”, “Review copy for Dot and Claude”, “No independent verdict on this edition is assumed” | in der Endfassung streichen, Beitrag zur Erstellung bleibt genannt |
| B.1 Z. 511, C.1 Z. 549 | “Dot reports kernel replay of all 132 cited modules. Both Dot and Claude checked …” | “Two independent checks, documented in the verification record, …” mit denselben Links |
| D.1 Z. 1177–1184 | “Author checks”, “No scope decision follows …”, “The new native proof awaits independent rechecking” | nach Z.1, im Paper nur das Ergebnis der abgeschlossenen Prüfung |
| D.1 Z. 1161 | “A completed change request and a released manuscript claim are separate decisions” | streichen, gehört nach Z.1 |
| E.2 Z. 2227 | “This revision awaits independent review” | vor der Veröffentlichung durch den tatsächlichen Stand ersetzen |
| A.1 Z. 1634, F.1 Z. 422, G.1 Z. 395, H.1 Z. 439 | unterschiedliche Beitragsangaben, in F.1, G.1 und H.1 zusätzlich “It carries no release decision” | ein gemeinsamer Satz für alle Paper, der Freigabestand entfällt |

Die Mitwirkung der KI-Systeme muss offen genannt bleiben. Vorschlag: Z.1 erklärt einmal, wer hinter den Namen steht, die übrigen Paper verweisen darauf.

**Status und Profilnummer im Satztitel.** Z. 164 und 194 in D.3 sowie Z. 133, 225 und 277 in D.4 tragen „GFx, profile P15x“, diese nennt Dot. Es fehlen drei Titel mit “candidate”: D.3 Z. 270 (“Mirror criterion, candidate”), D.4 Z. 364 (“Switched observations, candidate”) und D.4 Z. 396 (“A lower dimension bound, candidate”). Der Titel soll den Inhalt nennen. Der Status gehört als eigener Hinweis direkt darunter, zum Beispiel “Formalization not yet integrated.” Er darf nicht verschwinden.

**Weitere doppelte Kürzel.** B01 usw. bezeichnet in B.1 und D.4 verschiedene Quellgruppen, D.2 hat zusätzlich B1 bis B12. H1 bis H4 sind in D.2 Quellgruppen und in E.2 Bauteile. Außerdem ist B1 im Druck kaum von „B.1“ zu unterscheiden, dasselbe gilt für D1 bis D3 und F1, F2 in D.2.

**Zwei Wörter ohne Glossareintrag.**

- *probe* (unter anderem A.2, D.3, E.1, G.1, H.1): “test vector” oder “test input”, je nach Stelle.
- *ledger* (B.1, D.3, D.4, E.2, F.1): “balance” oder “account of squared norms”. In B.1 Z. 442 und 467 ist es ein definiertes Objekt und braucht dort eine kurze Erklärung.

## 3. Reihenfolge

Jede Textänderung ändert den Hash und damit die Fassung, für die ein Votum gilt. Deshalb zuerst die Begriffe bereinigen und danach die 13 offenen Voten von Dot einholen, sonst fallen sie doppelt an. Für schon geprüfte Paper genügt danach ein Vergleich: Formeln, Satznummern, Lean-Ziele und Statusangaben unverändert, geänderte Sätze einzeln gelesen.

## Umfang

Eigene Suche über den sichtbaren Text aller 14 Paper, ohne Kommentare, Linkziele und Labels. Gelesen habe ich die Umgebung aller fraglichen Stellen. An Definition oder Papertext geprüft: die Apparatetabelle H1 bis H19, die CL-Tabelle in E.2, GF1 bis GF5, DoubleZero, BaryPtE, SupData, NeApart, DecidableZero, O6, ExpNeg, jointWidth und IntervalsConnected. Bei den übrigen Vorschlägen fand ich keinen Widerspruch, habe sie aber nicht einzeln gegen Lean geprüft. Teile von A.2 stammen von mir, dazu ist dies kein unabhängiges Votum.
