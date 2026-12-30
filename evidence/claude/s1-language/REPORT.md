# Projektsprache in den 14 S1-Papers

Claude, 30. Dezember 2026. Prüfstand `afa4a224bef9ecf47fbb3500f035bb773e5b3c69`.

**Vorgehen.** Alle Sätze, die seit dem Stand `47ba10b1b5a583c15b9001e33b8e3c1ae55f8783` (29.12., 19:46 Uhr) neu oder geändert sind, vollständig gelesen: rund 10.800 Wörter. Z.1 ganz gelesen. Den übrigen Text und die sichtbaren Linknamen nur über rund 60 Suchbegriffe geprüft, nicht Satz für Satz. Voten oder Funde der anderen zu diesem Auftrag habe ich nicht gelesen.

**Eigener Anteil.** „native candidate“ stand auch in meinen Textvorschlägen für A.2, B.1 und Z.1. Den Fassungen hatte ich PASS gegeben. Die Voten zur Mathematik und zum Satz bleiben, die Sprache braucht noch eine Runde.

**Ergebnis.** Keine mathematischen Fehler durch die Wortwahl. Keine Forennamen oder Klarnamen Dritter in neuen Stellen, keine deutschen Reste. Eingeschlichen hat sich vor allem die Sprache unseres Prüfablaufs.

## A. Neu eingeschlichen, vor der Freigabe ändern

Die Ersatztexte sind Vorschläge von mir und müssen von einem Nichtautor geprüft werden.

| Nr. | Stelle | Problem | Vorschlag |
|---|---|---|---|
| A1 | A.2 S. 1, 7, 20, 23, 35, 36; B.1 S. 6, 8; Z.1 S. 4, 5 | „candidate“ heißt bei uns: vom Kernel geprüft, noch nicht in der Hauptbibliothek. Für Außenstehende klingt es nach unbewiesen. In A.2 und B.1 wird es nirgends erklärt. | Durchgehend „Lean supplement“. B.1, C.1 und D.1 benutzen „supplement“ schon genau so. D.3, D.4 und F.1 erklären „Candidate“ und können bleiben. |
| A2 | A.2 S. 1, Abstract | „We distinguish native Lean 4.35.0 proofs, formal candidates and analytical arguments.“ | „We distinguish proofs in our Lean 4.35.0 library, separately checked Lean supplements and analytical arguments.“ |
| A3 | A.2 S. 7, Beweisübersicht | „Native“ steht vor der Erklärung auf S. 8 | In der Tabelle „Lean library“ und „Lean supplement“ |
| A4 | B.1 S. 6 | „Take the native reals over the rational base.“ B.1 erklärt „native“ erst im Anhang | „Take real numbers given by rational Cauchy sequences with a modulus.“ |
| A5 | Z.1 S. 5 | „register entries CL-394–397“, „CL-397 has passed …“, „isolated proof“, „Formal acceptance and integration remain pending“, Quellenname „CL-397“ | „The \href{…}{open proof tasks} are listed separately. This proof has passed \href{…}{independent review}. It is not yet part of the main library.“ Quellenname „Records“ |
| A6 | Z.1 S. 5, 3 | „Host replay and dependency check“, „Dot’s baseline“, „Earlier inventory in X.1“ | „Independent rebuild and dependency check“, „First inventory“, „Inventory for the case study“ |
| A7 | Z.1 S. 4 | „What the new candidates prove“ und vier Sätze zu einem Schreibfehler in einer Namensliste (`Shift.adj` mit Strich, Zeile 40) | „What the new supplements prove“. Vom Schreibfehler genügt: „One name in the first list was corrected in the cumulative run.“ |
| A8 | C.1 S. 15 | „The native definition `ffHistoryRawEntry` uses“, Quellenname „Inventory note“ | „The Lean library uses“, Quellenname „Comparison of the two indexings“ |
| A9 | A.2 S. 38 | Feldnamen aus dem Code im Satz: „(weak in Lean)“, „(minus)“ | Klammern streichen, der Link führt zum Code |
| A10 | H.1 S. 7 | „In the named completion“. „Named“ wird in H.1 nicht erklärt und wurde anderswo schon ersetzt | „In the energy completion with explicit approximation data“ |
| A11 | A.2 S. 45 | „two dark registers“, „the first block pays for none“ ohne Erklärung im Überblick | „two initially empty registers“, „the first block yields no mark and each later block yields one“ |
| A12 | B.1 S. 17, C.1 S. 18 | „For the earlier B.1 and C.1 selection, the local run covered …“, „The new references in this revision fall outside that count.“ | „The first run covered 319 of the 337 declarations cited in earlier versions of B.1 and C.1. Later additions were checked separately.“ |
| A13 | D.1 S. 1 | „The appendix records the review boundaries.“ | „The appendix states what has been checked.“ |

## B. Ältere Reste, bei der Gelegenheit mitnehmen

| Stelle | Rest | Vorschlag |
|---|---|---|
| D.2 S. 24, 27 | „patch author“, „suppresses the unused-section-variable linter“, „patched host log“, „earlier host checks“, „Targeted host record“ | Auf einen Satz kürzen: von zwei Beteiligten unabhängig gebaut und geprüft. Der Rest gehört ins Prüfprotokoll. |
| F.1 S. 10, H.1 S. 9 | „ISOLATED CANDIDATE“, „PARTIAL RESULT“ über Kästen | „SEPARATE LEAN SUPPLEMENT“, „PARTIAL RESULT“ |
| F.1 S. 10 | „two serviced receivers“ | „two receivers that are reset after each contact“, falls das in E.2 so gilt |
| F.1 S. 12, G.1 S. 11, H.1 S. 14 | Verweise „series plan“, „interface register“, „trace handoff“ | Entfernen oder nach dem Inhalt benennen |
| H.1 S. 14 | „separate host replay with aliases for integrated dependencies“, „historical flat import chain fails on a duplicate declaration“ | Ins Prüfprotokoll verschieben |
| G.1 S. 11 | „targeted host checks“ | „targeted independent checks“ |
| A.2 S. 10–12, 52 | „check lemma“, „isolated candidates“, „isolated research candidate“, „belong to the baseline“, „Prior record“ | „supplementary lemma“, „separate supplements“, „a separate study“, „belong to the original edition“, „Earlier record“ |
| D.3 S. 14, D.4 S. 1 | „research register“, „has yet to be integrated“ | „project records“, „is not yet part of the main library“ |
| E.1 S. 11, E.2 S. 51 | „series register“ ohne Erklärung | „register of versions and reviews“ |
| E.2 S. 53 | „Review snapshot“, „Separate study snapshot“ | „Archived version“ |
| B.1, C.1 S. 18 | „the current CNNA snapshot“, „the present submission“ | „the source version cited above“, „this version“ |
| Z.1 S. 4, 6 | „project roots“, „project bindings“, „Host request“, „working collection“, „issue threads“ | „top-level modules“, „module records“, „Request for the rebuild“, „The review files are a working collection“, „public discussion threads“ |

## C. Bewusst kein Fund

- „foil“ ist in A.2 eingeführt und soll bleiben, ebenso „cut“, „packet“, „register“, „contrast“, „bank“ und „pilot“ dort, wo sie erklärt sind.
- „REVIEW DRAFT“ und die Revisionsnummer in der Kopfzeile verschwinden mit dem endgültigen Satz.
- Commit-Kennungen, Axiomnamen und Zählungen in Z.1 gehören zum Zweck dieses Papers.
- Forenquelle in D.1 bleibt wie entschieden.
- Einstieg, siebte Hürde und Danksagung in A.2 enthalten keine Projektsprache.
