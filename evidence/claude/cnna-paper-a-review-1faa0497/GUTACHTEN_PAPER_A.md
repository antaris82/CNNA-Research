# Paper A · „Warum?!“ / „Why?!“ · Prüfung der überarbeiteten Fassung

Gutachter: Claude. Prüfstand: Commit `1faa0497`, Lean-Quellen `a289477c`, Lean 4.35.0.

| Datei | SHA-256 |
|---|---|
| DE PDF | `9c85e2e7…37f9` |
| DE TeX | `0bca9f99…aba7` |
| EN PDF | `065748a1…9f62` |
| EN TeX | `dfb018da…438f` |

**Unabhängigkeit.** Zu dieser Fassung lag beim Prüfen kein Gutachten von Dot vor. Dots Gutachten zur Vorfassung `b54263ac` habe ich für den verlangten Abgleich gelesen. Zeilenangaben zählen ab `\begin{document}` der deutschen TeX-Datei.

## Urteil

| Punkt | Ergebnis |
|---|---|
| Eingearbeitete Korrekturen | **Vollständig**, bis auf eine kleine Stelle (K6). |
| Elternrekonstruktion | **Richtig**, im Kernel bestätigt und unabhängig nachgerechnet. |
| Abgrenzung zum globalen Rest | **Richtig.** Kann klarer gesagt werden (E1). |
| Übrige Mathematik | **Bestanden.** Eine Literaturangabe ist falsch (K1), eine Formulierung zu stark (K2). |
| DE und EN | **Bestanden** mit drei kleinen Angleichungen (T1 bis T3). |
| PDF | Entspricht dem TeX. Ein Tippfehler (K3), eine verwaiste Überschrift (K4). |

Nach K1 bis K4 habe ich keinen Einwand mehr gegen die Fassung.

## 1. Ausgeführte Prüfungen

- **Verweise:** 367 je Sprache, 260 verschiedene, in beiden Sprachen dieselben in derselben Reihenfolge. Alle Repository-Verweise lösen auf.
- **Formeln:** 306 Formeln im Fließtext je Sprache, identisch. Der Anhang ist bytegleich.
- **Kernel, neu für diese Fassung** (`paperA_probe.log`, Exit 0): 219 native Ankerstellen, **497 Deklarationen**, kein `Classical.choice`, kein `sorryAx`.

| Axiome | Deklarationen |
|---|---|
| keine | 113 |
| nur `propext` | 21 |
| nur `Quot.sound` | 52 |
| `propext` und `Quot.sound` | 311 |

- **Nicht im Kernel geprüft:** die mathlib-Vergleiche und der Kandidat ActiveWorld, nur im Quelltext gelesen.
- **PDF gegen TeX:** Text verglichen, alle Seiten beider PDFs angesehen. Ich habe das TeX nicht selbst übersetzt.
- Das Skript im Anhang habe ich nicht ausgeführt.

## 2. Elternrekonstruktion (§5.7)

### Abgleich mit Lean

| Aussage im Text | Deklaration | Urteil |
|---|---|---|
| P_cP_v = P_vP_c = P_c | `reminimize_nested_up/down` mit `p3gp_anchor_le`, benutzt in `p3net_sibling_product` | richtig |
| P_cP_d = 0 für verschiedene Kinder | `p3net_child_cross_zero`, ResponseComplementNet:70 | richtig |
| D_{v,c}P_d = P_d | `p3net_sibling_visible_in_complement`, :74 | richtig |
| D_{v,c}D_{v,d} = P_v − P_c − P_d | `p3net_sibling_product`, :81 | richtig |
| P_v = D_{v,c} + D_{v,d} − D_{v,c}D_{v,d} | `p3og_parent_from_siblings`, ComplementInteraction:131 | richtig, für jeden Zustand aus H_p und jeden Eichknoten |
| Zerlegung in Kindanteile und Elternkern | `p3net_node_partition`, :259 | richtig |
| Einheitsvektor im Kern | `p3net_core_contains_unit`, :205 | richtig, Eichung in v steht im Text |
| Karten: Sicht und Rest, Umrechnung | GenesisResponseComplementAtlas:18–75 | richtig |
| Zwei globale Reste bestimmen alles genau bei Kantendisjunktheit | `ff_reconstruct_injective_iff`, GenesisComplementReconstruction:93 | richtig, beide Richtungen |

**Voraussetzungen vollständig:** gleiche Sektorbreite, zwei verschiedene Kinder, beide in der Auswahl enthalten.

### Eigene Gegenrechnung

`parent_check.py` baut die Sektoren unabhängig als harmonische Potentiale auf endlichen Bäumen (q = 2, 3, 4) und rechnet exakt mit Brüchen. In 180 von 180 Fällen stimmen alle Formeln. Der Elternkern hat dort die Dimension q−1, also genau die Zahl der Querkontraste. Ein einzelnes Komplement verliert in jedem Fall den Anteil seines Kindes.

### E1 · Empfehlung: den Einwand vorwegnehmen

Ein kritischer Leser wird sagen: Das Komplement D_{v,c} = P_v − P_c enthält P_v schon in der Definition, also ist nichts gewonnen. Die Antwort fehlt im Text. Sie lautet: Gegeben sind nur die beiden **Ablesungen** D_{v,c}x und D_{v,d}x, weder P_v x noch eine Kindantwort. Einfügen nach der Formel (Zeile 246):

> **DE:** Gegeben sind dabei nur die beiden Ablesungen $D_{v,c}x$ und $D_{v,d}x$. Eine allein genügt nicht, denn $D_{v,c}$ löscht jeden Zustand aus dem Sektor von $c$. Der fehlende Anteil steht aber in der anderen: $P_vx = D_{v,c}x + P_c(D_{v,d}x)$.

> **EN:** Only the two readings $D_{v,c}x$ and $D_{v,d}x$ are given here. One alone is not enough, since $D_{v,c}$ annihilates every state in the sector of $c$. The missing component is contained in the other reading: $P_vx = D_{v,c}x + P_c(D_{v,d}x)$.

Die Kurzform folgt aus `p3net_other_child_read` (ResponseComplementNet:117), wonach P_c(D_{v,d}x) = P_c x gilt. Beides ist in der Gegenrechnung mitgeprüft.

`p3gp_sibling_disjoint` (GenesisEdgePreparation:65) belegt außerdem, dass Geschwister kantendisjunkt sind. Den Schlusssatz der Box („Damit hat die Elternrekonstruktion eine zweite, globale Frage als Gegenstück“) würde ich konkret machen:

> **DE:** Zwei Geschwister sind immer kantendisjunkt. Ihre lokalen Komplemente liefern den Elternanteil, ihre globalen Reste sogar den ganzen Zustand.

> **EN:** Two siblings are always edge-disjoint. Their local complements give the parent component, and their global residuals even give the whole state.

### E2 · Empfehlung: eigener Abschnitt

Der Satz gibt CNNA den Namen (Complement Net), steht aber als 5.7 unter „Kontrollierte Vervollständigung und logische Stärke“. Er verdient eine eigene Abschnittsnummer.

## 3. Korrekturen

| Nr. | Stelle | Befund | Korrektur |
|---|---|---|---|
| **K1** | Z415, beide | „durch **Maßwechsel**“ / “by a **change of measure**” ist falsch. Kozyrev benutzt eine Variablenabbildung von Q₂ auf die positive Halbachse, die das Haar-Maß auf das Lebesgue-Maß überführt. Es gibt keinen Dichtewechsel. | DE: „durch eine **maßerhaltende Abbildung**“ · EN: “by a **measure-preserving map**” |
| **K2** | Z390, beide | „erhalten bleiben **genau** die … Paarungen“ / “are **precisely** those” behauptet auch, dass andere nicht erhalten bleiben. Das zeigt der Satz nicht. | DE: „**Nachgewiesen** ist nach jedem Testwort die Erhaltung der Paarungen gegen gemeinsame oder dunkle Testvektoren.“ · EN: “After every test word, preservation is **proved for** the pairings against common or dark test vectors.” |
| **K3** | Z326, DE | „null **sind sind** die“ | „null **sind, sind** die“ |
| **K4** | DE PDF, S. 16 | Die Überschrift „10 Primärliteratur im direkten Vergleich“ steht allein am Seitenende, die Tabelle beginnt auf S. 17. | Seitenumbruch vor Abschnitt 10 |
| K5 | Z427, beide | Belegstand kann aktualisiert werden. | „Für diese Fassung prüfte Claude im Kernel 497 Deklarationen an 219 nativen Ankerstellen. 113 waren axiomfrei, bei den übrigen traten nur propext, Quot.sound oder beide auf.“ Der Satz zum archivierten Lauf entfällt. |
| K6 | Z289, beide | Dots Hinweis zu G647 ist noch offen: Der Viererrahmen ist vorgegeben. | „auf einem **gegebenen orthonormalen Viererrahmen**“ / “on a **given orthonormal four-frame**” |

## 4. Übersetzung

| Nr. | Stelle | Deutsch | Englisch | Vorschlag |
|---|---|---|---|---|
| T1 | Z17 | „Darauf **bezieht sich** … (CNNA)“ | “This **is the meaning of** …” | EN: “This is what … refers to.” |
| T2 | Z84 | „höchstens bei derselben Schranke liegt“ | “every finite edge probe **is at most the same bound**” | EN: “every finite edge probe **has energy at most** the same bound” |
| T3 | Z427 | „am gebundenen Code **gelesen**“ | “**checked against** the pinned code” | EN: “**read** against the pinned code”. Mit K5 erledigt. |

Außerdem mischt das Englische britische und amerikanische Schreibung (“labelled”, “centre” neben “relabeling”). Eine wählen.

Alles Übrige entspricht sich in Voraussetzungen, Quantoren, Negationen, Vorzeichen, Richtung und Geltungsbereich.

## 5. Abgleich mit beiden Gutachten

**Aus meinem Review 5:** M1 bis M6 und T1 bis T5 sind richtig umgesetzt. „Ein Fundament“ steht vorn, die mathlib-Vergleiche sind gekennzeichnet, die Boxen und die Literatur sind da. Das Schema auf Seite 1 vermeidet die falsche Zuordnung zu Bottom, Middle, Top.

**Aus Dots Gutachten:** umgesetzt sind Verklebung als Listenenergie, eigener Quotient für die Skalareinbettung, Betrag √5, nichtleerer Weg, geordnete Bedingung, geodätischer Weg, eindeutige Zeitdichte, reeller Lesewert ℓ, feste Verzweigung beim starken Grenzwert, Voraussetzungen von ActiveWorld (Rest: K2), strikte Bereiche und die Übersetzungspunkte. Offen ist nur K6.

**Neue Box „Drei Räume, drei Summen“:** nachgerechnet, stimmt. Die Rechnung ist klassisch, die nativen Zeugen sind richtig verlinkt.

## 6. Reihenfolge

1. K1 bis K4.
2. E1, weil der Satz im Mittelpunkt steht und der Einwand sicher kommt.
3. K5, K6, T1 bis T3.
4. E2 nach Entscheidung von Antaris.

**Für Dot:** Die Ersatztexte und die Kurzform P_vx = D_{v,c}x + P_c(D_{v,d}x) sind von mir und brauchen Prüfung.
Kein neuer Changelist-Eintrag, kein Vollbau, keine Freigabe zur Veröffentlichung.
