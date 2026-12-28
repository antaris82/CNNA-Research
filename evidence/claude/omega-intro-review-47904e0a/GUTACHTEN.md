# Ω-Vorspann: unabhängiges Erstgutachten (Claude, 28.12.2026)

**Gegenstand:** `CNNA_Omega_Mathematischer_Kern.md` bei `47904e0a`, SHA-256 `8681dd7a…43a39e` (nachgerechnet), Forschungsstand `8114cd16`. Autor des Entwurfs ist ChatGPT. Dots Gutachten kannte ich beim Schreiben nicht.

## Ergebnis
Der mathematische Kern trägt. **Kein tragender Satz ist falsch.** Vier Aussagen sind zu weit oder am Zitat nicht belegt und sollten vor der Verdichtung geändert werden (E1 bis E4). Vier weitere brauchen nur eine Präzisierung (P1 bis P4).

| | Stelle | Urteil | Kern |
|---|---|---|---|
| E1 | Abschnitt 1, „für ein festes Achsenlabel a“ | zu weit | Fast alle späteren Sätze gelten im Bestand nur für a = 0. |
| E2 | Vorspann und Abschnitt 2, „zulässige Karte“ | zu weit | Zulässig heißt: verankert an einem Achsenknoten. |
| E3 | Abschnitt 2, E_A(g) = ⟨g, Λ_A g⟩ | am Zitat unbelegt, aber richtig | Nur auf Kartenebene vorhanden, global hier nachgewiesen. |
| E4 | Vorspann, „dasselbe Grenzpotential“ | missverständlich | Der Grenzwert ist das vorgegebene Potential selbst. |
| P1 | Abschnitt 2, Leitwerte | gedeckt, Voraussetzung unnötig stark | Richtungstreue Symmetrien genügen, die Grenze gehört dazu. |
| P2 | Abschnitt 3, cofinite Antwort | gedeckt, Zitat fehlt | Minimum und Eindeutigkeit stehen in G233. |
| P3 | Abschnitt 2, unendliche Flüsse | Zitat zu schwach | Satz mit Voraussetzung, Zeuge steht ab Zeile 83. |
| P4 | Dörfler und Bullo, „Lemma 5“ | Nummer unsicher | Im arXiv-PDF heißt die Aussage Lemma 3.3. |

## Was ich ausgeführt habe
- **Quellenlektüre:** alle 34 im Entwurf verlinkten Lean-Stellen samt Definitionen.
- **Eigener Lean-Lauf** (4.35.0, Quellen gleich `8114cd16`): 44 Sätze mit vollständiger Aussage und Axiomen ausgegeben (`Cited.lean`, `cited.log`). Nur `propext` und `Quot.sound`, drei ohne Axiom. LPO, `SequenceLifting` und `ChoiceNN` treten nur als ausdrückliche Voraussetzung oder Folgerung auf.
- **Eigene Prüflemmas:** `Check.lean`, `Quad.lean`. Keine Kandidaten.
- **Exakte Rechnung:** `intro_checks.py`.
- **Nicht getan:** kein globaler Bau, kein neuer Export. Die drei Literaturquellen habe ich nur über Suchergebnisse abgeglichen, nicht im Volltext gelesen.

## Einwände mit Ersatzfassung

**E1. Das Achsenlabel ist nicht harmlos.** Allgemein in a bewiesen sind Vorgänger, Kinder, Höhe, Translation, Wurzellosigkeit und Kreisfreiheit. Zusammenhang, gemeinsamer Vorfahre, Schnittüberdeckung, Enden, Response, Elimination, Vervollständigung und LPO-Satz sind für `OmegaNode TreeN.zero` formuliert.
Man kann auch nicht „ohne Einschränkung a = 0“ sagen: Für a ≠ b gibt es keine Abbildung Ω_a → Ω_b, die alle Kindoperationen erhält (`axis_label_visible`). Weit in der Vergangenheit ist jeder Knoten von Ω_a das a-te Kind. Ebenso bildet jede labeltreue Selbstabbildung die Achse auf die Achse ab (`labelled_axis_fixed`). Der beschriftete Baum ist also nicht homogen.
*Ersatz:* „Wir setzen a = 0. Die Beschriftung zeichnet damit eine Achse aus. Als **unbeschrifteter** gerichteter Baum ist Ω dagegen durch zwei Angaben bis auf Isomorphie bestimmt: Er ist zusammenhängend, und jeder Knoten hat genau einen Vorgänger und abzählbar unendlich viele Kinder.“
Beweis dieser Eindeutigkeit (eigene Herleitung, nicht in Lean): Wähle in beiden Bäumen einen Knoten und bilde die Vorgängerketten aufeinander ab. An jedem Knoten bleiben abzählbar unendlich viele Kinder übrig, deren Teilbäume man rekursiv zuordnet. Wegen des Zusammenhangs wird jeder Knoten erreicht.

**E2. Karten.** `OmegaFiniteResponseChart b axis` hat als Ursprung einen Achsenknoten, dazu eine Verzweigungszahl b und endlich viele Adressen. `omegaFiniteDtNEntry_chart_independent` vergleicht zwei solche Karten mit denselben tatsächlichen Anschlüssen. Karten mit beliebigem Ursprung sind damit nicht erfasst.
*Ersatz:* „Die Antwort ist auf Ω definiert, ohne Karte. Jede an einem Achsenknoten verankerte endliche Karte, die genau die Anschlüsse A enthält, berechnet dieselben Matrixeinträge. Zu jedem endlichen nichtleeren A gibt es eine solche Karte.“

**E3. Energieformel.** Im Bestand steht sie auf Kartenebene (`omegaChartHull_energy_eq_dtn`, G0j3:212), an der zitierten Stelle aber nicht. Die globale Fassung habe ich aus dem Bestand abgeleitet: `energy_eq_current_pairing`, E = Σ_{x∈A} g(x)·A(x), nur `propext` und `Quot.sound`. Das Lemma kann als kleine Ergänzung dienen. Dann bin ich Autor und nicht Prüfer.
*Dazu:* „Randstrom“ bitte festlegen als Strom **vom Anschluss in das Netz**.

**E4. Grenzpotential.** Bei kofinaler Ausschöpfung ist der Grenzwert g − g(p), also das eingegebene Datum bis auf die Eichung (`omegaSolvedTerminalTrackedLimit_cofinal_eq_data`). „Dasselbe Grenzpotential“ klingt nach einem neuen Objekt.
*Ersatz:* „Erschöpfen zwei wachsende Anschlussfamilien Ω und haben ihre Antwortenergien zu einem festen Potential g jeweils einen Cauchy-Modulus, so gewinnen beide g bis auf die Eichung zurück und liefern dieselbe Energie, nämlich die kleinste obere Schranke der endlichen Energiesummen von g.“

## Präzisierungen

**P1. Leitwerte.** Die Herleitung stimmt, verlangt aber mehr als nötig. Schon die **richtungserhaltenden** Automorphismen des unbeschrifteten Baums sind kantentransitiv (gleiche Konstruktion wie in E1, eine Kante ist durch ihren Kindknoten bestimmt). Die Konstanz folgt also auch dann, wenn man die Richtung achtet.
Die Grenze sollte dabeistehen: Verlangt man die Invarianz nur bis auf einen gemeinsamen Faktor, bleibt unter richtungstreuen Symmetrien die Familie c_e = λ^Höhe übrig. Eine Höhenverschiebung multipliziert dann alle Leitwerte mit λ und lässt die Minimierer verträglich. Die Antwort auf denselben Anschlüssen ist aber eine andere (Gegenprobe mit λ = 2 und 1/3). Unter **allen** Automorphismen verschwindet diese Freiheit: Benachbarte Kanten lassen sich vertauschen, der Faktor hat Quadrat 1.
*Ersatz:* „Verlangt man genaue Invarianz unter den richtungserhaltenden Symmetrien, sind alle Leitwerte gleich.“ Statt „knotennah“ besser „kantenlokal“.

**P2. Cofinite Antwort.** Für „die cofinite Antwort“ fehlen Existenz und Eindeutigkeit des Minimums: `omegaCofiniteSibling_global_minimum` (G233:81) und `omegaCofiniteSibling_minimizer_unique` (G233:100). Der Grenzsatz verlangt mindestens ein Ausnahmekind und eine duplikatfreie Ausnahmeliste.

**P3. Unendliche Flüsse.** `omega_unit_outFlux_not_finite` setzt ein passendes U voraus. Der Zeuge ist `omegaLayerVoltage_not_finite` (G0aFiniteFluxGate:83).

**P4. Literatur.** Die Quotienteneigenschaft der iterierten Kron-Reduktion erscheint im arXiv-PDF 1102.2950 als Lemma 3.3. Bitte Version und Nummer angleichen. Kigami (JFA 128, 1995, DOI passt) sowie Jorgensen und Pearse (CAOT 4, 2010, 975–1013, frei und verdrahtet) passen bibliographisch.

## Satz für Satz
g = gedeckt, h = eigene Herleitung im Entwurf und von mir nachgerechnet, z = zu weit, u = am Zitat unbelegt. Alle Namen in `LocalStar.Rootless`, außer `TreeR.*`.

### Vorspann
| Aussage | Urteil | Beleg und tatsächliche Voraussetzung |
|---|---|---|
| Ein Vorgänger, je natürlicher Zahl genau ein Kind | g, a beliebig | `omega_child_edge_unique` (PrimitiveOmegaCore:1183), `omega_children_label_injective` (H0CommonPast:37) |
| Höhe steigt um eins, reicht über ganz ℤ | g, a beliebig | `omegaHeight_step` (1192); Surjektivität unmittelbar über die Achse |
| Zusammenhängend, ohne Wurzel | g | `omega_primitive_connected` (1177, a = 0), `omega_no_root_vertex` (H0CommonPast:30, a beliebig) |
| Beliebiger Knoten als Ursprung eines Ausschnitts | g für Teilbäume, z für Karten | siehe E2 |
| Endlich viele Vorgaben, Antwort als globales Minimum | nur mit Zusatz | A **nichtleer**, Werte **rational**: `omegaFiniteFreeResponse_exists`, `_unique` (G0j13:14, 43) |
| DtN-Darstellung | g | `omegaFiniteTerminalFlux_matrix_iff` (G0j20:182) |
| Gleiche Antwort in jeder zulässigen Karte | z | E2; `omegaFiniteDtNEntry_chart_independent` (G0j19:125) |
| Anschlüsse hinzunehmen und wieder freigeben | g | `omegaFiniteEliminatedEnergy_iff` (G0j21:131); A nichtleer, A ⊆ B endlich |
| Angeben, wann aufgelegte Werte das Minimum ändern | g | `omegaNestedPinnedFreeEnergy_eq_iff_harmonicTrace` (G0j25:39) |
| Zwei Familien, gleicher Energiegrenzwert, gleiches Potential | g, Wortlaut E4 | G201:125, G209:56; beide verschachtelt, kofinal, **je ein** Modulus, festes rationales g |

### Abschnitt 1
| Aussage | Urteil | Beleg |
|---|---|---|
| Definition Ω_a, p und s_c | g | PrimitiveOmegaCore:823 ff.; `omegaParent_step` (990), `omegaStep_parent` (1013) |
| Gemeinsamer Vorfahre jeder endlichen Menge | g, nur a = 0 | `omega_finite_common_ancestor` (1594), sogar auf der Achse |
| Kreisfreiheit | g | `omega_no_primitive_cycle` (1349). Bewiesen ist: Jede Kante ist eine Brücke. Das ist gleichwertig. |
| Translationen erhalten Kindoperationen | g | `omegaTranslate_step` (G0d:13) |
| Eine rückwärtige Endklasse, verschieden von allen vorwärtigen | g, nur a = 0 | `omegaCanonicalBackwardEnd_eq`, `_ne_forward` (H1e7e:9, 32). Der Link zeigt auf die Definition, Zeile 6. |
| Pfeilumkehr erhält die Struktur nicht | h | Eingangsgrad 1, Ausgangsgrad unendlich |
| Ohne Richtung und Labels: Vorgängerkante mit Kindkante vertauschbar | h | Beide Komponenten sind abzählbar verzweigte Wurzelbäume; stimmt |
| Schnitte überdecken Knoten und Kanten, jeder Schnitt ist echt | g | `omega_vertex_union` (1032), `omega_edge_union` (1060), `finiteSlice_not_all` (G0k:79) |
| Schnitt „kann“ die ganze Achse enthalten | g, zu schwach | Er enthält sie für b > 0 **immer** (`slice_has_axis`) |

### Abschnitt 2
| Aussage | Urteil | Beleg |
|---|---|---|
| Kantenenergie, Schrankenbegriff | g | G0b:12–20, 70 |
| Einheitsleitwerte aus Invarianz | h | siehe P1 |
| Minimum und Potential existieren und sind eindeutig | g | A nichtleer, Werte in ℚ⋆ |
| E_A(g) = ⟨g, Λ_A g⟩ | u, richtig | E3 |
| Einträge kartenunabhängig | g mit E2 | G0j19:125; nur der Zeilenindex muss Anschluss sein |

### Abschnitt 3
| Aussage | Urteil | Beleg |
|---|---|---|
| Gerahmte Formel samt Beweis | g | G0j21:131. Der Zweizeiler ist vollständig. |
| Schur-Elimination, kein Matrixblock | g | `omegaFiniteDtNEntry_nested_schur_exists` (G0j22:197); schrittweise in gemeinsamer Karte |
| Hülle genügt, außen keine Differenzen | g | G53:26, 36, 63. Für einen Anker in A ist das die geodätische Hülle (G50:75). Die Kartenhülle in G0j24 ist im Kartenursprung verankert und kann größer sein. |
| Außenkomponente hängt an genau einem Hüllenknoten | h | richtig, die Hülle ist zusammenhängend |
| Gleichheit genau bei h = u_A auf B, sonst größer | g | G0j25:39 mit `omegaFiniteFreeEnergy_nested_lower` (G0j21:38) |
| Energiesprung ist Energie der Differenz | g | `omegaFiniteFreeResponse_nested_exact_gap` (G0j29:199) |
| Dreistern 1/2 und 2/3 | h | nachgerechnet; Sprung 1/6 gleich der Energie der Differenz |
| Cofinite Vorgabe erzwingt den Knotenwert | g | G230:47; braucht eine globale rationale Energieschranke |
| Konvergenz im Sternfall | g | G240:333; P2. Schranke gleichmäßig über alle endlichen Kantenlisten |
| Volle Schicht, verschiedene Fortsetzungen | g | G235:128; Energie höchstens 1, jede Tiefe |
| Kein Widerspruch zum eindeutigen Minimum | h | Die Nullspur hat Minimum 0, also nur die Nullfortsetzung |
| Abstand aus Green-Werten | g | G212:41; fester Bezugsknoten, drei Green-Werte |

### Abschnitt 4
| Aussage | Urteil | Beleg |
|---|---|---|
| ℝ importiert Ω nicht | g | Importabschluss berechnet: kein `GlobalOmega`-Modul. Umgekehrt braucht Ω weder ℚ noch ℝ. |
| Türme konvergieren, sonst Hebung und `ChoiceNN` | g | `TreeR.tower_limit` (CompletenessScope:271), `complete_of_lifting` (299), `complete_of_lifting_choice` (315) |
| E_m − E_n = ℰ(u_m − u_n) | g | `omegaChain_nested_exact_gap` (G0j30:19); beide Stufen mit **demselben** Datum |
| Modulus der Energie kontrolliert die Potentiale | g | G0j30:50 ff. |
| Grenzpotential g − g(p), gemeinsame Energie | g | G201:103, 125; G209:56. Aus Modulus und Kofinalität folgt schon, dass g beschränkte Energie hat (G201:147). |
| Exakte Stabilisierung | g | G192:8; g mit endlichem Gradiententräger |
| Modulus für alle Daten ergibt LPO | g | G223:179; Daten mit beschränkter Energie, **eine** ausdrückliche Kette |
| Null oder apart gleichwertig zu LPO | g | `TreeR.zeroOrApart_iff_lpo` (ApartnessStrength:369) |
| LPO ist keine Voraussetzung | g | Axiomausgabe |

**Übergänge zwischen den Trägern:** Ich habe keinen stillschweigenden Wechsel gefunden. Vorgaben, endliche Antworten und E_m − E_n sind rational. Erst der Grenzwert liegt in `TreeR`. Ein Satz dazu im Vorspann würde helfen.

**Katalog:** Von den 44 geprüften Sätzen haben 13 einen eigenen Kataloganker. Es fehlen gerade die tragenden: Existenz und Eindeutigkeit, Kartenunabhängigkeit, Elimination, Grenzwertsätze. Vor dem gemeinsamen Vorspann sollten sie Anker bekommen.

## Vorschlag für die verdichtete Fassung
**Definition 1.** Ω = ℤ ⊔ (ℤ × ℕ_{>0} × List ℕ) mit Vorgänger p und Kindern s_c (c ∈ ℕ).

**Satz 1.** Ω ist zusammenhängend, kreisfrei und ohne Wurzel. Jeder Knoten hat genau einen Vorgänger und zu jedem c ∈ ℕ genau ein Kind. Als unbeschrifteter gerichteter Baum ist Ω dadurch bis auf Isomorphie bestimmt.

**Definition 2.** ℰ(u) ≤ M heißt: Σ_F (u(x) − u(y))² ≤ M für jede endliche Kantenmenge F. Für endliches A ≠ ∅ und g : A → ℚ sei E_A(g) das kleinste M, zu dem es u mit u|_A = g und ℰ(u) ≤ M gibt.

**Satz 2.** E_A(g) und der Minimierer u_A existieren und sind eindeutig. Außerhalb der Hülle von A ist u_A auf jeder Komponente konstant. Es gilt E_A(g) = ⟨g, Λ_A g⟩.
*Beweis.* Ersetzt man eine Fortsetzung außerhalb der Hülle durch ihre Werte am Ansatzknoten, bleibt genau die Energie auf der Hülle übrig, also höchstens die ursprüngliche. Übrig bleibt ein endliches, positiv definites Problem, weil A ≠ ∅ ist.

**Satz 3.** Sei A ⊆ B endlich, A ≠ ∅ und h|_A = g. Dann ist E_B(h) = E_A(g) + ℰ(u_B − u_A). Insbesondere ist E_A(g) das Minimum von E_B(h) über alle solchen h, angenommen genau bei h = u_A|_B.
*Beweis.* w = u_B − u_A verschwindet auf A. Weil u_A minimal ist, ist die gemischte Energie von u_A und w gleich null.

**Satz 4.** Sei g : Ω → ℚ, A_n wachsend mit Vereinigung Ω, und E_{A_n}(g) habe einen Cauchy-Modulus. Dann konvergiert u_{A_n} nach Eichung gegen g, und die Energien konvergieren gegen die kleinste obere Schranke der endlichen Energiesummen von g.

**Satz 5.** Hat für eine bestimmte solche Folge **jedes** g beschränkter Energie einen Modulus, so gilt LPO.

**Festlegungen.** Gewählt sind die Richtung (ein Vorgänger, unendlich viele Kinder), die quadratische kantenlokale Energie und gleiche Leitwerte. Die Beschriftung und die Karte gehen in E_A nicht ein.

Satz 3 fasst Elimination, Gleichheitskriterium und Energiesprung in einer Formel zusammen. Das spart im Entwurf fast eine Seite. Belege: Satz 1 Lean, letzter Teil Herleitung. Satz 2 G0j13, G53, letzte Formel `Quad.lean`. Satz 3 G0j29, G0j21, G0j25. Satz 4 G201, G209. Satz 5 G223.

## Rolle
Die Ersatzfassungen und die beiden Prüflemma-Dateien stammen von mir. Was davon übernommen wird, muss Dot prüfen und nicht ich.
