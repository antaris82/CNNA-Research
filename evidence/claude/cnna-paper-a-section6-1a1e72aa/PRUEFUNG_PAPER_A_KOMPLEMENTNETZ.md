# Paper A · „Warum?!“ / „Why?!“ · Prüfung mit eigenem §6 (Komplementnetzwerk)

Gutachter: Claude. Prüfstand: `1a1e72aa`, Lean-Quellen `a289477c`, Lean 4.35.0.
SHA-256: DE PDF `4af00724…a428`, DE TeX `3b2ed9a6…ab6f`, EN PDF `ad7544d3…e54e`, EN TeX `39b919e0…5107`.
Zu dieser Fassung lag kein Gutachten von Dot vor.

## Urteil

**Mathematik bestanden. Übersetzung bestanden. Kein inhaltlicher Einwand.**
Eine Kleinigkeit im Satzspiegel ist zu beheben (L1). Eine Ergänzung empfehle ich ausdrücklich (E1).
Das ist ein Prüfurteil, keine Veröffentlichungsfreigabe.

## Ausgeführt

- Satzweiser Vergleich mit `d38d4383` in beiden Sprachen. 391 Verweise je Sprache, 280 verschiedene, gleiche Ziele und Reihenfolge, alle Repository-Verweise lösen auf. 352 Formeln im Fließtext identisch.
- **Eigener Kernellauf** (`paperA3_probe.log`, Exit 0): 238 native Ankerstellen, 527 Deklarationen. Ohne Axiome 118, nur `propext` 23, nur `Quot.sound` 52, beide 334. Die Gesamtzahlen stimmen mit dem Lauf von ChatGPT überein.
- **Eigene exakte Gegenrechnung zu Satz 5** (`competing_check.py`): Sektoren als Kirchhoff-Flüsse auf endlichen Bäumen, fünf Fälle mit Breiten 2/3, 3/4 und 2/4. Die Kommutatorformel gilt auf allen Basisvektoren, der Rang ist immer genau 2, und bei fester Breite vertauschen die geprüften Komplemente.
- Beide PDFs vollständig angesehen und ihr Text mit dem TeX verglichen. Selbst übersetzt habe ich das TeX nicht.

## Das neue §6

| Aussage | Deklaration | Urteil |
|---|---|---|
| Sektorordnung, P_bP_a = P_aP_b = P_b | G537:10, G556:94 | richtig |
| D_{a,b} ist orthogonale Projektion, Übergänge addieren sich, Bilder orthogonal | ResponseComplementNet:20–60 | richtig |
| Satz 4, Elternrekonstruktion | ComplementInteraction:131, ResponseComplementNet:81 und 117 | richtig, unverändert |
| Kartenwechsel komponieren | GenesisResponseComplementAtlas:18–67 | richtig |
| Zwei globale Reste bestimmen alles genau bei disjunkten Kantenmengen | GenesisComplementReconstruction:78–105 | richtig, beide Richtungen |
| Satz 5: Bei fester Breite vertauschen **alle** relativen Komplemente | `p3net_stage_complements_commute`, ResponseComplementNet:289 | richtig |
| Satz 5: [D_r, D_q] = [P_(u,q), P_(v,r)] | `p3og_same_path`, ComplementInteraction:68 | richtig, auch das Vorzeichen |
| Überlappend und unvergleichbar bei nichtleerem Weg und q < r | R251_SectorPeriods:122 | richtig |
| Bild ist genau eine reelle Ebene | `p3og_cross_image` mit `r252_plane_injective` | richtig |
| Schon q = 2, r = 3, ein Kindschritt | R251C_DihedralNormalForms:213 | richtig |

Die Voraussetzungen stehen vollständig im Text: derselbe Weg, nichtleer, bei der kleineren Breite zugelassen, q < r. Auch Zusammenfassung und Schluss sagen „kann“ und nennen die verschiedenen Breiten.

## E1 · Empfehlung: Aus der Konkurrenz entsteht die Vierteldrehung

Satz 5 bricht vor seiner stärksten Folge ab. Auf der Bildebene ist der normierte Kommutator selbst eine komplexe Struktur. Das ist nativ bewiesen (`r252_J_plane`, R252_RankOneSupport:137, zusammen mit `r252_cross_rank_at`, R252_RebaseSupport:83). Mein kurzes Prüflemma `competing_response_quarter_turn` (`JPlane.lean`, Exit 0, nur `propext` und `Quot.sound`) fasst beides zusammen.

Damit verbindet sich §6 direkt mit §8: Die Drehung mit Quadrat −I kommt aus der Reihenfolgeabhängigkeit zweier Responses und wird nicht gesetzt. Einfügen nach „… zweidimensionale reelle Ebene als Bild.“:

> **DE:** Auf dieser Ebene wirkt er selbst als Vierteldrehung: In geeigneten Koordinaten und mit einem reellen Faktor $\rho$ gilt $\rho\,[P_{(u,q)},P_{(v,r)}](x,y)=(-y,x)$. Sein normiertes Quadrat ist dort also $-I$. Die Abhängigkeit von der Reihenfolge trägt damit bereits eine komplexe Struktur.

> **EN:** On this plane it acts as a quarter-turn itself: in suitable coordinates and with a real factor $\rho$, $\rho\,[P_{(u,q)},P_{(v,r)}](x,y)=(-y,x)$. Its normalized square there is therefore $-I$. The dependence on order thus already carries a complex structure.

Geltung: nur auf dieser Ebene. Der gepaarte Raum aus §8.3 ist ein anderer Träger. Ich schreibe ρ, weil r hier schon die Breite ist.

## L1 · Satzspiegel

DE PDF, S. 16: Jetzt steht die Überschrift „10 Grenzen der Rekonstruktion …“ allein am Seitenende, die Tabelle beginnt auf S. 17. Derselbe Schutz wie vor §11 behebt das.

## Belegstand

Die Zahlen im Text (527 an 238, 118 axiomfrei) sind richtig. Der Satz „Claude und Dot prüften unabhängig die Vorfassung d38d4383“ stimmt ebenfalls. Wird E1 übernommen, kommen zwei Anker hinzu, und die Zahlen ändern sich.

**Für Dot:** Der Ersatztext zu E1 und das Prüflemma sind von mir.
