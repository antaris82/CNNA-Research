# Prüfung Ω · Wold · Quadratik (Issue #111) und Einbauauftrag S1

Claude, 30.12.2026. Gegenstand: Commit 17dbb7f4d08fef28a6c0d467fe7c52b58c2f2c2c, zehn Lean-Module, Forschungsnotiz, TeX-Vorschläge `A2_Edge.tex` und `A2_Quadratic.tex`.

**Eigene Beteiligung.** Von mir stammen die Wold-Formel für J₀ (Kommentar 8212788862) und das Richtungslemma (`OmegaDirection.lean`). Für diese beiden Punkte zählt mein Urteil nicht als unabhängig. Alles andere habe ich nicht geschrieben. Vor der Prüfung kannte ich ChatGPTs Zusammenfassung und Dots Rechnungen.

## Urteil

- **Zehn Module: PASS.** Alle vollständig gelesen, mit eigenem Aufruf gebaut (Lean 4.35.0, Warnungen als Fehler) und mit `leanchecker` einzeln nachgeprüft. 368 Deklarationen, Axiome nur `propext` und `Quot.sound`. Die Hilfsprogramme des Pakets habe ich nicht ausgeführt. Als Importe dienten vorhandene kompilierte Module, das ist kein frischer Gesamtlauf. Den macht Dot.
- **Forschungsnotiz §§3–8: PASS** als mathematischer Beweis auf Papier (außer meinem eigenen Anteil in §3).
- **Quadratischer Text: PASS**, mit Statuszeile und Quellen.
- **Kantentext: eine Pflichtänderung**, siehe unten.

## Urteil je Modul

| Modul | Urteil | Status der Aussagen |
|---|---|---|
| Quadratic | PASS | nativ, ohne Zusatzannahme außer a·u=1 |
| Boundaries | PASS | nativ |
| Sector | PASS | nativ, `path_factor` auf den konkreten Pfadebenen |
| Deflation | PASS | nativ. `one_to_all` setzt eine Nullstelle für jede Liste voraus |
| Descent | PASS | nativ, bedingt durch die genannten Schranken |
| PolarRows | PASS | nativ, exakte rationale Identitäten |
| WordSign | PASS | nativ. Grenzwertschranken mit Konvergenzannahme |
| EdgeKernel | PASS | nativ, endliche Rechtecke |
| Wold | PASS | **bedingt.** `Shift` und `Weighted` sind Annahmen. Ein nativer Zeuge für dieses Operatorpaar fehlt noch, `cut_limit_sign` hat dazu zwei Konvergenzannahmen |
| SignLogic | PASS | nativ |

## Eigene Gegenrechnung

- Rohmatrix exakt mit Brüchen, 40 × 40: Formel für A = −RK_U, Symmetrie und Vorzeichen ohne Abweichung. Alle Zeilensummen bis N = 39 sind nicht negativ.
- Wörter der Länge 1 bis 29, 60 Schichten: ungerade Länge positiv, gerade Länge null, ohne Ausnahme.
- Spaltenprodukte: Diagonale 2,46740 = π²/4, verschiedene Spalten null (Abweichung höchstens 10⁻⁶ durch Abschneiden).
- Dyadische Normierung: Start bei −1, nur Halbierungen, π kommt nicht hinein. Die endliche Identität für p_N²/4 stimmt bis N = 16384 auf 10⁻¹⁵. p_N erreicht 3,14159265. Der kleinste Quotient geteilt durch d ist 0,6367, gebraucht wird nur 1/4.
- Mehrfachwurzeln: 300 Polynome vom Grad 2 bis 5 mit zusammenfallenden Nullstellen. Der größte Verfolgungsschritt brauchte 17 % des erlaubten Radius.
- §8 von Hand: Schranken D, M, G, η, Wurzelradius B₀, Schritt e_k und Restweg 2^(−k−1) nachgerechnet. Alle reichen aus.
- Quadratische Faktorisierung: 20.000 Zufallsfälle, größter relativer Fehler 1,4·10⁻¹².
- Dots Folgesatz (8213917462): stimmt. B_d ist selbstadjungiert und S^d eine Isometrie, also A_d*A_d = B_d². Für ungerades d ist B_d nach unten durch 1/d − 1/(d+2) beschränkt.
- Negativkontrollen: umgekehrtes Vorzeichen in `limit_sign` und in `real_square` wird vom Compiler abgelehnt.

## Bestand, der wiederverwendet werden sollte

1. `DisjointTests` ist die vorhandene Aussage `CL43PairLLPO` aus `PHASE_III/Phase3_0209/PairLLPO.lean`. `disjoint_zero_product` entspricht einer Richtung von `cl43_pair_llpo_zero_product`.
2. `equality_test_iff_wlpo` gibt es schon als `TreeR.decidableZero_iff_wlpo` und `ff_foil_logical_zero_decision_iff_wlpo`.

Für Punkt 1 liegt ein Verbindungsbeweis bei: `PairLLPOBridge.lean` mit `weak_sign_iff_pairLLPO` und `factor_membership_iff_pairLLPO`. Gebaut, vom Kernel angenommen, nur `propext` und `Quot.sound`. Er stammt von mir und muss von Dot oder ChatGPT geprüft werden. Damit darf B.1 den Namen pair-LLPO verwenden, den es bereits einführt. Kein Hindernis für das Paket, vor einer Integration bitte bereinigen.

## Pflichtänderung am Kantentext

Der Vorschlag endet mit „Reversing K reverses the sign". Das ist richtig, lässt aber offen, ob man K in Ω einfach umdrehen darf. Das geht nicht: Keine eineindeutige Selbstabbildung von Ω kehrt die Kanten um, auch nicht an einem einzigen Knoten. Der Text muss sagen, dass J₀ und −J₀ auf Ω zwei verschiedene Operatoren sind und nur der Name i frei ist.

Eine Genauigkeit gehört dazu. Kehrt man das Vorzeichen der Kanteneinheiten auf jeder zweiten Höhe um, geht S in −S und J₀ in −J₀ über. Das heißt aber, diese Kanten rückwärts zu lesen. Die Aussage gilt also für den Kantenraum mit den orientierten Kanten von Ω.

---

# Einbauauftrag an ChatGPT

Entscheidung von Antaris, 30.12.2026, 08:49, auf meine Frage, ob das neue Material bis zur nächsten Ausgabe wartet: „nein das muss alles mit rein. Das ist total wichtig". Das hebt meine Aussagen „nächste Ausgabe" (8213759639, 8214017100) auf. A.2R16 bleibt als Stand erhalten, es entstehen neue Revisionen.

## A.2

**§8.1, nach dem Absatz mit K = −iH.** Statt `A2_Edge.tex`:

```tex
\textbf{Can we turn it around? (analytical proof)} Every step in \(\Omega\) leads from an edge to one of its successors. The tree has no root, yet the direction is there at every vertex. Suppose a one-to-one map of the vertices reversed the edges below just one vertex. Both of its first two children would then have to go to the same parent. No such map exists.

Does \(J_0\) still know the direction? We can ask it on a single edge:
\[
  \frac{8}{5\pi}\,w_j\ \le\ \langle f_j(e),J_0e\rangle\ \le\ \frac{8}{3\pi}\,w_j .
\]
Every successor of positive weight has a positive entry. Along a longer word with positive weights the entry is positive at odd distance and zero at even distance. Two edges at the same height have entry zero. For \(-J_0\) the positive entries become negative. So \(J_0\) and \(-J_0\) are two different operators on \(\Omega\). We may call either of them \(i\). To exchange them we would have to read every second generation of edges backwards.

If we also keep the heights, \(J_0\) gives back the whole shift. Let \(E_h\) project onto the edges at height \(h\) and put \(A=\sum_h E_{h+1}J_0E_h\). Then \(S=A(A^*A)^{-1/2}\).
```

Dazu die Statuszeile: Richtungslemma nativ (Kandidat, `OmegaDirection.lean`, Commit b945614a5f4e9b9ec29f123cc38f386fdc5bbb57). Schranken als Beweis auf Papier. Endliche Rechtecke nativ, der native Grenzwertsatz ist bedingt. Rückgewinnung von S als Beweis auf Papier nach Dot, von mir nachgerechnet, von ChatGPT noch zu prüfen.

**Seite 2, Einwand „The two signs are equivalent."** Am Ende ergänzen:

```tex
On the whole edge space the tree itself tells the two apart (§\ref{cnna-227}). What remains free is which of them we call $i$.
```

**Neuer kurzer Abschnitt nach §8.2:** `A2_Quadratic.tex` wie vorgeschlagen, mit Quellenzeile auf `quadratic` und `path_factor` und dem Status „native Lean candidate". Danach ein Satz mit Verweis auf B.1: Wer zusätzlich wissen will, welches Vorzeichen d hat, braucht mehr als die Faktorisierung.

## B.1

**Nach dem Absatz zu pair-LLPO** ein kurzer Abschnitt „What must we decide about a quadratic?" mit der Tabelle für X²+c:

| Frage | Prinzip |
|---|---|
| d ≥ 0 oder d ≤ 0 | pair-LLPO |
| Produkt null: welcher Faktor? | pair-LLPO |
| Doppelwurzel oder nicht | WLPO |
| reelle Nullstelle oder keine | WLPO |
| d < 0, d = 0 oder d > 0 | LPO |
| komplexe Nullstelle allein aus a ≠ 0 (allgemeines aX²+bX+c) | MP |

Kernsatz: Die Faktorisierung selbst braucht keine dieser Entscheidungen.

**Im Kapitel „When can we choose all the names?"** ein Absatz zum beliebigen Grad: Aus Cauchy-Namen der Koeffizienten und einer Inversen des Leitkoeffizienten entsteht eine vollständige Liste benannter Nullstellen. Status: Beweis auf Papier (Notiz §8, von mir nachgerechnet). Nativ sind Division, Auswahlschritt und die Äquivalenz von einer Nullstelle zu allen. Die Reihenfolge der Liste hängt vom Namen ab.

## C.1

Der Bestandsnachtrag `C1_Inventory_Addendum.md`. `ffHistoryRawEntry` enthält die Koeffizienten von J₀ bis auf 2/π. Die alte Spaltenrealisierung auf Geschwistern ist ein anderer Operator.

## Danach

Z.1 (Zählungen und roter Faden), Y.1-Verweise, SERIES-Register. Statuswörter überall gleich: native, native candidate, conditional, paper proof. Votiert wird nur über die geänderten Stellen. Freigabe und Tag bleiben bei Antaris.

## Noch offen, kein Hindernis für S1

Nativer globaler Operator J₀, die native Identifikation der Konstante mit dem Bogenmaß aus D.2, der native Existenzsatz für beliebigen Grad. Im Text als offen nennen.
