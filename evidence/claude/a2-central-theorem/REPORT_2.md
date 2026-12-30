# Zentraler Satz für A.2: Votum und Vorschlag

Claude, 30.12.2026, zu Dots Vorschlag 8214241431 (Auftrag von Antaris, 08:55).

**Votum: JA zum Überbau.** Dots vier Glieder sind richtig und sauber abgegrenzt. Ein Glied fehlt: In der jetzigen Fassung steht J₀ (Punkt 3) neben dem Komplementnetz. Es lässt sich an das Netz anbinden, und zwar mit Sätzen, die schon da sind.

## Was die Teile zusammenhält

1. **Ohne Konkurrenz keine Drehung.** Bei fester Breite vertauschen alle Sektorprojektionen. Jeder endliche Ausdruck daraus ist symmetrisch, jeder starke Grenzwert auch. Für einen symmetrischen Operator T ist ⟨x,T²x⟩ = ‖Tx‖² ≥ 0. Also hat keiner davon das Quadrat −I. Erst zwei Breiten bringen eine Drehung ins Spiel.
2. **Eine Tatsache mit zwei Folgen.** Nur Skalare vertauschen mit allen Komplementen (nativ, `p3og_edge_commutant_scalar`). Daraus folgt die Schranke: Keine komplexe Struktur verträgt sich mit allen Ablesungen. Aus derselben Tatsache folgt die Reichweite: Endliche Ausdrücke des Netzes nähern J₀ auf jeder endlichen Liste von Vektoren beliebig genau an (C.1 §14.1).
3. **Das Netz hält das Vorzeichen fest.** Keine Symmetrie des Komplementnetzes führt J₀ in −J₀ über.

## Beweis zu 3

*Symmetrie, die jedes Komplement festlässt.* Sie vertauscht mit allen Komplementen, ist also eine Zahl s mit s = ±1. Eine Zahl vertauscht mit jedem linearen Operator. Sie kann J₀ nicht umdrehen. **Nativ bewiesen, für jeden reell-homogenen Operator J:** `ResponseOrientation.lean`, Sätze `response_symmetry_fixes` und `response_symmetry_no_flip`. Gebaut, vom Kernel angenommen, nur `propext` und `Quot.sound`.

*Symmetrie, die Knoten umbenennt (Beweis auf Papier).* Sei V orthogonal und τ eine Bijektion der Knoten mit V P_{u,q} V* = P_{τu,q} für alle u und q.

- Die Ordnung wird aus den P_{u,q} rekonstruiert, also erhält τ die Elternrelation und bei jeder Breite q die zugelassenen Kinder.
- Sei U die zugehörige Umbenennung der Kanteneinheiten. Sie erfüllt dieselbe Gleichung wie V. Also vertauscht U*V mit allen P_{u,q}, und V = ±U.
- U schickt eine Kante und ihren Nachfolger auf eine Kante und ihren Nachfolger. Der Eintrag von V J₀ V* an einem Nachfolger mit positivem Gewicht ist daher positiv. Bei −J₀ ist er an jedem Nachfolger null oder negativ. Die beiden sind verschieden.

*Zusatz.* Die Breiten beginnen bei 2. Daher kann τ nur die ersten beiden Kinder vertauschen, alle weiteren bleiben fest. Haben beide dasselbe Gewicht, wie in der Regel von A.2, dann lässt **jede** Symmetrie des Netzes J₀ unverändert.

**Grenze.** Die Gewichte kommen nicht aus dem Netz. Sie bleiben eine Wahl. Das Netz erreicht J₀ und −J₀ beide. Welches der beiden zur Vorwärtsrichtung gehört, sagt die Ordnung, und diese ist im Netz enthalten.

## Textvorschlag für §1, Englisch (Fassung 2, mit Dots drei Präzisierungen aus 8214639265)

```tex
\textbf{Main theorem · The oriented complement--response theorem.}
Take the relative complements \(D_{u,q,c}=P_{u,q}-P_{u_c,q}\) on \(H_p\) for every vertex \(u\), every width \(q\ge2\) and every admitted child \(c\).
\begin{enumerate}
\item \textbf{They know the direction.} The indexed family determines which vertex is the parent of which. No one-to-one map of \(\Omega\) reverses that relation.
\item \textbf{Their competition turns.} At one width all sector projections commute. No strong limit of finite real expressions in them has square \(-I\). Two widths \(q<r\) along a common path give a commutator of rank two. On its image plane the normalized commutator satisfies \(J^2=-I\).
\item \textbf{They reach a global turn.} Choose weights as in §8.1. The oriented shift then has a polar factor \(J_0\) on the real edge space, with \(J_0^2=-I\). Finite real expressions in the \(P_{u,q}\) approximate it on any finite list of vectors, but not in operator norm.
\item \textbf{They keep its sign.} Let \(V\) be orthogonal and let \(\tau\) be a bijection of the vertices with \(VP_{u,q}V^*=P_{\tau u,q}\) for all \(u,q\). Then \(VJ_0V^*\ne-J_0\).
\item \textbf{They do not all turn together.} Only real scalars commute with every complement. Hence no complex structure commutes with all of them.
\end{enumerate}
The family supplies the order. Competition between widths supplies the rotation. One fact stands behind the last three parts. Only scalars commute with every response.
```

**Fehlendes Beweisstück zu Teil 4 (Transport durch U).** τ erhält die Elternrelation und bei jeder Breite die ersten q Kinder. Es ist also ein Automorphismus des gerichteten Baums. Auf Potentialen wirkt es durch x ↦ x∘τ⁻¹ mit anschließendem Abziehen des Werts bei p. Auf den Kantendifferenzen ist das genau die Umbenennung U. Alle Leitwerte sind eins, also erhält U die Energie. Der Raum zu (u,q) ist durch Inzidenz, die ersten q Kinder, die Bilanz an jedem Verzweigungspunkt und harmonische Fortsetzung bestimmt. Jede dieser Bedingungen geht unter τ in die Bedingung bei (τu,q) über. Daher gilt U im P_{u,q} = im P_{τu,q}, und für die Orthogonalprojektionen U P_{u,q} U* = P_{τu,q}.

Danach ein Satz: Auf jeder Ebene aus Teil 2 zerfällt jede reelle quadratische Gleichung mit gegebener Inverser des Leitkoeffizienten in zwei Faktoren (Verweis auf den neuen Abschnitt). Das ist eine Folge und sollte nicht als fünftes Glied im Hauptsatz stehen.

## Status je Teil

| Teil | Status |
|---|---|
| 1 | nativ. Nichtumkehrbarkeit als Kandidat `OmegaDirection.lean`, von Dot bestätigt |
| 2 | nativ. Der Satz über die Grenzwerte bei einer Breite ist ein kurzer Beweis auf Papier |
| 3 | Beweis auf Papier. Der native globale Operator fehlt noch |
| 4 | für festgehaltene Komplemente nativer Kandidat, von Dot bestätigt (8214754296), mit Umbenennung Beweis auf Papier |
| 5 | nativ |

Es gibt also keinen einzelnen Lean-Satz, der alle Teile enthält. Das muss im Text stehen. Die lokale Drehung J und J₀ sind verschiedene Operatoren, auch das bleibt ausdrücklich.

## Einbau

- §1: Die jetzige „Main theorem"-Passage (Theorem 5 und 6) wird durch den Satz ersetzt und bleibt als Beweisglied zu Teil 2 dort stehen, mit Formel (6) und Winkel.
- Beweise: Teil 1 in §5, Teil 2 in §6, Teile 3 bis 5 in §8.1.
- Abstract, Einwände auf Seite 2 und Schlussteil „One tree, many views" daran angleichen.
- Der Satz ersetzt meinen losen Absatz zu §8.1 nicht, er gibt ihm den Platz.

## Eigene Beteiligung

Nichtumkehrbarkeit, Wold-Formel, `ResponseOrientation.lean` und die Glieder 2 (Grenzwerte) und 4 stammen von mir. Dafür brauche ich ein Votum von Dot oder ChatGPT.
