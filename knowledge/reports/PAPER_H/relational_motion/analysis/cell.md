# Gegenläufiger Transport als endliches Ω-Wort

**Native Nachfolgestudie:** [OmegaCellTreeN.lean](../src/OmegaCellTreeN.lean) und [TreeCellCoordinates.lean](../src/TreeCellCoordinates.lean) ersetzen die externe Indizierung durch bijektive native Pfadadressen und Fenster. Die direkte TreeN-Fassung beweist `path_packet_exact`, `path_coherent` und `path_finite_speed`. Die ursprüngliche Vergleichsrechnung bleibt als historische Referenz erhalten; die autonome unendliche Fortsetzung und unabhängige Prüfung bleiben offen.

**Anschluss an D2 und H, Zeitvergleich in F. Vergleichsrechnung, nicht nativ.** Die Lean-Studie `OmegaCell.lean` verwendet native reelle Energievektoren und Drehungen des benannten Ω-Energieträgers, aber externe diskrete Indizes für die endliche Realisierung der Entwicklung aus dispersion.md. Sie benutzt die eingebauten Typen `Int` und `Nat` (unter anderem `label : Int → Nat`, Fenster, Präfixe und Iterationszähler). Die resultierenden Adressen sind zwar Wörter, doch ihre Nummerierung und Nachbarschaft sind damit nicht aus der nativen NumberFoundation hergeleitet. Der Kernel-Replay gilt für diese gemischte Vergleichsrechnung, nicht für einen vollständig nativen Kandidaten. Sie importiert SixArm und JointStep. Die dortige Quelle mit einseitigem Gedächtnis wird hier durch eine neue Verschaltung von Drehungen ersetzt. Der Schritt hängt von der gewählten Fensterbreite ab. Innerhalb des Fensters bleibt er bei jeder Wiederholung identisch.

## Geometrie und Schaltung

Die Kinder $k,l$ aus SixArm.Site liefern zwei getrennte Modenfamilien. Für die explizite Geometrie SixArm.six sind dies die Kinder 4 und 5. Wir kodieren $j\in\mathbb Z$ durch die Länge $2j$ für $j\ge0$ und $-2j-1$ für $j<0$ eines unären Pfades. Die benannte Pufferkonstruktion liefert dazu zwei orthonormale Reihen $R_j,L_j$. Die Injektivität der Adressen und alle benötigten Orthogonalitäten sind bewiesen. Diese Wahl der gemeinsamen Nummerierung ist eine Zusatzstruktur. Insbesondere folgt die räumliche Nachbarschaft $j,j+1$ nicht allein aus dem Abstand der Pufferwörter im Baum.

Seien $z,v$ zwei reelle Einheitsdrehungen. Schreibe $J$ für die positive Vierteldrehung und $f_j=(R_j,L_j)$ für das an der Zelle abgelesene Koordinatenpaar. Auf allen Adressen im Fenster $[-w,w]$ wirkt je ein Wort aus zwei Schichten.

1. Drehe jedes Paar $(R_j,L_j)$ mit $Jz$. Ist $(A_j,B_j)=z f_j$, so steht hier jetzt $(-B_j,A_j)$.
2. Drehe jedes Paar $(R_j,L_{j-1})$ mit $vJ^{-1}$. Das Paar $(-B_j,A_{j-1})$ wird zu $v(A_{j-1},B_j)$.

Jede Drehung ist eine r174AmbientRotation auf der globalen Energievervollständigung. Innerhalb jeder Schicht sind die betroffenen Paare disjunkt. Die Reihenfolge der beiden Schichten ist wesentlich. Das gesamte Wort ist umkehrbar und erhält jede Paarung. Mit $v=1$ folgt im Innenbereich

$$R'_{j+1}=aR_j-mL_j,\qquad L'_{j-1}=mR_j+aL_j,$$

wenn $z$ die im Modul als coin definierte, konjugierte native Doppeldrehung mit $a=\mathrm{cl104A}(b)$ und $m=-\mathrm{cl104Beta}(b)$ ist. Für beliebiges $v$ wird die Nachbardrehung auf den verschobenen Paaren gleichzeitig mit der zweiten Schicht realisiert. Eine Änderung der Zelluhr ändert hingegen $z$. Die beiden Vergleichsoperationen sind also am selben Träger implementierbar.

## Quantoren und Fehler

- **common_window.** Für jeden globalen Anfangszustand stimmen die Ablesungen bei $|j|\le J_0$ und $0\le n\le T$ mit der idealen Gitterrekursion überein, wenn das Wort die Breite $w=J_0+T$ hat. Die Rückwärtsabhängigkeit breitet sich höchstens um eine Zelle je Schritt aus. Diese Aussage erfordert keine leere Umgebung.
- **packet_exact.** Für ein beliebiges Anfangsprofil $f$ mit Träger in $[-J_0,J_0]$ gilt sogar die Identität vollständiger Ω-Vektoren

$$
\mathcal W_{J_0+T}^{\,n}\operatorname{packet}_{J_0}(f)
=\operatorname{packet}_{J_0+n}(W^n f),\qquad 0\le n\le T .
$$

  Der Beweis kontrolliert auch den durch die Koordinaten unsichtbaren Rest. Die Differenz beider Seiten hat alle Zellenablesungen null. Jedes Gatter lässt sie daher fest. Ihre Paarung mit beiden Seiten verschwindet, also auch ihre eigene Energie.
- **coherent und profile_isometry.** Andere ausreichende Trägerradien und Horizonte liefern auf demselben endlichen Paket exakt denselben resultierenden Vektor. Die vollständige Paarung zweier Gitterprofile bleibt erhalten.
- **error_energy.** Für je zwei globale Zustände bleibt unter demselben endlichen Wort die Energie des Differenzvektors exakt erhalten. Die Übertragung einer anfangs gegebenen Fehlerschranke auf spätere Schritte erfordert daher keinen wachsenden Fehlerfaktor.

Diese Sätze definieren kompatible Entwicklungen auf endlich getragenen Paketen im Vergleichsmodell. Für **CL-291** müssen die externen Zell-, Fenster- und Schrittkoordinaten durch Konstruktionen der NumberFoundation ersetzt und Adressinjektivität, Nachbarschaft, endliche Propagation und Kohärenz mit nativen Typen erneut bewiesen werden. Auch dann bleibt die Konstruktion einer einzigen nativen, überall definierten autonomen Isometrie mit Inverser und kontrollierten Eingangsresten ein weiterer Schritt. Komplexe Fourierkoordinaten, die physikalische Auswahl der Adressierung, die Spektralzweigwahl sowie die Identifikation von Gangrate und physikalischer Eigenzeit bleiben getrennte Fragen. Der Nachweis der Schaltung rechtfertigt den endlichen Transportteil des Vergleichsmodells.

## Prüfung

Lean 4.35.0 prüfte 64 öffentliche Theoremdeklarationen. Der gezielte Kernel-Replay war erfolgreich. Die Axiomabfragen ergaben höchstens propext und Quot.sound. In einer ergänzenden rationalen Gegenrechnung wurden beide Drehschichten mit der direkten Gitterformel verglichen. Für $J_0=0,1,2,3$, $T=1,3,7$, drei Zellen- und vier Nachbardrehungen stimmten 9 888 Paarablesungen überein. Das Anfangsprofil war im Träger $((2j+1)/3,(1-j)/7)$, sonst null. Die Zellpaare waren $(11753,10296)/15625$, $(0,1)$ und $(4,-3)/5$. Als Nachbardrehungen dienten $(1,0)$, $(0,1)$ und $(4,\pm3)/5$. Verglichen wurden alle Schritte von 1 bis $T$ und alle Adressen von $-w-2$ bis $w+2$.
