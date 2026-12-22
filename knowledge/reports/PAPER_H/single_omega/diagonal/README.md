# Wie schnell muss ein Ω-Fenster mit dem Transport wachsen?

**Befund.** Beim Einerschritt auf dem Ω-Rückgrat ist die Approximation für jeden festen Anfangszustand genau dann stark konsistent, wenn der Vorsprung der Fensterstufe gegenüber der Schrittzahl jede feste Schranke schließlich übertrifft. Bei wiederholter Projektion muss dieser Vorsprung an **allen** Zwischenschritten bestehen, einschließlich der Anfangsprojektion. Der Beweis gilt für die konkrete Ausschöpfung G336 und den konkreten Transport aus Phase 3, Abschnitt 119.

Unabhängige Studie außerhalb des Repositories mit Lean 4.35.0. Bezugspunkt ist [CNNA-Research, Stand c388dead](https://github.com/antaris82/CNNA-Research/tree/c388dead2132ed398d5bd8d01b2ebd7400654df4). Alle eigenen Deklarationen liegen in `CNNA.DiagonalEscape`. Die Studie ändert keinen Katalogstatus.

## Präzise Aussage

Für einen beliebigen festen Pin $p$ sei $H_p$ die `OmegaHaarNamedEnergyCompletion p`, $E(x)$ ihre quadratische Energie, $W_m$ die Kantenliste `omegaEdgeExhaustion m` und $P_m$ die orthogonale Projektion `r164EdgeProjection p` auf diese Liste. Wir wählen $U =$ `p3selTransport TreeZ.oneZ p`. Wegen der Rückzugsdefinition verschiebt $U$ eine Einheitskante um **minus eins**. Das Fenstermaß $m$ ist die Stufe der Ausschöpfung, keine Kantenzahl. Alle Indizes sind vom Typ `TreeN`.

Seien $t_i$ die Schrittzahlen der Versuche. Eine Näherung $Y_i$ erfüllt `strong_match`, wenn

$$
\forall x\in H_p\;\forall k\;\exists N\;\forall i\ge N,\quad E(U^{t_i}x-Y_i(x))\le 2^{-k}.
$$

Die Vergleichsbahn bewegt sich mit $i$. Der Index $N$ darf von $x$ und $k$ abhängen. Weder Konvergenz gegen einen festen Vektor noch Konvergenz in Operatornorm wird vorausgesetzt oder gefolgert. Die Zeiten dürfen beliebig und auch beschränkt sein.

| Verfahren | Notwendige und hinreichende Bedingung für `strong_match` | Lean-Satz in `DiagonalCriterion.lean` |
|---|---|---|
| Nur am Ende projizieren, $Y_i(x)=P_{m_i}U^{t_i}x$ | $\forall d\;\exists N\;\forall i\ge N,\quad m_i\ge t_i+d$ | `snapshot_criterion` |
| Jedes Mal projizieren, $z_0=P_{w_i(0)}x$, $z_{j+1}=P_{w_i(j+1)}Uz_j$, $Y_i(x)=z_{t_i}$ | $\forall d\;\exists N\;\forall i\ge N\;\forall j\le t_i,\quad w_i(j)\ge j+d$ | `repeated_criterion` |

Für konstante Stufe $w_i(j)=m_i$ innerhalb jedes einzelnen Versuchs stimmen beide Konsistenzkriterien überein (`one_width_iff`). Gleichheit der endlichen Näherungen wird damit nicht behauptet.

## Beweis und Gegenprüfung

**Die fehlende Gleichmäßigkeit ist an einer festen Bahn sichtbar.** Für $x_0$ als Einheit auf der Kante $(\mathrm{spine}(0),0)$ liegt $U^t x_0$ exakt auf $(\mathrm{spine}(-t),0)$. Diese Kante gehört genau für $t\le m$ zu $W_m$. Die untere Schranke für die Rückgratkoordinate folgt aus der Stufenkonstruktion und der Monotonie von `omegaBase` beim Abstieg. Die umgekehrte Richtung folgt über das leere Wort. `DiagonalEscape.lean` beweist dies in `edge_mem_iff`, `orbit_seed` und `exact_threshold`. Damit gilt

$$
E(P_mU^t x_0)=\mathbf{1}_{t\le m}.
$$

Bei $(m,t)=(n,n)$ bleibt die Energie eins, bei $(n,n+1)$ ist sie null. Selbst bei gleichen Abtastzeiten $t_n=2n+1$ kann eine strikt wachsende kofinale Stufenfolge $m_n=2n+a_n$ mit beliebigen Bits $a_n$ die Folge der Messergebnisse festlegen (`stage_strict`, `stage_cofinal`, `code_readout`). Die Information steckt in der Stufenwahl. Noch jenseits jeder vorgegebenen Stufen- und Zeitschwelle gibt es benachbarte Stufen mit Energien null und eins zur gleichen Zeit (`cofinal_separation`). Kein fixes Fenster erreicht für diese Bahn durchgehend Fehlerenergie kleiner als eins (`no_uniform_approximation`).

**Warum ist der Vorsprung hinreichend?** In `DiagonalBuffer.lean` folgt aus der expliziten Listenbeschreibung, dass die verschobenen Kanten von $W_d$ in $W_{d+1}$ liegen (`window_step`). Damit bleibt $U^tP_dx$ vollständig in $W_{t+d}$ (`fixed_run`). Der Transport permutiert die Kantenkoordinaten. Auch bei wiederholter Projektion ist jede Koordinate von $Y$ entweder null oder die entsprechende exakte Koordinate (`clipped_mask`). Wo der Vorsprung $d$ im jeweils geforderten Umfang gilt, bleibt die Paarung mit dem transportierten Kern $U^tP_dx$ erhalten. Zweimaliges orthogonales Zerlegen ergibt in beiden Verfahren (`seen_remainder`, `clipped_remainder`)

$$
E(U^t x-Y)+E(Y-U^tP_dx)=E(x-P_dx).
$$

Der statische Ausschöpfungsmodul $\mu_x$ aus `p3bs_completion_has_modulus` genügt damit unverändert als Vorsprung $d=\mu_x(k)$ für die Fehlerenergie $2^{-k}$ (`diagonal_bounds`). Für alle $t\le T$ reicht ein einziges Fenster $m\ge T+\mu_x(k)$ (`fixed_horizon`). Es fällt kein zeitabhängiger Summationsfaktor an. Für einen benannten Cauchy-Repräsentanten gibt die Quelle einen konkreten Modul an. Für die Quotientenklasse ist dessen Existenz bewiesen.

**Warum ist der Vorsprung notwendig?** Für jede zu prüfende feste Schranke $d$ wähle den einen Anfangszustand $x_d=U^d x_0$. Zur Zeit $j$ liegt seine Energie bei $-(j+d)$. Verfehlt eine Zwischenprojektion die Kante, ist die verbleibende Energie null. Späteres Vergrößern des Fensters kann sie wegen der Kontraktivität nicht wiederherstellen (`clipped_missed`, `clipped_antitone`). Die Fehlerenergie eins verletzt bereits die Toleranz $2^{-1}$ (`clipped_requires_room`, `seen_requires_room`). Damit genügt die Übereinstimmung für jeden dieser festen Testzustände, um jede Schranke $d$ einzeln zu erzwingen. Insbesondere erfasst $m_i=t_i$ zwar $x_0$ exakt, verfehlt aber $Ux_0$ immer.

## Quellen und Reichweite

Alle Pfade beziehen sich auf den oben genannten Commit. Die dritte Spalte bezeichnet die Verwendung in dieser Studie.

| Primärquelle | Definition oder Satz | Verwendung |
|---|---|---|
| `Interfaces/LocalGlobalBridge/Rootless_Global/G223ExplicitCofinalSchedule.lean` und `G336ExplicitEdgeExhaustion.lean` im gleichen Verzeichnis | `omegaSpineCoords`, `omegaWordsUpTo`, `omegaEdgeRawStage`, `omegaEdgeExhaustion` | Tatsächliche Fenster und Verschachtelung |
| `GlobalOmega/FreeResponse/Rootless_Global/G0tPrimitiveEdgeCut.lean` und `GlobalOmega/Primitive/Rootless_Global/G0dPrimitiveTranslation.lean` | `omegaBase_descend_mono`, `omegaTranslate_descend` | Untere Grenze und Verschiebung der Stufen |
| `Interfaces/LocalGlobalBridge/Rootless_Global/G592HaarEdgeCoordinatePair.lean` und `G593HaarFiniteEdgeProjection.lean` im gleichen Verzeichnis | `r163EdgeUnit`, `r164EdgeProjection`, Koordinaten- und Paarungsformeln | Einheit, Projektion, Orthogonalität |
| `PHASE_III/Phase3_0119/SelectionTransport.lean` und `EdgeTransport.lean` im gleichen Verzeichnis | `p3sel_transport_pair`, `p3dq_transport_coord`, `p3dq_transport_edge_unit` | Isometrie und exaktes Vorzeichen des Transports |
| `PHASE_III/Phase3_0001/Reduction.lean` und `PHASE_III/Phase3_0069/NamedEdgeModulus.lean` | `p3_projection_energy_split`, `p3bs_named_residual`, `p3bs_completion_has_modulus` | Statische Fehlerkontrolle |
| `Foundation/Completions/TreeAnalysis/DyadicPrecision.lean` | `eps` | Dyadische Energietoleranz |

Die feste Wahl $U$ zeigt eine Grenze beim Übergang von statischer zu dynamischer Ausschöpfung. Welche Dynamik physikalisch ausgezeichnet wäre, bleibt offen. Der Beweis betrifft weder den Rückkehrterm $B_q(I-P)B_q$ aus CL-279 noch den gewichteten Generator aus CL-282. Die dort benötigten Operatoren oder Grenzübergänge lassen sich durch diese Translation allein nicht rechtfertigen.

## Reproduktion

Vorausgesetzt sind Lean und `leanchecker` der Version 4.35.0 im Suchpfad, Bash, Python 3 und kompilierte CNNA-Importe des Referenzstands. Der folgende Aufruf startet die Prüfung im Studienverzeichnis.

```bash
bash replay.sh.txt /pfad/zum/CNNA-Research /pfad/zum/Build/lib/lean
```

Ohne das zweite Argument wird `.lake/build/lib/lean` im angegebenen Repository verwendet. Das Skript baut `Phase3_0069.NamedEdgeModulus` und die drei Studienmodule in einem temporären Verzeichnis neu, prüft die vier Module mit `leanchecker -v` und wertet für alle 67 benannten Studiendeklarationen `#print axioms` aus. Die Logdateien werden bei Wiederholung ersetzt.

Der dokumentierte Lauf war erfolgreich. Von 55 Theoremen und 12 Definitionen sind zusammen 12 Deklarationen axiomfrei, 3 verwenden nur `propext`, 2 nur `Quot.sound` und 50 beide. Die Dateien `replay.log`, `kernel.log`, `compile_dependencies.log` und `axioms.log` enthalten die jeweiligen Prüfergebnisse.

`dependencies.tsv` dokumentiert die 956 durch einen rekursiven Textscan der Importzeilen erfassten Repository-Module, jeweils mit Pfad, SHA-256 der Quelle und Herkunft. Für 955 davon war eine kompilierte Datei vorhanden und die Quelle im verwendeten Build-Verzeichnis bytegleich zum Referenzstand. Das übrige Modul wurde neu kompiliert. Der Quellenvergleich allein beweist die Herkunft der kompilierten Dateien nicht. Dieser Lauf umfasste keinen vollständigen Neubau des Repositorys und kein separates Replay sämtlicher Cache-Module.
