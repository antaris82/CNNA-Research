# Wo der Komplementaritätssatz bei verfeinerter Zeit gilt

`CausalSubstep.lean` importiert `WriteCounter`. Die neuen Sätze stehen im Namensraum `CNNA.PaperETemporal.Substep`. Sie prüfen, welche Aussagen die Unterteilung eines vollen Zählschritts überstehen.

## Voraussetzungen

Wir verwenden die Phase und die beiden Gewichte $w_A(k), w_B(k)$ aus `CL288NativeBinaryPhaseCounter`, beide Anfangsreste null und die dortige Regel `countStep` mit Schwelle eins. Die Eingänge sind in die Teilgewichte $\alpha w_i(k)$ und $(1-\alpha)w_i(k)$ zerlegt. Der Wert $\alpha=81/337$ für den früheren Kontakt stammt aus `WriteWeights.splitQ_exact` und `weighted_writes`. Die Verarbeitung dieser Gewichte durch getrennte Zähler und die Folge von Präparationen sind Teil des betrachteten Auswertungsmodells. Ein autonomer, fortlaufend an den nativen Port angeschlossener Detektor ist damit nicht hergeleitet.

Vor dem nächsten Block $k$ wird der Zustand `run 𝟘 w k` verwendet. Nach `native_refinement` stimmt dessen Fortschreibung exakt mit zwei aufeinanderfolgenden `countStep`-Auswertungen überein, einschließlich beider Zählerreste. `first` und `second` greifen die beiden Teilschritte getrennt ab. $C_2,C_3$ bezeichnen die jeweiligen Summen der Zuwächse beider Seiten. Die Indizes 2 und 3 entsprechen den beiden möglichen Schreibindizes einer CL-300-Präparation. $S_k$ ist die Summe der beiden Reste vor dem Block und $M_k$ die Summe unmittelbar nach dem ersten Schritt.

## Resultat

Die Addition der beiden Einzelbilanzen liefert mit $w_A(k)+w_B(k)=1$ für alle $k$

$$
C_2(k)+M_k=S_k+\alpha.
$$

Das ist `middle_ledger`. `regroup` zeigt, dass $C_2+C_3$ die Summe der beiden seitenweise berechneten Gesamtzuwächse ist. Die vollständige Fallunterscheidung in `startup` und `resolution` ergibt sich aus diesen Bilanzen, dem explizit berechneten Startblock und dem Satz `one_in_four`.

| Block | $S_k$ | $C_2(k)$ | $M_k$ | $C_3(k)$ | $S_{k+1}$ |
|---|---:|---:|---:|---:|---:|
| $k=0$ | 0 | 0 | $81/337$ | 0 | 1 |
| $k\ge 1$, früher Zuwachs | 1 | 1 | $81/337$ | 0 | 1 |
| $k\ge 1$, später Zuwachs | 1 | 0 | $418/337$ | 1 | 1 |

**Die Reste sind an jeder vollständigen Blockgrenze nach dem Start komplementär. An jeder Zwischenstelle ist ihre Summe von eins verschieden.** Der Allquantor in `never_middle` schließt den Startblock ein. Das Resultat betrifft die Summe der beiden internen Reste und keine antiparallelen räumlichen Bewegungen. Die Exklusivität des Zuwachses über den ganzen Block bleibt bei der Unterteilung erhalten.

## Unabhängige Kontrolle beider Fälle

Diese Rechnung von Hand verwendet den nativen Rotor mit Koordinaten $(-3/4,\sqrt7/4)$ und den Anfangspunkt $(1,0)$. Für $w_A(k)=1/2+x_k y_k$ erhält man

$$
w_A(1)=\frac12-\frac{3\sqrt7}{16},\qquad
w_A(2)=\frac12-\frac{3\sqrt7}{64},\qquad
w_A(3)=\frac12+\frac{45\sqrt7}{256}.
$$

Vor Block 1 stehen beide Reste auf $1/2$. Da $\alpha<1/2$, ist ein Zuwachs am ersten Kontakt unmöglich. Im zweiten Kontakt steigt der B-Zähler, weil $w_B(1)>1/2$. In den Blöcken 1 und 2 überschreitet A die Schwelle insgesamt noch nicht. Sein Rest vor Block 3 ist $3/2-15\sqrt7/64<1$. Aus $2<\sqrt7<8/3$ und $\alpha>1/5$ ergibt sich

$$
\frac32-\frac{15\sqrt7}{64}+\alpha w_A(3)
>\frac78+\frac15\left(\frac12+\frac{90}{256}\right)>1.
$$

Damit kommt der frühe Zuwachs in Block 3 vor. Die Fallunterscheidung enthält folglich zwei tatsächlich auftretende Verläufe. Diese letzten Beispiele sind eine gesonderte algebraische Gegenrechnung. Die Lean-Sätze quantifizieren über beliebige Blocknummern und benötigen die Beispiele nicht.
