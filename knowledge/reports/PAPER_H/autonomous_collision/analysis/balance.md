# Kann bloße Abstrahlung den Bilanzfehler beheben?

**Rechnerische Gegenprobe zu CL-298.** Diese Folgerung aus den Gleichungen der [Phasenstudie](https://github.com/antaris82/CNNA-Research/blob/934599285445683a8299cf9646cfea35a586815c/knowledge/reports/PAPER_H/autonomous_collision/analysis/ports.md) gilt für die dort berechneten Ein- und Ausgangsmoden. [BalanceCone.lean](../src/BalanceCone.lean) prüft den algebraischen Kern. `total_product` leitet die Erhaltung des Gesamtprodukts aus `Match` und vier Belegen für `valid` ab. `defect_square` liefert die quadratische Identität. `no_one_sided` schließt unter positiven Gesamtgewichten beider Richtungen und nachgewiesener Änderung der Summen beide einseitigen Ergänzungen aus. `lower_bounds` formuliert die Schranken für beide Vorzeichen ohne Division und Betragsentscheidung. `saturated_rays` prüft die Gleichheit auf den entgegengesetzten Grenzstrahlen. Der [Ergänzungslauf](../cone_replay.txt) meldet bei zwei der zwölf Sätze nur `Quot.sound`, bei zehn `propext` und `Quot.sound`.

## Ein unveränderter Ausgang und ein zusätzlicher Kanal

Seien $(E,p)$ und $(F,q)$ die Summen über die beiden sichtbaren Moden vor und nach dem Stoß. Die Symbole bezeichnen die spektralen Größen, nicht die Summen der Phasen. Der Kanaltest verwendet dieselben Einheiten $c=1$ und die zusätzliche Hypothese, dass jede unsichtbare Kanalgruppe mit Energie $e$ und Impuls $j$ die Schranke $e\ge |j|$ erfüllt.

Für feste einzelne positive Massenquadrate und Erhalt von $G=E_1E_2-p_1p_2$ folgt

$$
E^2-p^2=m_1^2+m_2^2+2G=F^2-q^2 .
$$

Setze $U=E+p$, $V=E-p$, $S=F+q$, $T=F-q$. Alle vier Zahlen sind positiv. Aus $UV=ST$ ergibt sich für die Differenz $d=E-F$, $h=p-q$

$$
S(h^2-d^2)=-S(U-S)(V-T)=(U-S)^2 V .
$$

Sobald sich die Summen tatsächlich ändern, ist $U\ne S$, also $|h|>|d|$. Eine allein auslaufende Ergänzung müsste $(d,h)$ tragen, eine allein einlaufende $(-d,-h)$. Beide Möglichkeiten scheiden aus, auch bei beliebig vielen additiven Einzelkanälen mit positiver Energieschranke. Entscheidend ist, dass beide sichtbaren Modenpaare beim Nachbilanzieren unverändert bleiben.

## Wie viel muss ein Austausch mindestens kosten?

Trägt die zusätzliche Umgebung vorher $(b,r)$ und nachher $(c,s)$, muss $c-b=d$ und $s-r=h$ gelten. Aus $|h|\le |r|+|s|\le b+c$ folgen

$$
b\ge\frac{|h|-d}{2},\qquad c\ge\frac{|h|+d}{2}.
$$

Diese beiden Schranken sind für die reine Bilanz gleichzeitig scharf. Bei Gleichheit genügen $r=-\operatorname{sgn}(h)b$ und $s=\operatorname{sgn}(h)c$. Das setzt die Verfügbarkeit entsprechender Grenzmoden voraus. Eine Dynamik für diese Kanäle oder die Erhaltung zusätzlicher Phasen ist damit nicht bewiesen.

| Breiten | $d$ | $h$ | kleinstes $b$ | kleinstes $c$ |
|---|---:|---:|---:|---:|
| 16 und 8 | 0,027874 | 0,061664 | 0,016895 | 0,044769 |
| 8 und 16 | −0,019749 | −0,038523 | 0,029136 | 0,009387 |

Für beide Zeilen sind $K=k_1=0{,}5$ und $k_2=0$. Das Skript `tests/balance.py` im ergänzenden Prüfpaket [kontrolliert](../balance.txt) diese Rechnungen und 558 nicht entartete Paare, darunter 468 mit ungleichen Breiten.

**Grenze des Arguments.** Das Ergebnis betrifft ein nachträgliches Auffüllen der spektralen Bilanz bei unverändertem Zweimodenausgang. Eine echte Wechselwirkung mit dem Ω-Rest könnte schon die beobachteten Moden und deren Phasenprodukte ändern. Dann ist $UV=ST$ erneut zu prüfen. Aus der Schranke folgt weder, dass ein Außenraum dieser Art existiert, noch dass die gewählten Größen die physikalischen Ladungen sind. Sie gilt pro Modenpaar. Beim Mitteln über Pakete können die Vorzeichen der Impulsdifferenzen wechseln.
