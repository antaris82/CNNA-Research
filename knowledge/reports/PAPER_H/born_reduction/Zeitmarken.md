# Zeitmarken auf einem festen Ω-Zustand

Lokale Lean-Studie zu [Born.md, Abschnitt 3](https://github.com/antaris82/CNNA-Research/blob/c043ce1893962314089f828df60d07f0fc844180/knowledge/reports/PAPER_H/single_omega/Born.md). Alle Sätze liegen unter `CNNA`. Betrachtet wird die kumulierte **Summe** der beiden neu gespeicherten Ausgaben bis ausschließlich Puls $n$. Die Zeitmarken sind Vergleichsprofile. Die Konstruktion braucht weder einen Zufallsprozess noch eine Entscheidung zwischen den Ausgabekanälen.

## Endliche Schranke und eine Marke

Für $K\ge1$ hat $q$ an höchstens $K$ Zeiten Sprünge, beginnt bei null und ist schließlich eins. Eine boolesche Markierung bezeugt die möglichen Sprungstellen. [BornSparse.lower](BornSparse.lean#L119) verwendet jede gemeinsame Fehlerschranke $d\ge0$ für alle Präfixe $|p(n)-q(n)|$ und jede Schranke $\rho\ge0$ für die Zuwächse von $p$ ab $M$. Mindestens eine der beiden Ungleichungen gilt.

$$
1\le K(\rho+2d)\quad\lor\quad
1\le p(M)+d+(K-1)(\rho+2d).
$$

Dies ist (2) in einer Form ohne vorausgesetzte Existenz eines Supremums. Der Beweis unterscheidet, ob vor $M$ eine Marke auftrat. Er benötigt keine Monotonie von $q$. [BornBounds.lower_front](BornBounds.lean#L62) und [finite_to_limit](BornBounds.lean#L76) übersetzen die Alternativen in dyadische Fehlerschranken. In `Admissible k a t` ist $K=k+1$. Der Testwert $t$ erfüllt $2Kt\le1$ und $a+(2K-1)t\le1$.

Für die ruhige Einheitsbank liefert [BornOutcome.finite](BornOutcome.lean#L93) auf `OneHistory.amount` bei jeder Einheitsdrehung, jedem überdeckenden Anker und jeder beibehaltenen Zulauflänge $p_b(n)=1-r_b^n$ mit $r_b=1-\beta_b^2$. Jeder Fehler erfüllt $1/(2K)\le d+\beta_b^2/2$. Bei festem $K$ wird die Grenze [asymptotisch](BornOutcome.lean#L103) scharf.

- [BornQuantile.upper](BornQuantile.lean#L123) konstruiert aus einer rationalen monotonen Verteilung das Profil $\lfloor Kp_b(n)+1/2\rfloor/K$ mit Fehler höchstens $1/(2K)$. Der im Projekt vorhandene Zähler `ffDRPUnitCount` entscheidet die [Schwellen](BornQuantile.lean#L42) exakt. Mehrere Schwellen dürfen in denselben Puls fallen.
- Bei $K=1$ ergibt [BornOutcome.single](BornOutcome.lean#L81) die Untergrenze $(1-\beta_b^2)/2$. [BornGrowth.one_exact](BornGrowth.lean#L242) zeigt zusätzlich die **exakte Optimalität** der ersten Halbmassenschwelle schon für jedes endliche $b$. Jede Fehlerschranke einer einzelnen Marke gilt auch für diese konkrete Marke.

## Mit Zulauf aus demselben X

[BornMixed.front](BornMixed.lean#L53) und [pulse_bound](BornMixed.lean#L95) verwenden die echte `SixArm.score`-Bilanz über `JointStep`, `FiniteGain.error_bound` und `ReducedScores.scalar`. Sind $E_b,B_b$ die abgelesene Bank- und Zulaufenergie und $\alpha_b(E_b+B_b)=1$, so gilt für $t>0$ und $n\ge M$

$$
p_b(M)\le\alpha_b B_b+t+(2+1/t)(1-r_b^M),\qquad
p_b(n+1)-p_b(n)\le2(\beta_b^2+\alpha_b\|w_{b,n}\|^2).
$$

[BornMixed.uniform](BornMixed.lean#L171) wählt aus `FixedOmega.single_source` zuerst eine gemeinsame Tiefe für das feste $X$, dann eine Breite für dieses endliche Fenster. Für beschränkte $\alpha_b$ ist die Abschätzung gleichmäßig über Sites, Einheitsdrehungen und $K$. Eine frei mit der Breite wechselnde äußere Präparation kommt darin nicht vor.

[BornSequence.liminf](BornSequence.lean#L70) lässt die Site mit $b$ variieren. Gefordert sind die benannten Zulaufenergien $B_b$ als Grenzwerte ihrer Präfixe sowie $E_b\to E$, $B_b\to B$, $E+B>0$. Die Existenz des einzelnen Energiewertes folgt bereits aus `SixArmDecision.inlet_total_exists`. Die Konvergenzen über wechselnde Sites sind eigene Voraussetzungen. Der Satz erzeugt ab hinreichender Breite die Normierung, zeigt [Monotonie und Terminalmasse eins](BornSequence.lean#L21) und liefert für festes $K$

$$
\liminf_b d_b\ge\min\left(\frac1{2K},\frac{E}{(2K-1)(E+B)}\right).
$$

Formal gilt für jedes $j$ ab einer gemeinsamen Breite $t\le d_b+2^{-j}$ für alle zulässigen Testwerte, auch wenn $K$ erst danach gewählt wird. Die Aussage betrifft direkt aus $X$ abgelesene Koordinaten. Ein weiterer beweglicher geometrischer Schnitt braucht eine eigene Verträglichkeitsaussage.

## Wachsende Markenzahl und Speicherkosten

[BornGrowth.sharp](BornGrowth.lean#L26) liefert relative Schärfe für $K_b\beta_b^2\to0$. [thin](BornGrowth.lean#L159) überträgt dies mit `native_scaled_emission_limit` auf $K_b/P^2\to0$, einschließlich [$K_b=P=b+2$](BornGrowth.lean#L174). Die Rundung erreicht $2K_b d_b\le1$ und jede Approximation erfüllt $2K_b d_b\ge1-K_b\beta_b^2$.

[BornGrowth.countersequence](BornGrowth.lean#L143) widerlegt eine uneingeschränkte relative Schärfe bei wachsendem $K_b$. Ein explizites $K_b>b$ erlaubt, die ersten $K_b-1$ Pulse exakt zu übernehmen und sämtliche Restmasse auf den nächsten Puls zu legen. Die [Fehlerschranke](BornGrowth.lean#L133) lautet $K_b r_b^{K_b}\le 2^{-b}$. Diese Konstruktion erlaubt ungleiche Gewichte.

[BornRate.vanishes](BornRate.lean#L69) beweist aus $cC(n)\le W$ bei $c>0$ den Grenzwert $C(n)/n\to0$. [budget](BornRate.lean#L27) und [pulse_rate](BornRate.lean#L79) leiten das für Mehrfachmarken $m_i$ aus $c m_i\le\|y_i\|^2$ mit $W=\|X\|^2$ gleichmäßig her. Die feste Mindestenergie pro Marke ist eine explizite physikalische Zusatzbedingung. Die Vergleichsprofile begründen weder diese Kosten noch tatsächliche Einzelereignisse oder Häufigkeiten wiederholter Messungen.
