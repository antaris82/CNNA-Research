# Nachtrag zu CL-313 · Störungsfestigkeit des auslaufenden Ports

**Geltung.** Das Ergebnis gilt für den zusätzlichen Schritt `CNNA.Radiative.step`. Die vier Module gehören zur unversiegelten Studie CL-313 von ChatGPT. Das [Gesamtprotokoll](REPLAY_GESAMT.txt) dokumentiert den historischen Aufbau auf `d944735b`. Für die aktuelle Baufolge gilt die [überarbeitete Zuordnung](../README.md).

## Aussage

Sei $p$ der Ort, $c$ die gewählte Sechsarmkonfiguration und $b$ der feste Kopplungsindex. Bezeichne $Q=\mathrm{cl104Beta}(b)^2>0$. Es seien $R=rL_0+uL_2$ die separat geladene stille Konfiguration, $v$ **eine beliebige Störung im vollständigen benannten Ω-Energieraum** und $x=R+v$. Die Störung darf Referenz, Ladung, aktive Bank und weitere Moden betreffen. Sie ist kein später von außen zugeschalteter Antrieb. Auch die späteren Einlaufmoden kommen aus demselben Anfangszustand. Für $x_n=F^n(x)$ seien

* $Z_n=\langle L_0,x_n\rangle^2$ die Ladung,
* $X_n$ die aktive Energie der CL-160-Bank samt Rücklaufkoordinate,
* $A_n=\sum_{j=1}^n\langle V_j,x_n\rangle^2$ die Besetzung der seit Beginn neu beschriebenen Auslaufmoden.

Falls $E(x)\le M$, gilt für alle $n$ nach [LiveStability.lean](LiveStability.lean), Sätze `relative_stability` und `charge_bound`,

$$
2Q(X_n+A_n)\le C_b(M)E(v),\qquad
Z_0-Z_n\le X_n+A_n,\qquad
C_b(M)=6Q+(16Q+64)M^2.
$$

Der Index $0$ bei $Z_0$ bezeichnet die bereits gestörte Präparation. Die erste Ungleichung kontrolliert gleichzeitig alle bereits erfolgten Abgaben und die noch aktive Energie. Sie ist eine obere Schranke, keine optimale Verstärkungsformel. Um zu irgendeinem Zeitpunkt die Ladungsmenge $\tau>0$ abzugeben oder dieselbe Menge als neue Auslaufbesetzung zu erreichen, ist notwendig, dass

$$
E(v)\ge\frac{2Q\tau}{C_b(M)}.
$$

Hier bezeichnet $\tau$ die vorgegebene Energiedifferenz, keine Zeit. Die äquivalente strikte Kleinheitsimplikation mit existierendem positivem Radius ist konstruktiv als `uniform_quiet` bewiesen. Man kann den Radius für feste $b,M,\tau$ gemeinsam für alle $r,u$ wählen. Bei festem $R$ ergibt sich eine solche lokale Energieschranke schon aus $E(R+v)\le 2E(R)+2E(v)$. Diese letzte Standardabschätzung ist eine erläuternde Folgerung. Die Lean-Aussage führt $M$ ausdrücklich als Voraussetzung.

## Verhältnis zur zweiten Herleitung

[Review 17](../Review17/README.md) verwendet für denselben linken Vorfaktor $2Q$ die größere Endkonstante $B=2C_b(M)+4Q+Q^2$. Da $Q>0$ gilt $B>2C_b(M)$. Bei $E(v)=0$ verschwinden beide rechten Seiten. Für $E(v)>0$ ist die hier bewiesene Schranke strenger. Ausschlaggebend ist die gemeinsame Kontrolle von Anfangsenergie und Zulauf in `joint_input_bound`. Eine optimale Konstante wird damit nicht beansprucht.

## Wie die Schranke entsteht

1. [RelativeInput](RelativeInput.lean) trennt die stille Ladung und beweist mit echten orthogonalen Moden $X_0+D_n\le E(v)$. Der Eingang enthält zunächst den Slot, dann die Koeffizienten des gesamten nachlaufenden Arms.
2. [ReleaseGain](ReleaseGain.lean) nutzt die Mittelpunktidentität der Cayley-Drehung. Sind $h$ und $h^+$ die Bankamplituden vor und unmittelbar nach dem Drehteil, $l,l^+$ die zugehörigen Ladungsamplituden, $u_x$ die aktuelle Referenzamplitude und $i$ die Slotamplitude, gilt $h^+-h=u_x i(l+l^+)$.
3. [BankLeakage](BankLeakage.lean) nutzt die Rückwirkung der echten CL-160-Runde. Für ihre nächste Bankamplitude $h'$ und frische Ausgangsamplitude $f$ gilt $\beta h'=\alpha f-i$. Eine wiederholt angeregte Bank kann ihren Beitrag nicht beliebig lange verlustfrei aufsummieren.
4. [LiveStability](LiveStability.lean) kombiniert beide Identitäten über die Hilfsgröße $L=4QX+Q^2h^2$. Sie wird ausschließlich zum Abschätzen verwendet. Die Abschätzung $L_{n+1}+2Qf_n^2\le L_n+C_b(M)i_n^2$ summiert sich mit dem exakten Schreibgesetz. Norm und Referenz bleiben erhalten. Daher darf in allen Schritten dieselbe Konstante verwendet werden.

## Abgrenzung

Die ruhende Anzeige in `LoadedContact` und die auslaufende Bank in `Radiative` folgen verschiedenen Kontaktregeln. Die erste lässt bei passender langer Vorbereitung volle Drehungen mit beliebig schwacher Einspeisung zu. Die zweite hat für beschränktes Gesamtbudget einen positiven Mindestaufwand für jede feste Abgabemenge. Weder wurde eine digitale Klickschwelle postuliert noch wurde die Kopplung aus dem primitiven linearen Response hergeleitet.

Der Befund belegt eine Form von Stabilität gegen kleine Anfangsstörungen in den genannten Observablen. Eine physikalische Zerfallszeit, Robustheit gegen unbegrenzte externe Dauerantriebe, irreversible Arbeitsentnahme und der globale Anschluss an H19 folgen daraus nicht.
