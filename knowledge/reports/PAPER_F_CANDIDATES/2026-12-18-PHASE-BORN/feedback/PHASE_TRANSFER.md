# Energieübertragung bei festem Kontakt

[NativePhaseTransferDraft.lean](NativePhaseTransferDraft.lean) erweitert [SwitchPhaseDraft.lean](SwitchPhaseDraft.lean) auf die ganze Kontrastebene des nativen Haar-Energieraums. Sei $P\geq2$ die Verzweigungszahl. Die beiden verschiedenen Geschwisterschnitte tragen die Projektionen $A,B$. Wir betrachten durchgehend dieselbe Reflexion $R_A=2A-I$ und setzen

$$
v=e_i-e_j,\qquad s=(A+B)v,\qquad d=(A-B)v,\qquad
\lambda=P^{-2},\qquad x=s-\lambda v.
$$

Für beliebige native reelle Koeffizienten $a,b$ ergibt sich aus $R_Av=s-v+d$ und $R_As=d$ die Identität `ff_transfer_map`

$$
R_A(av+bx)=\underbrace{(a-\lambda b)(s-v)}_{u}
          +\underbrace{(a+(1-\lambda)b)d}_{z}.
$$

Der frühere Satz `ff_switch_visible_contrast_leakage` liefert $d\perp v,s$. Daher ist $z$ genau der Anteil außerhalb der Kontrastebene. Für $P>2$ weist ihn die Identität $\mu d=\lambda(A+B)(e_i+e_j)$ mit $\mu=(P-2)/P^3$ der Kollektivebene zu. Diese Deutung entfällt im entarteten Fall $P=2$. Die folgende Energiebilanz gilt auch dort.

Mit $E(y)=\langle y,y\rangle$ liefern `ff_transfer_basis`, `ff_transfer_ledger` und `ff_transfer_input_energy` durch Orthogonalität und Erhaltung der Energie

$$
\begin{aligned}
E(u)&=(1-\lambda)(a-\lambda b)^2E(v),\\
E(z)&=\lambda(a+(1-\lambda)b)^2E(v),\\
E(av+bx)&=E(u)+E(z)=(a^2+\lambda(1-\lambda)b^2)E(v).
\end{aligned}
$$

Weil $0<\lambda<1$ und $E(v)>0$, gelten beide Richtungen der Nullkriterien in `ff_transfer_zero_iff`. Der Transfer verschwindet genau für $a=-(1-\lambda)b$. Vollständiger Transfer eines von null verschiedenen Eingangs liegt genau auf der Geraden $a=\lambda b$ mit $b\ne0$ vor. Im Ursprung verschwinden beide Anteile.

## Gegenprobe mit gleichem Energieinhalt

In `ff_transfer_sign_control` halten wir $a=1-\lambda$ und den Kontakt fest. Bei $b=-1$ ist der Eingang $v-s$ und der Transfer null. Bei $b=+1$ ist die Eingangsenergie gleich und die übertragene Energie strikt positiv. Das Vorzeichen betrifft die zweite Quadratur innerhalb der Kontrastebene.

## Wie lange kann der Transfer ausbleiben?

Wir halten das Wort $W=R_Q R_A$ fest, mit dem Basisschnitt $Q$. Die Reihenfolge beider Kontakte bleibt bei jeder Wiederholung gleich. Aus $Qv=v$ und $Qs=\lambda v$ folgt $Qx=0$. Daher wirkt $R_Q$ als Vorzeichenwechsel der zweiten Quadratur, wie in `ff_transfer_base_flip` bewiesen.

Jeder Eingang mit verschwindendem Transfer hat die Form $y=-cv+bx=b(s-v)$ mit $c=(1-\lambda)b$. Auf dieser Geraden ergibt sich nach `ff_transfer_silent_step`

$$
y \xrightarrow{R_A} cv-bx=-y \xrightarrow{R_Q} cv+bx=Wy .
$$

Für $b=1$ liegen deshalb die beiden zuvor verglichenen Präparate auf derselben Bahn. Mit $y_\pm=(1-\lambda)v\pm x$ lautet sie $-y_-\to y_-\to y_+$, wie `ff_transfer_sign_orbit` zeigt.

Beim nächsten $A$-Kontakt liefern `ff_transfer_silent_ratio` und `ff_transfer_fixed_word` für **jeden** anfangs transferfreien Eingang der Kontrastebene mit positiver Energie

$$
E_{\mathrm{außen}}(R_A W y)=4\lambda(1-\lambda) E(y)>0.
$$

Der Faktor entsteht durch Einsetzen von $c=(1-\lambda)b$ in die bereits hergeleitete Energiebilanz. Die Außenenergie bezieht sich auf den Anteil orthogonal zur Kontrastebene unmittelbar nach dem jeweiligen $A$-Kontakt. Unter diesem Wort können zwei aufeinanderfolgende solche Kontakte für den betrachteten Eingang also niemals beide transferfrei sein. Das gilt auch bei $P=2$, wo die Interpretation als Kollektivmode entfällt.

## Geltungsbereich

Ein anderer fester Ablauf ergibt einen anderen Befund. Zwei unmittelbar aufeinanderfolgende $R_A$ ohne $R_Q$ dazwischen stellen gemäß `ff_transfer_ledger` den gesamten Eingang wieder her. Ein transferfreier Eingang bleibt bei alleiniger Wiederholung von $R_A$ bis auf das Vorzeichen erhalten.

Für den Übergang unter $W$ braucht man keine zustandsabhängige Schaltregel. Die Wahl des Wortes selbst bleibt eine Vorgabe. Der Beweis bestimmt die Dauer einer exakten Auslöschung in aufeinanderfolgenden Kontaktgelegenheiten innerhalb dieses Modells. Die physikalische Dauer einer Kopplung, eine irreversible Speicherung, die Exklusivität stabiler Detektorantworten und deren Wahrscheinlichkeitsgesetz bleiben offen.
