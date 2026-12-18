# Welche Antworten bleiben nach einer Vorgeschichte erreichbar?

**Kandidat für Paper F.** `NativeFutureOrbitDraft.lean` verwendet `SwitchBlockDraft` und das native Reflexionswort `p3psWord`. Die Frage ist, ob der Weiterlauf einen Zustand erzeugen kann, in dem eine zuvor zugängliche Antwort für jede zulässige Fortsetzung ausfällt.

## Unveränderte Menge erreichbarer Zustände

Sei $L$ eine feste Liste erlaubter Schnitte. Jeder Schnitt $a$ wirkt durch die involutive Reflexion $R_a=2P_a-I$. Für das in zeitlicher Reihenfolge gelesene Wort $w$ sei $W_w$ seine Wirkung. Dann gilt

$$
W_{wu}=W_u W_w,\qquad W_{w^{\rm rev}} W_w=I.
$$

Das umgekehrte Wort besteht wieder aus erlaubten Schnitten. Für jedes von $x$ aus erreichbare $W_u x$ erreicht man daher von $W_w x$ aus dasselbe Ziel mit $w^{\rm rev}u$. Die andere Inklusion folgt durch Voranstellen von $w$. Somit gilt für jedes endliche $w$ über $L$

$$
\{W_u W_w x\mid u\in L^*\}=\{W_u x\mid u\in L^*\}.
$$

Die Beweise in `future_orbit` und `adaptive_orbit` lassen auch eine vom Zustand abhängige Wahl der bisherigen Folge zu. In `permanent_iff` darf der Test ein beliebiges Prädikat des Zustands sein. Insbesondere kann eine zuvor erreichbare von null verschiedene Auslese durch die Vorgeschichte allein niemals für **alle** Fortsetzungen verschwinden. Das leere Wort gehört zu den Tests.

## Vier mögliche Kontrastauslesen genügen

Bezeichne die Basis mit $Q$, die markierten Geschwisterschnitte mit $A,B$ und die zwei sichtbaren Vektoren mit $e_i,e_j$. Für $v=e_i-e_j$ wird der abgeschlossene Block von $e_i,e_j,P_Av,P_Bv$ erzeugt. Setze $r_u(x)=\langle v,W_u x\rangle$. Die vier Werte

$$
r_{\varnothing},\quad r_A,\quad r_B,\quad r_{QA}
$$

bestimmen alle vier Paarungen mit den Erzeugern. Tatsächlich erhält man aus $r_{\varnothing}$ und den beiden einfachen Auslesen die Paarungen mit $P_Av,P_Bv$ durch Addition und Halbierung. Wegen $P_Qv=v$ gilt $r_Q=r_{\varnothing}$. Die Auslese $r_{QA}$ liefert zusammen mit $r_Q$ die Paarung von $P_Av$ mit $R_Qx$. Eine weitere Halbierung ergibt

$$
\langle P_Q P_A v,x\rangle
=\tfrac14(r_{QA}+r_Q+r_A+r_{\varnothing})
=P^{-2}\langle e_i,x\rangle,
$$

wobei $P$ die native Arität ist. Die letzte Gleichheit verwendet `ff_switch_one_cut_cross` und `ff_switch_native_lambdas`. Die Paarung mit $e_j$ folgt durch Subtraktion. Diese Rekonstruktion gilt für jeden Umgebungszustand (`recover_block`). Im Block selbst trennt die positive definite Paarung die Zustände. Invarianz unter Vorwärts- und Rückwort überträgt das Resultat auf jede gemeinsame Vorgeschichte über den drei Schnitten (`four_after_history`, `four_dark_iff`). Ein von null verschiedener Blockzustand hat also jetzt oder nach höchstens zwei **geeignet gewählten** Reflexionen einen von null verschiedenen Kontrast.

## Die Tiefe zwei ist scharf

Für $P=3$ setzt `sharp_ternary` den allgemeinen Zeugen aus `sharp_depth` ein. Mit $s=e_i+e_j$ ist

$$
x=(I-P_A-P_B)s,\qquad
P_A x=P_B x=0,\qquad P_Q x=(1-1/27)s.
$$

Die ersten beiden Nullen folgen aus der Orthogonalität der Geschwisterprojektionen. Der letzte Faktor folgt aus der kollektiven Kompression. Wegen $\langle e_i,s\rangle=1/2$ ist $x$ von null verschieden. Da $v$ auf $s$ senkrecht steht, verschwindet sein Kontrast jetzt und nach jeder einzelnen erlaubten Reflexion. Der Test $QA$ muss daher anschlagen. Die arithmetischen Ungleichungen für diesen Fall werden in der nativen rationalen Struktur entschieden.

Die vier Auslesen betreffen alternative Fortsetzungen desselben Zustands. Sie liefern keine Frist, nach der eine tatsächlich durchlaufene Folge Energie abgibt. Ist das Rückwort durch eine dynamische Einschränkung künftiger Kontakte unzugänglich, gilt das Argument zur freien Fortsetzbarkeit für diese Auswahl nicht. Ein sichtbarer Kontrast allein beweist weder einen stabilen Eintrag noch einen zweiten Klick.
