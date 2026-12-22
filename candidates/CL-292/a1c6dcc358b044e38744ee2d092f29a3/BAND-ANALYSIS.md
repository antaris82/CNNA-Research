# CL-292: Schwerpunkt eines normalisierbaren Bandpakets

Verwendet den in `SymbolRead.local_eigen` gebundenen Zwei-Kanal-Schritt und nicht bloß die algebraische Identität `PacketClock.packet_clock`. In der Fourier-Darstellung sei W(k)=D(k)R mit D=diag(exp(-ik),exp(ik)) und R der reellen Zellrotation. Die Fourier-Konvention ist exp(-ikj); der Zellmomentoperator X ist i∂ₖ. Wähle ein periodisches H¹-Paket ψ im positiven Band, mit endlichem normiertem Energiegewicht, Gesamtgewicht eins. Das Band ist getrennt, falls m>0; in diesem Abschnitt ist die Skalierung fest. Dann gilt exakt:

$$
 W(k)^n\psi(k)=e^{-in\omega(k)}\psi(k),\qquad
 X(W^n\psi)=e^{-in\omega}(X\psi+n\omega'\psi).
$$

Daraus folgt, ohne stationäre-Phase-Näherung oder asymptotischen Zeitlimes,

$$
 \langle X\rangle_n-\langle X\rangle_0
 = n\int \omega'(k)\|\psi(k)\|^2\,\frac{dk}{2\pi}.
$$

Wegen cos ω=a cos k ist Eω'=a sin k. Auf dem normierten Bandvektor liefert `ModeClock.current_response` dieselbe Gleichung EJ=a sin k; E≥m>0. Also ω'=J und das Integral ist genau das bandgewichtete J. Alternativ: iW†W'=R†diag(1,-1)R; da D mit diag(1,-1) vertauscht und W auf dem Band nur die Phase ändert, ist seine Erwartung die Richtungsdifferenz nach oder vor derselben Zellrotation. Keine Annahme eines paketweit einzigen k. Bei Bandmischung kommt ein Interferenzterm hinzu; die exakte Ein-Band-Identität darf dann nicht verwendet werden.

Ist der Träger in einem Bandbogen der Halbbreite η um k₀, ist die Abweichung des Schrittmittels von J(k₀) höchstens η/m, weil |ω''|=|a m² cos k|/E³≤1/m. Die Momentgleichung hat eine native endliche Vorstufe: `PacketMoment.mix_shift_moment` zeigt, dass lokale energietreue Mischung das Moment vor dem Schieben nicht ändert und dass das Schieben genau die Summe der nach der Mischung gelesenen Richtungsdifferenzen hinzufügt. `OmegaPacketResponse.measured_step` bindet diese Identität an die tatsächlich verschobenen Kanäle des nativen Ω-Worts bei endlichem Träger und ausreichendem Fenster. Die Positionsskala bleibt eine explizit gegebene Zellkoordinate mit Einheitsschritten. Für ein gewöhnliches Paketmoment ist die Quellliste ohne Wiederholungen und deckt den endlichen Träger ab; die beiden Kanalverschiebungen sind dann jeweils bijektiv auf ihre Bildlisten. Bei nicht auf eins normierter Energie ist das Moment durch das erhaltene Gesamtgewicht zu teilen. Die Fourier-/H¹-Identifikation selbst ist analytisch, nicht Lean.

**Endliche Ablesung.** Verwende X_M mit bei ±M abgeschnittenen Positionsgewichten, nicht einen unbeschränkten Momentoperator auf beliebigen Zuständen. Für zwei Zustände x,y mit Norm höchstens eins und ‖x−y‖≤ε weicht ihr X_M-Moment um höchstens 2Mε ab. Der isometrische Schritt erhält ε. Für das ideale Bandpaket ist der Abschneidefehler zur Zeit t höchstens ‖X Wᵗψ‖²/M ≤ (‖Xψ‖+t)²/M, da |J|≤1. Setze K=‖Xψ‖. Für den aus zwei endlichen Ablesungen zu 0 und n>0 bestimmten Drift des angenäherten Pakets erhält man damit

$$
 \left|\frac{\langle X_M\rangle_{y,n}-\langle X_M\rangle_{y,0}}{n}-J(k_0)\right|
 \le \frac{\eta}{m}+\frac{4M\varepsilon+(K+n)^2/M+K^2/M}{n}.
$$

y darf die unnormalisierte orthogonale Trunkierung der normierten Präparation sein (oder eine normierte Näherung mit nachgewiesenem ε). Sein endlicher Orbit wird für ausreichendes Ω-Fenster durch `OmegaCellTreeN.path_packet_exact` repräsentiert. Das X_M-Gewicht ist ein **gewählter Leitungszellindex**, keine aus dem Baum gewonnene Metrik. Die Fehlergrenze gibt ein Rezept: erst Horizont und M festlegen, dann ε klein genug wählen und das Trägerfenster der Trunkierung entsprechend setzen.

