# Welche Mehrheit bleibt, wenn allein die Referenz wechselt?

**Ergänzende Lean-Studie zu Paper H · 22. Dezember 2026 · ChatGPT**

[ReferenceAudit.lean](ReferenceAudit.lean) überprüft die beiden konkreten Vergleichsbewegungen am [Stand 20486039](https://github.com/antaris82/CNNA-Research/tree/2048603936cb67904ed6f7fb9f7056318a4c0d58). Die Studie ist ein Autorenbeleg außerhalb des Produktivimports. Sie verändert keinen Katalogstatus.

## Eine Quelle, derselbe Ausschnitt, dieselbe Pulszahl

Für eine feste Sechsarmstelle $c$ und einen festen Zustand $X$ mit Bank $(1,0)$ werden die beiden im Projekt definierten Wörter verglichen.

| Bewegung | Drehung nach der Mischung | Quelle |
|---|---|---|
| Nativ | $u_b=(a_b,\beta_b)$ | [CL288JointStep](../../../../../PHASE_III/Phase3_0261/CL288JointStep.lean) |
| Orientierter Nachbarvergleich | $u_{b+1}u_b^{-1}$ | [AdjacentBeat.comparison](../../terminal_energy/AdjacentBeat.lean) |

Die Kopplung in der Mischung ist in beiden Fällen dieselbe. Der Anker läuft ausschöpfend, die Zahl der gelesenen Eingangspaare geht gegen unendlich. Beide Wörter starten bei jedem $b$ auf demselben [reduzierten Zustand](../../single_omega/JointReduction.lean). Beobachtet wird jeweils nach $N_b=b+n_b$ Schritten mit $n_b/(b+2)^2\to\infty$ im Sinn von [LongWindow](../../../../../PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean). Die Differenz der Plus- und Minusausgaben heißt $\Delta$ und ist eine Energiedifferenz.

Mit $v=B_+-B_-$ aus den beiden [Zulaufenergien](../EarlyInlet.lean) ergeben `limits` und `separation` aus [BornClock.contrast](../BornClock.lean) und [NeighborBalance.reduced_gap](../NeighborBalance.lean)

$$
\Delta_{\rm nat}\longrightarrow v,\qquad
\Delta_{\rm nachbar}\longrightarrow v+\frac25,\qquad
\Delta_{\rm nachbar}-\Delta_{\rm nat}\longrightarrow\frac25.
$$

Der Abstand ist unabhängig von den übrigen Koordinaten von $X$. Ein gemeinsamer Grenzgleichstand ist bei der genannten Bank damit ausgeschlossen. Eine Schranke $\delta_b$ auf die beiden absoluten Kontraste mit $\delta_b\to d$ benötigt $d\ge 1/5$. Der Satz `minimax` kommt sogar mit $\Delta_{\rm nachbar}\le\delta_b$ und $-\Delta_{\rm nat}\le\delta_b$ ab hinreichender Breite aus.

## Zwei entgegengesetzte geschützte Mehrheiten

[NeighborWitness.state](../NeighborWitness.lean) bestimmt aus $t\ge0$ einen einzigen Ω-Zustand $X_t$ mit Bank $(1,0)$, erstem Zulaufpaar $(\sqrt{t/2},-\sqrt{t/2})$, späterem Zulauf null, leerem Anfangsspeicher und Gesamtenergie $1+t$. Die Wahl von $X_t$ fällt vor der Wahl der Reduktions- und Zeitfolgen.

Bei $0<t<2/5$ hat der native Minuskanal im Grenzwert die Energie $t+1/2$. Der Pluskanal des Nachbarworts hat im Grenzwert die Energie $7/10$. Beide Werte liegen strikt über $(1+t)/2$. Die Reduktion erhöht die Energie nicht. Für jedes hinreichend große $b$ übertrifft der jeweilige Kanal deshalb ab $N_b$ sogar die Summe aus Gegenkanal und vollständiger Restenergie.

`opposite` beweist die gemeinsame Schwelle in $b$ und die Beständigkeit für alle späteren Pulse bei jeweils festem Wort. Die Plusrichtung verwendet [ReducedDecision.Protected](../../single_omega/ReducedDecision.lean). Für Minus vertauscht `protectedMinus` die Konten in demselben [LeftLock](../../terminal_energy/RealProtectedDecision.lean). Das folgt aus der Bilanz und Monotonie des [tatsächlichen Ledgers](../../terminal_energy/SixArmDecision.lean). Keine Toleranzschwelle wurde vorgegeben.

| Energie $t$ des einen Paares | Nativer Grenzkontrast | Grenzkontrast des Nachbarworts | Nachweis |
|---|---:|---:|---|
| $1/8$ | $-1/8$ | $11/40$ | `eighth_test` mit `exact_residue` |
| $1/5$ | $-1/5$ | $1/5$ | `sharp`, erreicht die Minimaxschranke |
| $2/5$ | $-2/5$ | $0$ | `limits` und die Massen des Zeugen |

Für $t=2/5$ liefert der Grenzgleichstand des Nachbarworts keine Aussage über den Gewinner bei einzelnen endlichen Breiten. In der Zeile $1/8$ ist der Wert $11/40$ zugleich die scharfe Untergrenze bei entsprechendem Zulaufbudget. Die Untergrenze folgt aus [moving_deficit](../NeighborBalance.lean) durch Einsetzen und Grenzübergang. Die zusätzliche Lean-Datei berechnet den Wert für den Zeugen exakt. Die frühere frei veränderliche, ausgedehnte Präparation liegt außerhalb dieser Vergleichsklasse.

**Physikalische Reichweite.** Zwei verschiedene Wörter können am selben Zustand zu entgegengesetzten dauerhaften Mehrheiten führen. Die Aussagen zeigen weder zwei Resultate ein und desselben Wortes noch, dass beide Wörter Reduktionen derselben globalen Zeitentwicklung sind. Auch eine geschützte Mehrheit kann neben einem positiven Minderheitskonto bestehen. Sie ist kein Beweis eines einzelnen registrierten Ereignisses.

## Prüfweg

[Wiederholung](replay_reference.py.txt) benötigt einen sauberen Git-Arbeitsbaum am exakt genannten Vorgängerstand, Lean 4.35.0 und den Projektcache. $R$ ist das absolute Verzeichnis dieser Studie, $B$ das Verzeichnis des Vorgängers. Getrennte Cacheverzeichnisse können nach dem Pfad zum Vorgänger übergeben werden.

~~~bash
python3 -B "$R/replay_reference.py.txt" "$B"
python3 -B "$R/interval_check.py.txt"
~~~

Der [Lean-Lauf](reference.log) prüft 1 174 Quellprüfsummen und kompiliert die 79 vorhandenen Studienmodule sowie den Zusatz in einem frischen temporären Verzeichnis mit Warnungen als Fehler. Der Import des bereits integrierten Wortes folgt der [vorigen Prüfung](../checks/README.md). Danach werden die 80 Module mit Leanchecker wiederholt. Der Axiomabgleich betrifft die 15 Sätze und fünf Definitionen des Zusatzes. Die importierten Projektdateien stammen aus dem Cache. Der Lauf ist kein vollständiger Lake-Neubau.

### Numerische Gegenprobe

[Intervallrechnung](interval_check.py.txt) und [Ergebnisse](intervals.csv) sind unabhängig vom Lean-Beweis ausführbar. Das Programm benutzt ausschließlich Ganzzahlen und rationale Brüche. Es rechnet die [benachbarte Eigenzahl](../../../../../PHASE_III/Phase3_0101/AnglePersistence.lean) $\lambda=(P-1)/P^3$, die [Modenkoordinate](../../../../../PHASE_II/RESEARCH_R240_ROTATION_ORDERS/R240_ModeTransfer.lean) und den [Zweitakt](../../../../../PHASE_III/Phase3_0212/CL104TwoTick.lean) nach. Insbesondere ergibt das Quadrieren von $(2\lambda-1,2\sqrt{\lambda(1-\lambda)})$ den vorzeichenrichtigen Rotor.

Für die erste Mischung werden $y=\beta x+a w$ und $z=u(a x-\beta w)$ getrennt berechnet. Bei anschließend leerem Zulauf gibt die Imaginärkomponente von

$$
y^2+\beta^2 z^2\sum_{j=0}^{N-2}(a^2u^2)^j
$$

den Kontrast an. Das Produkt bezeichnet die reelle Paaralgebra. Der Code summiert binär, kontrolliert die Gesamtenergie gegen die Restenergie und vergleicht bei kurzen Fenstern mit unmittelbarer Iteration beider Konten. Wurzeln und Produkte werden mit nach außen gerundeten Intervallen mit Nenner $2^{320}$ gerechnet. Die CSV speichert untere und obere Ganzzahlgrenzen in Einheiten von $10^{-12}$, außerdem $P=b+2$ und $m=b+P^3$.

- Die fünf Kontrastspalten betreffen den nativen Rotor, den Nachbarvergleich, die umgekehrte Orientierung und die beiden festen Paare mit $t=2/5$ oder $t=1/8$.
- `same_time_sum` prüft [SameTime.sum](../SameTime.lean) für die ruhige Einheitsbank beim gemeinsamen Puls $m$ an den Breitenindizes $b$ und $m$.
- `scaled_gain` enthält den Abfluss bei $\lceil P^2/16\rceil$ Schritten. `scaled_error` zieht $1-e^{-1}$ ab. Die alternierende Reihe wird dazu bei Grad 100 und 101 eingeschlossen.

[Protokoll](interval_check.log) mit 20 Breiten, 400 Intervallauswertungen und 335 direkten Vergleichen. Die numerischen Einschließungen beziehen sich auf die ausgewählten endlichen Fälle. Die Grenzwerte und Beständigkeitsaussagen stammen aus den Lean-Beweisen.
