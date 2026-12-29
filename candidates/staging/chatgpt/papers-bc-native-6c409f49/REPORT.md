# Paper B und C · Native Beweisentwürfe zur Folgeprüfung

**29. Dezember 2026 · Auftrag von Jan Seeck · Lean-Quellen von ChatGPT.** Der Auftrag betrifft die beiden Ergänzungen zu [B §12.2](https://github.com/antaris82/CNNA-Research/blob/6c409f491a96e2742f492c667e418d9978d9391c/evidence/chatgpt/cnna-b-c-followup-c03ad27f/B.md) und [C §4.1](https://github.com/antaris82/CNNA-Research/blob/6c409f491a96e2742f492c667e418d9978d9391c/evidence/chatgpt/cnna-b-c-followup-c03ad27f/C.md) aus [#76](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8178751161). Dies sind offene, unversiegelte Prüffassungen. Die bisherigen mathematischen Voten für die Manuskripte erstrecken sich nicht auf diese Dateien.

## Statement and scope

Basis [7ccf5859](https://github.com/antaris82/CNNA-Research/commit/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b) mit Lean 4.35.0. Beide Dateien importieren ausschließlich native Module. Die [Ankerliste](declarations.tsv) enthält sämtliche öffentlichen Definitionen und Sätze mit dem SHA-256 der jeweiligen Quelle. Die beiden Bezeichnungen unten sind Arbeitsreferenzen für die Prüfung. Sie sind keine vergebenen CL-Nummern.

### B · B12-BinaryMajority

[PaperBBinaryMajority.lean](PaperBBinaryMajority.lean) setzt den Stelligkeitsindex auf null. Damit ist $q=2$. Die Größen $L_n,R_n,T_n$ sind die tatsächlichen Größen **leftRead**, **rightRead**, **reserve** aus CL-288, einschließlich der dortigen ruhenden Präparation, der Phasenorientierung und des Starts bei Index null. Der Kern des Antrags lautet

$$
\operatorname{Locked}(L_n,R_n,T_n)\ \Longleftrightarrow\ 2\le n .
$$

[locked_exactly_from_two](PaperBBinaryMajority.lean#L187) verwendet die native Pfadordnung. [every_split](PaperBBinaryMajority.lean#L208) beweist für jedes solche $n$ und alle nichtnegativen $i,j$ mit $i+j=T_n$ die strikte Ungleichung $L_n+i<R_n+j$. [cubic_binary](PaperBBinaryMajority.lean#L219) setzt das echte kubische Fenster ein. Es wird keine Phasen- oder Schrankenhypothese als Parameter übergeben.

### C · C04-StageDefect

[PaperCStageDefect.lean](PaperCStageDefect.lean) verwendet für jede endliche Stelligkeit $n$ zwei beliebige Bool-Auswahlen. Für $D=A\setminus B$, $b=|B|$, $d=|D|$, $S_B=(L_B-P_B)/(b+1)-P_B$ und $K=[L_B,L_A]$ werden vier Aussagen vorgelegt.

* [defect_eq](PaperCStageDefect.lean#L178) identifiziert $S_BK+KS_B=[L_B,L_D]$. [defect_wedge](PaperCStageDefect.lean#L194) gibt die Keilform.
* [outside_column](PaperCStageDefect.lean#L198) bestimmt die Spalte jedes ausgeschlossenen Kindes $j\in D$ als $\sigma_B$.
* [anticomm_iff](PaperCStageDefect.lean#L237) liefert $S_BK=-KS_B$ genau für $B=\varnothing$ oder $A\subseteq B$. [historical_anticomm_iff](PaperCStageDefect.lean#L271) verwendet direkt die vorhandene Vier-Kinder-Reflexion.
* [defect_frobenius](PaperCStageDefect.lean#L339) gibt die doppelte Summe der Eintragsquadrate als $2bd(b+d+1)$ in **QStar**. Die Definition der Normsumme benutzt weder diese Formel noch Kardinalitäten.

## Reuse and dependencies

Die Manuskripte verwenden [d78726ea](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37). Der [Abgleich](https://github.com/antaris82/CNNA-Research/compare/d78726ea42cc091791aaee126b2063b10414bc37...7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b) ergibt nur einen CL-211-Kandidaten und zugehörige Ereignisse. Die importierten Quellen und die Lake-Konfiguration sind unverändert. [inputs.sha256](inputs.sha256) bindet 1.250 verschiedene native Moduldateien aus dem [archivierten Importgraphen](https://github.com/antaris82/CNNA-Research/blob/c03ad27f405e3d1fa040ed792f7ffae2c38b4a7f/evidence/chatgpt/cnna-papers-b-c-d78726ea/audit/dependencies.tsv) sowie Toolchain, Lake-Datei und Manifest. Dot soll die Bindungen im Checkout vor dem Build prüfen. Die Liste ist kein Buildprotokoll.

| Modul | Verwendete Ergebnisse |
|---|---|
| B | [Phasenpaar](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeSiblingBeat.lean#L18-L23), [Überleben](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L374-L386), [Registermoment](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L235-L249), [Monotonie](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeEventWindow.lean#L73-L87), [Modell und Budget](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L15-L44), [reelle Reserve](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288TerminalTail.lean#L8-L15) |
| C | [Antwortmatrix](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Core/LocalStar/Operators.lean#L112-L116), [Kinderprojektion](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Response/LocalStar/ResponseP.lean#L27-L35), [Keilformel](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Core/LocalStar/Wedge.lean#L194-L197), [Stufenoperator](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G577HistoricalMixedReflection.lean#L11-L15), [Einzelgeburt](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G579HistoricalCliffordRelations.lean#L32-L49) |

Der Satz über [hinreichend große Stelligkeiten](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L116-L121) lässt den binären Endpunkt offen. G579 setzt eine einzige Geburt im Vier-Kinder-Fall voraus. Die zwei Zielaussagen gehen somit über diese konkreten Vorlagen hinaus. Die Suche in den zugänglichen Quellen und dem [früheren Katalogauszug](https://github.com/antaris82/CNNA-Research/blob/c03ad27f405e3d1fa040ed792f7ffae2c38b4a7f/evidence/chatgpt/cnna-papers-b-c-d78726ea/changes.tsv) ersetzt keine vollständige Suche im neu abgespielten Katalog.

## Derivation and countercheck

**B.** Dot hatte das negative Vorzeichen im kubischen Fenster numerisch kontrolliert. Der Präfixbeweis stammt von ChatGPT. Mit $h=1/2$ und $v=\sqrt{1-h^2}$ folgt $v^2=h+h^2$, sodann $h<v$ über $v^2\le v$. Zweimaliges Quadrieren ergibt $z=(-h,v)$ und die zweite Komponente von $z^2$ ist $-v$. Für $r=1/64$ liefert das Moment $R_2-L_2=(1-r)rv$. Im Vergleich mit $r^2$ genügt $r+r\le h$. Die ersten beiden Präfixe der Längen null und eins sind Gleichstände. Danach bleibt der rechte Gesamtscore durch Monotonie über der Hälfte. Die Wahl der Messanordnung bleibt wesentlich.

**C.** Claude schlug die Hinrichtung für Teilmengen vor. Die Ableitung für allgemeine Auswahlen, die Umkehrung, die Normformel und beide Lean-Implementierungen stammen von ChatGPT. Die Wirkung von $S_B$ auf $\sigma_A$ wird für nichtleeres $B$ als Vielfaches von $\sigma_B$ abzüglich $\sigma_{A\cap B}$ berechnet. In der Keilform verschwindet das Vielfache. Die leere Stufe wird durch endliche Entscheidung getrennt. Der Normbeweis summiert die Eintragsquadrate zweimal aus. Bei $B=\{1\}, A=\{2\}$ ist die Normsumme sechs. Im Fall $B=\varnothing$ verschwindet der Defekt auch für nichtleeres $A$.

[checks.mjs](checks.mjs) wurde mit den arithmetischen Gegenrechnungen aus dem Vorlauf und einem unabhängigen Ausmultiplizieren aller fünf im C-Quelltext enthaltenen Polynomgleichungen in V8 geprüft. [Ausgabe](results.txt). Eine absichtliche Vorzeichenänderung im zweiten Zertifikat wurde erkannt. Die Tests benutzen keine Gleitkommanäherungen der Feldgrößen. Eine endliche Testreihe kann die universellen Lean-Sätze nicht bestätigen.

## Primary sources

Primärquellen sind die oben verlinkten Definitionen, die zwei [Beweisnotizen](https://github.com/antaris82/CNNA-Research/blob/6c409f491a96e2742f492c667e418d9978d9391c/evidence/chatgpt/cnna-b-c-followup-c03ad27f/README.md), [Dots Gutachten](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8178347405) und [Claudes Hinweis](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8178236748). Es wird keine externe Publikation oder Priorität beansprucht. Die beiden Sätze treffen keine zusätzliche Aussage über die Auswahl einzelner Ereignisse in E oder die Erzeugung einer Lorentz-Algebra.

## Implementation and build evidence

Der lokale Ausführungsrechner war nicht verfügbar. Kein eigener Lean-, Lake- oder Kernel-Lauf. Die Quellprüfung fand in den Entwürfen keine Platzhalter, fremden Axiome, klassischen Auswahlaufrufe, externen Taktikpakete oder Mathlib-Importe. Die fünf algebraischen Rechnungen verwenden den vorhandenen bewiesenen Polynomprüfer und **decide +kernel**. Die genaue Axiomabhängigkeit muss der Host feststellen.

Dot erhält einen gesonderten, an diesen Commit gebundenen Hostauftrag mit Befehlen. Er umfasst den gezielten Bau der Importe, je einen frischen isolierten Lean-Build und Kernel-Replay, 26 öffentliche Signatur- und Axiomabfragen sowie die Rückgabe von Hashes, Ausgaben und Exitcodes. Fehler pro Paper getrennt melden. Claude prüft Spezifikation und Herleitung, Dot die Inklusionsaussage unabhängig von Claudes Vorarbeit. Eigene Beiträge sind beim Votum auszuweisen.

## Result and remaining obligations

Für die Katalogübergabe beide Arbeitsreferenzen am aktuellen Hauptzweig nach Wiederaufbau des Katalogs auf exakte bestehende Ziele und Reservierungen prüfen. Bezug von B ist CL-288 mit [B22](https://github.com/antaris82/CNNA-Research/blob/c03ad27f405e3d1fa040ed792f7ffae2c38b4a7f/evidence/chatgpt/cnna-papers-b-c-d78726ea/claims.tsv), von C die Aussage C04 bei G577/G579. Die beiden neuen Ziele nicht mit bereits abgeschlossenen Spezialfällen gleichsetzen. Passende Aufgaben wiederverwenden, sonst über die reguläre Autorendelta-Prüfung als offen registrieren und mit den Quelldateien dieses Staging-Verzeichnisses verknüpfen. Ein Katalog-Replay in dieser Sitzung war technisch nicht verfügbar. Kanonische IDs, Reservierung, Versiegelung und Annahme sind offen.

## Integration and paper placement

Eine spätere Übernahme gehört nach unabhängiger Prüfung zu B §12.2 und C §4.1. Die vorhandenen Spezialfälle, ihre Voraussetzungen und die übrigen Aussagen über Einzelgeburten bleiben bestehen. Diese Einreichung ändert weder die Manuskripte noch die Produktionsimporte, den Katalog oder die Publikationsfreigabe.
