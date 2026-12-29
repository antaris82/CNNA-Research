# Paper D1 · Was der Tiefenfehler kontrolliert

**Entscheidung.** Die beiden Sätze des [Entwurfs vom 28.12.](https://github.com/antaris82/CNNA-Research/tree/f25b007564cb4d74a1545cb9244c4be161bb6795/candidates/staging/chatgpt/haar-sieve) beibehalten. Dem ersten eine Interpretation der Multiplizität voranstellen. Dem zweiten eine schärfere Fehlerklammer und einen Test für das Vorzeichen folgen lassen. Der bisherige Titel passt zum Inhalt. Die neue Rechnung beantwortet eine Frage zur endlichen Siebperiode. Eine Aussage zur Abweichung von der logarithmischen Integralfunktion bleibt offen.

## Bereits erledigt

Die Fassung nennt Major T.O.M. für die Produktheuristik in Beitrag 47 und Bernhard für die Wiederaufnahme in Beitrag 72. Die Intervallrekursion und die Beispiele 100 und 101 sind bereits enthalten. Die Formel für die Primzahlzählung in §4 gilt für ganzzahliges $X\ge2$ und $y=\lfloor\sqrt X\rfloor$. Die 1 überlebt, die $y$-kleinen Primzahlen werden entfernt. Damit erklärt sich der Korrekturterm $\pi(y)-1$.

CL-372 und CL-373 sind im geprüften Katalog **offen**. Die beiden Lean-Dateien des Entwurfs stimmen genau mit den von A verwendeten Dateien überein. Das verhindert Versionsdrift zwischen A und D1. Die [Quellfassung des Intervalls](https://github.com/antaris82/CNNA-Research/blob/f25b007564cb4d74a1545cb9244c4be161bb6795/candidates/staging/chatgpt/haar-sieve/HaarSieveInterval.lean#L304-L444) enthält den Teilertest auf Überlebende, Anfangsschritt, Primschritt, zusammengesetzten Schritt und die bisherige Haar-Schranke. Der [Produktteil](https://github.com/antaris82/CNNA-Research/blob/f25b007564cb4d74a1545cb9244c4be161bb6795/candidates/staging/chatgpt/haar-sieve/HaarSieveProduct.lean) trennt die allgemeine Auswahlfunktion und den Spezialfall der Primzahlen. Die Diskussionsbelege sind im [Prüffaden 91](https://github.com/antaris82/CNNA-Research/issues/91) nachlesbar. Eine Besprechung ersetzt die Integration nicht.

## §1 · Warum gerade die inverse quadratische Spur?

Bei Rate $(q-1)q^n$ und derselben Multiplizität ist der Beitrag pro Stufe zur inversen quadratischen Spur $q^{-n}/(q-1)$. Die erste Stufe normiert man auf eins. Die konstante Mode bleibt ausgeschlossen. Bezeichne jetzt das Gewicht einer einzelnen Mode auf Stufe $n$ mit $w^n$ und setze $b=q-1$. Dann

$$
 Z_N=b\sum_{n<N}(qw)^n,\qquad
 a=\frac{1-qw}{b},\qquad aZ_N=1-(qw)^N.
$$

[CL-188](../../../PHASE_III/Phase3_0221/CL188WordPartition.lean#L128-L187) liefert für rationales $w\ge0$ die genaue Bedingung $qw<1$ für eine positive konstante Normierung der unendlichen Summe. Bei $w=q^{-2}$ ist $Z_N=(q-1)\tau_N$ und $a=1/q$. Somit ist $aZ_N=(1-1/q)\tau_N$. Bei $w=q^{-1}$ bleibt die Masse jeder Stufe konstant. Dieser Randfall erklärt die Rolle der Multiplizität. Die Verbindung zu A bei $N=2k$ ist eine Gleichheit endlicher skalarer Ausdrücke. Weder ein Gibbs-Zustand noch eine Verteilung von Primzahlen wird damit vorausgesetzt oder hergeleitet.

## §§2–3 · Schärfere Klammer bis hinunter zu Tiefe zwei

Die obere Schranke aus Satz 1 ist eine relative Schranke für $1/\rho$. Für den Mittelwert $X/H_N$ wird der Nenner $1-D_N$ relevant. Für $N\ge2$, $Y=\max(1,y)$ und jede endliche Auswahl aus den ganzen Zahlen von zwei bis $Y$ erhält man

$$
1-D_N=\prod_{q\in S}(1-q^{-N})
\ \ge\ \prod_{q=2}^{Y}(1-q^{-2})
=\frac{Y+1}{2Y}.
$$

Jeder ausgelassene Faktor liegt zwischen null und eins. Die letzte Gleichheit folgt aus dem Teleskopprodukt $(q-1)(q+1)/q^2$. Für die volle Auswahl und $N=2$ wird die Schranke erreicht. Für die Primzahlauswahl muss sie nicht scharf sein. Kombiniert mit Satz 1 ergeben sich

$$
b_N=(1-1/Y)\min(2^{2-N},1/2),\quad
R_N=\Phi-X/H_N,\qquad
R_N\le R\le R_N+X\rho\,\frac{b_N}{1-b_N}.
$$

Dies folgt aus $R-R_N=X\rho D_N/(1-D_N)$ und der Monotonie auf $[0,1)$. Bei $N=2$ genügt der Faktor $(Y-1)/(Y+1)$. Für $y=0,1$ ist der Fehler null. Bei Tiefe null und nichtleerer Auswahl wäre der Kehrwert der Spur undefiniert. Das Produkt selbst bleibt definiert. Der native Satz `intervalRemainder_haar_bound` behält seinen Bereich $N\ge3$. Diese Verschärfung ist ein neuer analytischer Vorschlag.

## §3 · Ein Vorzeichenwechsel, der das Problem zeigt

Bei $X=101$ und $y=5$ gilt $\Phi=27$, $\rho=4/15$ und $R=1/15$. Also ist $R_N>0$ genau dann, wenn $\rho H_N>404/405$. Die drei positiven Faktoren wachsen streng mit der Tiefe.

| Tiefe | $\rho H_N$ | Vorläufiger Rest $R_N$ |
|---|---|---|
| 2 | $16/25$ | $-181/12$ |
| 8 | $11344372/11390625$ | $-122364/2836093$ |
| 9 | $2455443567031/2460375000000$ | $30876309837/2455443567031$ |

Die erste positive Näherung liegt daher bei Tiefe neun. Der signierte Rest ist bereits positiv, während die Tiefe acht das Gegenteil nahelegt. Ein belastbarer Vorzeichentest gibt positiv aus, wenn die untere Grenze positiv ist, und negativ, wenn die obere Grenze negativ ist. Andernfalls bleibt die Frage mit dieser Schranke unentschieden. Für $X=100$ ist der exakte Rest $-2/3$. Durch Vergrößerung der Tiefe verschwindet jeweils nur der Anteil des Approximationsfehlers.

## §4 · Das verbleibende arithmetische Problem

Am üblichen Schnitt $y=\lfloor\sqrt X\rfloor$ ist

$$
\pi(X)-\operatorname{Li}(X)=R(X,y)+X\rho(y)+\pi(y)-1-\operatorname{Li}(X).
$$

Wer eine Schranke für die linke Seite beansprucht, muss auch die mögliche Kompensation der Terme rechts kontrollieren. Für den Fehler im arithmetischen Rest selbst liefert die Tiefenabschätzung keine solche Kompensation. Die Konvention für $\operatorname{Li}$ festlegen, sobald konkrete Differenzen verglichen werden. In der vorliegenden Fassung genügt die explizite Abgrenzung. Die Zuordnung von Produkt, Rekursion und Näherungsfehler sollte im Quellenregister getrennt bleiben.
